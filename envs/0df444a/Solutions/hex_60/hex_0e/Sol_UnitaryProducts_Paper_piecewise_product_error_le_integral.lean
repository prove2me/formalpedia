-- Prove2me | solution 1 for UnitaryProducts.Paper.piecewise_product_error_le_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:22:07.422657+00:00
-- url     : https://prove2.me/submissions/9ec275c7-3a16-44a4-bc65-bebbc6a55cb2

module
public import Definitions.hex_60.hex_9e.Def_UnitaryProducts_Paper_Preliminaries
public import Definitions.hex_fc.hex_d3.Def_UnitaryProducts_Paper_FineStepBounds
public import Theorems.hex_f0.hex_1a.Thm_UnitaryProducts_Regulated_intervalIntegrable_on
public import Theorems.hex_3a.hex_90.Thm_UnitaryProducts_evol_zero
public import Theorems.hex_5f.hex_d2.Thm_UnitaryProducts_hasDerivAt_evol
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_e4.hex_db.Thm_UnitaryProducts_norm_evol_le
public import Theorems.hex_3f.hex_1a.Thm_UnitaryProducts_norm_sub_le_integral_sub_off_countable
public import Theorems.hex_c9.hex_10.Thm_UnitaryProducts_star_evol_mul_self
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Complex Set MeasureTheory Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
omit [NeZero d]
namespace UnitaryProducts.Paper
theorem _root_.solution {H U : ℝ → 𝕄} {T : ℝ} (hT : 0 < T)
    (hreg : IsRegulated H 0 T)
    (hU : IsEvolution H U 0 T) (n : ℕ) (t : ℕ → ℝ)
    (ht : (variationCheckpoints H T n).2.1 t)
    (G : ℕ → 𝕄) (hG : ∀ j < n, (G j).IsHermitian) :
    ‖UnitaryProducts.pieceProduct (UnitaryProducts.scheduleDuration t n) G n-U T‖ ≤
      ∑ j ∈ Finset.range n, ∫ x in t j..t (j+1), ‖H x-G j‖ := by
  have hUi := hU.2.2.1
  obtain ⟨hUc,hU0,_,S,hS,hd⟩ := hU
  -- Step 1 (Duhamel on one interval): `V x = e^{-i(x-t_j)G_j} U(t_j)` is unitary, solves the
  -- frozen equation and starts at `U(t_j)`, so `U(t_{j+1})` is within `∫ ‖H - G_j‖` of
  -- `e^{-i(t_{j+1}-t_j)G_j} U(t_j)`.
  have local_bound : ∀ j < n,
      ‖U (t (j+1))-UnitaryProducts.evol (G j) (t (j+1)-t j)*U (t j)‖ ≤
        ∫ x in t j..t (j+1), ‖H x-G j‖ := by
    intro j hj
    have hab := ht.1 (Nat.le_succ j)
    have hsub : Icc (t j) (t (j+1)) ⊆ Icc 0 T :=
      Icc_subset_Icc (ht.2.1 ▸ ht.1 (Nat.zero_le j)) (ht.2.2 ▸ ht.1 hj)
    let V := fun x ↦ UnitaryProducts.evol (G j) (x-t j)*U (t j)
    have hV : ∀ x ∈ Icc (t j) (t (j+1)),
        HasDerivWithinAt V (-I • (G j*V x)) (Icc (t j) (t (j+1))) x := fun x _ ↦ by
      simpa only [V, Function.comp_def, id_eq, one_smul, one_mul, mul_one, smul_mul_assoc,
        mul_assoc] using (((UnitaryProducts.hasDerivAt_evol (G j) (x-t j)).scomp x
          ((hasDerivAt_id x).sub_const (t j))).mul_const (U (t j))).hasDerivWithinAt
    have hvu : ∀ x ∈ Icc (t j) (t (j+1)), star (V x)*V x=1 := fun x _ ↦ by
      dsimp [V]
      rw [star_mul, mul_assoc, ← mul_assoc (star (UnitaryProducts.evol _ _)),
        UnitaryProducts.star_evol_mul_self (hG j hj), one_mul]
      exact hUi _ (hsub ⟨le_rfl,hab⟩)
    have hi : IntervalIntegrable (fun x ↦ H x-G j) volume (t j) (t (j+1)) :=
      ((hreg.intervalIntegrable_on hT.le).mono_set (by
      rw [uIcc_of_le hab, uIcc_of_le hT.le]; exact hsub)).sub intervalIntegrable_const
    have hb := UnitaryProducts.norm_sub_le_integral_sub_off_countable S hS hab
      (hUc.mono hsub)
      (fun x hx ↦ (hV x hx).continuousWithinAt)
      (fun x hx hn ↦ (hd x (hsub hx) hn).mono hsub)
      (fun x hx _ ↦ hV x hx) (fun x hx ↦ hUi x (hsub hx)) hvu
      (by simp only [V, sub_self, UnitaryProducts.evol_zero, one_mul]) hi.norm
    exact hb
  -- Step 2 (telescoping): by induction on `m`, `U(t_m)` is within the sum of the first `m` local
  -- errors of the product of the first `m` factors; the new factor is a contraction.
  have acc : ∀ m ≤ n,
      ‖U (t m)-UnitaryProducts.pieceProduct (UnitaryProducts.scheduleDuration t n) G m‖ ≤
        ∑ j ∈ Finset.range m, ∫ x in t j..t (j+1), ‖H x-G j‖ := by
    intro m
    induction m with
    | zero => intro hm; simp only [ht.2.1,hU0,UnitaryProducts.pieceProduct,sub_self,norm_zero,
        Finset.range_zero,Finset.sum_empty,le_refl]
    | succ m ih =>
      intro hm
      have hmn : m < n := hm
      rw [Finset.sum_range_succ, UnitaryProducts.pieceProduct,
        show UnitaryProducts.scheduleDuration t n m = t (m+1)-t m by
          simp only [UnitaryProducts.scheduleDuration, if_pos hmn]]
      calc
        _ ≤ ‖U (t (m+1))-UnitaryProducts.evol (G m) (t (m+1)-t m)*U (t m)‖ +
            ‖UnitaryProducts.evol (G m) (t (m+1)-t m)*U (t m)-
              UnitaryProducts.evol (G m) (t (m+1)-t m)*
                UnitaryProducts.pieceProduct (UnitaryProducts.scheduleDuration t n) G m‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ (∫ x in t m..t (m+1), ‖H x-G m‖) +
            ∑ j ∈ Finset.range m, ∫ x in t j..t (j+1), ‖H x-G j‖ := by
          apply add_le_add (local_bound m hmn)
          rw [← mul_sub]
          exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right
            (UnitaryProducts.norm_evol_le (hG m hmn) _) (norm_nonneg _)).trans
            (by simpa only [one_mul] using ih hmn.le))
        _ = _ := add_comm _ _
  -- Step 3: take `m = n`, where `t_n = T`.
  rw [norm_sub_rev, ← ht.2.2]
  exact acc n le_rfl
end UnitaryProducts.Paper
