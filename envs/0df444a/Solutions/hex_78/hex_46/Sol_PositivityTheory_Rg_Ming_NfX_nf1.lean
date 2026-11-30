-- Prove2me | solution 1 for PositivityTheory.Rg.Ming.NfX.nf1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:44:43.876963+00:00
-- url     : https://prove2.me/submissions/312b7854-6634-48a4-9d2f-e2938488c7ac

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_3d.hex_d6.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_ExtBasis
import Theorems.hex_0b.hex_be.Thm_PositivityTheory_Rg_Ming_NfX_E_apply
import Theorems.hex_f1.hex_93.Thm_PositivityTheory_Rg_Ming_NfX_E_diag
import Theorems.hex_e5.hex_c6.Thm_P2M_PositivityTheory_Rg_Ming_NfX_what__d6ca4a61d902
import Theorems.hex_71.hex_c0.Thm_PositivityTheory_Rg_Ming_NfX_ext_basis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open ValuativeRel Matrix GlobalTheory.SplitWeil PositivityTheory.Tls2.Ming3
noncomputable section
namespace PositivityTheory.Rg.Ming.NfX
private theorem E_mul_apply_eq_dite_lt {R : Type*} [Semiring R] {a b c j : ℕ} (hb : j ≤ b)
    (M : Matrix (Fin b) (Fin c) R) (i : Fin a) (m : Fin c) :
    (E R a b j * M) i m = if h : (i : ℕ) < j then M ⟨i, by omega⟩ m else 0 := by
  rw [mul_apply]
  simp only [E_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨i, by omega⟩ : Fin b)]
    · simp [h]
    · intro t _ ht
      have hne : ¬ ((i : ℕ) = t ∧ (t : ℕ) < j) := fun e => ht (Fin.ext e.1.symm)
      rw [if_neg hne, zero_mul]
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  · refine Finset.sum_eq_zero fun t _ => ?_
    have hne : ¬ ((i : ℕ) = t ∧ (t : ℕ) < j) := fun e => h (by rw [e.1]; exact e.2)
    rw [if_neg hne, zero_mul]
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end PositivityTheory.Rg.Ming.NfX
namespace PositivityTheory.Rg.Ming
end PositivityTheory.Rg.Ming
end
end

set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SplitWeil PositivityTheory.Tls2.Ming3
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Ming PositivityTheory.Rg.Ming.NfX
set_option maxHeartbeats 1000000
namespace PositivityTheory.Rg.Ming.NfX
theorem _root_.solution {k : Type*} [Field k] {n r j : ℕ} (x : Matrix (Fin n) (Fin r) k) (hx : x.rank = j) :
    ∃ (H : GL (Fin n) k) (G : GL (Fin r) k), x = H.val * E k n r j * G.val := by
  classical
  have hn : j ≤ n := hx ▸ (by simpa using x.rank_le_card_height)
  have hr : j ≤ r := hx ▸ (by simpa using x.rank_le_card_width)
  obtain ⟨bb, -⟩ : ∃ bb : Module.Basis (Fin j) k (LinearMap.range x.mulVecLin), True :=
    ⟨Module.finBasisOfFinrankEq k _ hx, trivial⟩
  obtain ⟨H, hH⟩ := ext_basis hn ((LinearMap.range x.mulVecLin).subtype ∘ bb)
    (bb.linearIndependent.map' _ (Submodule.ker_subtype _))
  have hcol : LinearMap.range (H.val * E k n n j).mulVecLin ≤ LinearMap.range x.mulVecLin := by
    rw [Matrix.range_mulVecLin, Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    by_cases hm : (m : ℕ) < j
    · have hc : (H.val * E k n n j).col m = (bb ⟨m, hm⟩ : Fin n → k) := by
        ext i
        show (H.val * E k n n j) i m = _
        simp only [E_diag, mul_diagonal, hm, if_true, mul_one]
        exact hH i ⟨m, hm⟩
      rw [hc]
      exact (bb ⟨m, hm⟩).2
    · have hc : (H.val * E k n n j).col m = 0 := by
        ext i
        show (H.val * E k n n j) i m = 0
        simp [E_diag, mul_diagonal, hm]
      rw [hc]
      exact zero_mem _
  obtain ⟨y, hy⟩ : ∃ y, y = (H⁻¹).val * x := ⟨_, rfl⟩
  have hcr : LinearMap.range (E k n n j).mulVecLin ≤ LinearMap.range y.mulVecLin := by
    rintro _ ⟨w, rfl⟩
    obtain ⟨u, hu⟩ := hcol (LinearMap.mem_range_self _ w)
    refine ⟨u, ?_⟩
    have hu' : x.mulVec u = (H.val * E k n n j).mulVec w := hu
    show y.mulVec u = (E k n n j).mulVec w
    rw [hy, ← Matrix.mulVec_mulVec, hu', Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Units.inv_mul,
      Matrix.one_mul]
  have hyr : y.rank = j := by
    rw [hy, rank_mul_eq_right_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).1 (H⁻¹).isUnit), hx]
  have hrows : E k n n j * y = y := what₂ hn y hyr.le hcr
  have hzero : ∀ i : Fin n, ¬ (i : ℕ) < j → y i = 0 := by
    intro i hi
    ext m
    rw [← hrows, E_mul_apply_eq_dite_lt hn, dif_neg hi]
    rfl
  obtain ⟨z, hzd⟩ : ∃ z : Fin j → (Fin r → k), z = fun l => y (Fin.castLE hn l) := ⟨_, rfl⟩
  have hz : LinearIndependent k z := by
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
    apply le_antisymm
    · have h1 : Submodule.span k (Set.range y) ≤ Submodule.span k (Set.range z) := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        by_cases hi : (i : ℕ) < j
        · exact Submodule.subset_span ⟨⟨i, hi⟩, by rw [hzd]; rfl⟩
        · rw [hzero i hi]
          exact zero_mem _
      have h2 := Submodule.finrank_mono h1
      have h3 : y.rank = Module.finrank k (Submodule.span k (Set.range y)) := rank_eq_finrank_span_row y
      rw [← h3, hyr] at h2
      exact h2
    · simpa using finrank_range_le_card (R := k) (b := z)
  obtain ⟨G', hG'⟩ := ext_basis hr z hz
  have hT : IsUnit (G'.val)ᵀ := by
    rw [isUnit_iff_isUnit_det, det_transpose, ← isUnit_iff_isUnit_det]
    exact G'.isUnit
  refine ⟨H, hT.unit, ?_⟩
  have hEG : E k n r j * hT.unit.val = y := by
    ext i m
    rw [E_mul_apply_eq_dite_lt hr]
    split_ifs with hi
    · have := hG' m ⟨i, hi⟩
      rw [hzd] at this
      exact this
    · rw [hzero i hi]
      rfl
  rw [Matrix.mul_assoc, hEG, hy, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
end PositivityTheory.Rg.Ming.NfX
