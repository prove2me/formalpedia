-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VP.linAct_comp1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T08:44:35.626731+00:00
-- url     : https://prove2.me/submissions/0912ac5a-93d0-42d3-b461-f46a8ebae25e

import Definitions.hex_a2.hex_d0.Def_Formalism_LocalToGlobal_CharacterGerms_LinearCoeffExponentialEqIte
import Definitions.hex_7a.hex_bd.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieValK
import Theorems.hex_e7.hex_a2.Thm_Formalism_L2_FormalSeriesBounds_EqOn_prod
import Theorems.hex_5f.hex_fe.Thm_Formalism_L2_FormalSeriesBounds_IsIU_prod
import Theorems.hex_c2.hex_ac.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_prod
import Theorems.hex_e3.hex_84.Thm_Formalism_L2_FormalSeriesBounds_VP_hs
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
namespace VP
variable {C : Type} [Field C] [CharZero C] {dd : ℕ}
private theorem coeff_single_one_mul' (t : Fin 1 × Fin dd) (x y : PS C 1 dd) :
    MvPowerSeries.coeff (Finsupp.single t 1) (x * y) =
      MvPowerSeries.coeff (Finsupp.single t 1) x * MvPowerSeries.constantCoeff y +
        MvPowerSeries.constantCoeff x * MvPowerSeries.coeff (Finsupp.single t 1) y := by
  first
  | (have key : ∀ g : PS C 1 dd, MvPowerSeries.coeff (Finsupp.single t 1) g =
        MvPowerSeries.constantCoeff (MvPowerSeries.pderiv C t g) := by
      intro g
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_pderiv]
      simp
     rw [key, key, key, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul]
     ring)
  | (rw [MvPowerSeries.coeff_mul, Finsupp.antidiagonal_single]
     simp [Finset.Nat.antidiagonal_succ]
     ring)
private theorem coeff_single_one_pow_add_two_eq_zero (x : PS C 1 dd) (hx : MvPowerSeries.constantCoeff x = 0)
    (t : Fin 1 × Fin dd) (k : ℕ) : MvPowerSeries.coeff (Finsupp.single t 1) (x ^ (k + 1 + 1)) = 0 := by
  rw [pow_succ, coeff_single_one_mul']
  simp [hx]
private theorem constantCoeff_and_linear_coeff_finsupp_prod_pow (a : Fin 1 × Fin dd → PS C 1 dd) (hac : ∀ s, MvPowerSeries.constantCoeff (a s) = 0)
    (t : Fin 1 × Fin dd) (d : Fin 1 × Fin dd →₀ ℕ) :
    MvPowerSeries.constantCoeff (d.prod fun s n => a s ^ n) = (if d = 0 then 1 else 0) ∧
      ((∀ s, d ≠ Finsupp.single s 1) →
        MvPowerSeries.coeff (Finsupp.single t 1) (d.prod fun s n => a s ^ n) = 0) := by
  induction d using Finsupp.induction
  next =>
    simp [MvPowerSeries.coeff_one]
  next s b f hs hb ih =>
    have hfs : f s = 0 := by
      by_contra h'
      exact hs (Finsupp.mem_support_iff.mpr h')
    have hne : Finsupp.single s b + f ≠ 0 := by
      intro h
      apply hb
      have h2 := congrArg (fun g : Fin 1 × Fin dd →₀ ℕ => g s) h
      simpa [hfs] using h2
    have hP : (Finsupp.single s b + f).prod (fun s n => a s ^ n) =
        a s ^ b * f.prod (fun s n => a s ^ n) := by
      rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      congr 1
      exact Finsupp.prod_single_index (pow_zero _)
    rw [hP]
    have hcs : MvPowerSeries.constantCoeff (a s ^ b) = 0 := by
      rw [map_pow, hac s, zero_pow hb]
    constructor
    · rw [map_mul, hcs, zero_mul, if_neg hne]
    · intro hnot
      rw [coeff_single_one_mul', hcs, zero_mul, add_zero]
      by_cases hf : f = 0
      · subst hf
        have hb1 : b ≠ 1 := by
          intro h1
          exact hnot s (by rw [h1, add_zero])
        obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 + 1 := ⟨b - 2, by omega⟩
        rw [coeff_single_one_pow_add_two_eq_zero (a s) (hac s) t k, zero_mul]
      · rw [ih.1, if_neg hf, mul_zero]
private theorem coeff_single_one_ev_eq_sum (f : PS C 1 dd) (ψ : Pt C 1 dd) (hψ : ∀ i, MvPowerSeries.constantCoeff (ψ i) = 0)
    (j : Fin dd) :
    MvPowerSeries.coeff (Finsupp.single ((0 : Fin 1), j) 1) (ev ![ψ] f) =
      ∑ k, MvPowerSeries.coeff (Finsupp.single ((0 : Fin 1), k) 1) f *
        MvPowerSeries.coeff (Finsupp.single ((0 : Fin 1), j) 1) (ψ k) := by
  have hev : ev ![ψ] f = MvPowerSeries.subst (fun p : Fin 1 × Fin dd => ψ p.2) f := by
    unfold ev
    congr 1
    funext ⟨i, k⟩
    rw [Fin.fin_one_eq_zero i]
    rfl
  have hs : MvPowerSeries.HasSubst (fun p : Fin 1 × Fin dd => ψ p.2) := by
    first
    | exact MvPowerSeries.HasSubst.of_constantCoeff_zero (fun s => hψ s.2)
    | exact MvPowerSeries.hasSubst_of_constantCoeff_zero (fun s => hψ s.2)
    | exact ⟨fun s => by simp [hψ s.2], fun d => Set.toFinite _⟩
    | exact MvPowerSeries.HasSubst.of_constantCoeff_nilpotent (fun s => by simp [hψ s.2])
  rw [hev, MvPowerSeries.coeff_subst hs]
  refine (finsum_eq_sum_of_support_subset _ (s := Finset.univ.image fun s => Finsupp.single s 1) ?_).trans ?_
  · intro d hd
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
    by_contra hne
    push_neg at hne
    apply hd
    try dsimp only
    rw [(constantCoeff_and_linear_coeff_finsupp_prod_pow _ (fun s => hψ s.2) _ d).2 (fun s h => hne s h.symm), smul_zero]
  · first
    | rw [Finset.sum_image (fun x _ y _ h => Finsupp.single_left_injective one_ne_zero h)]
    | rw [Finset.sum_image ((Finsupp.single_left_injective one_ne_zero).injOn)]
    rw [Fintype.sum_prod_type, Fin.sum_univ_one]
    simp [Finsupp.prod_single_index, smul_eq_mul]
end VP
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {d : ℕ} [NeZero d]
  {Orb : Type} [Fintype Orb] {I : Orb → Fin 2 → Type} [∀ o g, Fintype (I o g)]
end Formalism.L2.FormalSeriesBounds
end
end

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open Formalism.L2.FormalSeriesBounds.VP
variable {C : Type} [Field C] [CharZero C] {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds.VP
theorem _root_.solution (φ ψ : Pt C 1 dd) (hψ : ∀ i, MvPowerSeries.constantCoeff (ψ i) = 0) (x : Fin dd → C) :
    linAct (comp1 φ ψ) x = linAct φ (linAct ψ x) := by
  funext i
  simp only [linAct, comp1, coeff_single_one_ev_eq_sum _ ψ hψ, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
end Formalism.L2.FormalSeriesBounds.VP
