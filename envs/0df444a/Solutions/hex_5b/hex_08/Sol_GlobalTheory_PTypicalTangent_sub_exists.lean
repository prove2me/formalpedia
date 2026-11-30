-- Prove2me | solution 1 for GlobalTheory.PTypicalTangent.sub_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:11:14.920057+00:00
-- url     : https://prove2.me/submissions/954e544b-c2c9-44ab-86f0-8c6103695887

import Mathlib
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_ca.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PtRescaleGood
import Definitions.hex_4b.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleRightZeroThd
import Definitions.hex_31.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsPTypicalTangent
import Theorems.hex_cb.hex_b0.Thm_ReciprocityTheory_ChartRestriction_G_Sh_ptIntSer_X
import Theorems.hex_97.hex_c6.Thm_ReciprocityTheory_ChartRestriction_G_Sh_pt_F_lin
import Theorems.hex_c2.hex_b2.Thm_ReciprocityTheory_ChartRestriction_G_Sh_pt_coeff_single_X
import Theorems.hex_b8.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_Sh_pt_degree_eq_one
import Theorems.hex_13.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_Sh_pt_solve
import Theorems.hex_63.hex_7a.Thm_ReciprocityTheory_ChartRestriction_G_Sh_ptc_elim_const


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PTypicalTangent
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh
open Classical
noncomputable section
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {d : ℕ}
namespace GlobalTheory.PTypicalTangent
theorem _root_.solution (G : LogFGL v d) {ga ge : Fin d → PowerSeries C} (hg : PTGood v ga)
    (he : PTGood v ge) : ∃ s : Fin d → PowerSeries C, PTGood v s ∧ ptAdd G s ge = ga := by
  let K : Fin d → MvPowerSeries (Fin d ⊕ Fin d) C := fun b => G.F b - X (Sum.inl b)
  have hK : ∀ b (α : Fin d ⊕ Fin d →₀ ℕ), coeff α (K b) ≠ 0 → 2 ≤ α.degree ∨
      ∀ x y : Fin d → PowerSeries C, PTGood v x → PTGood v y →
        ∀ s ∈ α.support, Sum.elim x ge s = Sum.elim y ge s := by
    intro b α hα
    by_cases h2 : 2 ≤ α.degree
    · exact Or.inl h2
    right
    have h1 : α.degree = 1 := by
      by_contra h1
      apply hα
      rw [(Finsupp.degree_eq_zero_iff α).1 (by omega), coeff_zero_eq_constantCoeff_apply]
      simp [K, G.F_const]
    obtain ⟨s, rfl⟩ := pt_degree_eq_one h1
    have hc : coeff (Finsupp.single s 1) (K b) = if s = Sum.inr b then 1 else 0 := by
      simp only [K, map_sub, pt_F_lin, pt_coeff_single_X]; ring
    rw [hc] at hα
    have hs : s = Sum.inr b := by
      by_contra hs; exact hα (if_neg hs)
    intro x y _ _ t ht
    rw [Finsupp.support_single_ne_zero _ one_ne_zero, Finset.mem_singleton] at ht
    rw [ht, hs]
    rfl
  have hN : ∀ i j, (1 : Matrix (Fin d) (Fin d) C) i j ∈ ptIntSub v := by
    intro i j
    rw [Matrix.one_apply]
    split_ifs
    · exact Subring.one_mem _
    · exact Subring.zero_mem _
  obtain ⟨x, ⟨hx, hxe⟩, -⟩ := pt_solve (v := v) (σ := Fin d ⊕ Fin d) (τ := Unit)
    (A := fun x => Sum.elim x ge) (K := K) 1 1 ga (by simp) (by simp) hN hg
    (fun x hx => ptc_elim_const (fun a => (hx a).1) (fun a => (he a).1))
    (fun x hx s => by rcases s with s | s; exacts [(hx s).2, (he s).2])
    (fun k x y _ _ hxy s e he' => by rcases s with s | s; exacts [hxy s e he', rfl])
    hK (fun b => Subring.sub_mem _ (G.F_int b) (ptIntSer_X _))
    (fun b => by simp [K, G.F_const])
  refine ⟨x, hx, funext fun b => ?_⟩
  have h0 := ptc_elim_const (fun a => (hx a).1) (fun a => (he a).1)
  have hs : HasSubst (Sum.elim x ge) := hasSubst_of_constantCoeff_zero h0
  have e := hxe b
  simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, K, subst_sub hs, subst_X hs, Sum.elim_inl] at e
  rw [← e]
  show subst (Sum.elim x ge) (G.F b) = _
  ring
end GlobalTheory.PTypicalTangent
