-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OmCech.formToCO_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T03:17:43.373228+00:00
-- url     : https://prove2.me/submissions/e79be144-aed0-43c3-a213-bc888f39d50d

import Mathlib
import Definitions.hex_be.hex_03.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CechDifferentialPullback_Bridge
import Definitions.hex_8c.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormsToCechBijective
import Theorems.hex_b5.hex_35.Thm_GlobalTheory_CompanionTheory_OmCech_formCoch_bijective
import Theorems.hex_94.hex_d4.Thm_CrystallineSemistableComparison_Om_Cech_formToCO_cls
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_3a.hex_53.Thm_GlobalTheory_CechDR_Hyp1_mk_surjective
import Theorems.hex_80.hex_54.Thm_GlobalTheory_CechDR_Hyp2_mk_surjective
import Theorems.hex_67.hex_1f.Thm_GlobalTheory_CechDR_IsPull1_zero
import Theorems.hex_1a.hex_79.Thm_GlobalTheory_CechDR_IsPull2_zero
import Theorems.hex_12.hex_ec.Thm_GlobalTheory_HodgeCoh_HypF_mk_eq_zero
import Theorems.hex_e0.hex_8e.Thm_GlobalTheory_HodgeCoh_HypF_mk_surjective
import Theorems.hex_8e.hex_73.Thm_GlobalTheory_HodgeCoh_Hyp_mk_eq_zero
import Theorems.hex_f3.hex_61.Thm_GlobalTheory_HodgeCoh_Hyp_mk_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits GroundTheory.Arith.SchemeCoh GlobalTheory.SheafPull CrystallineSemistableComparison CrystallineSemistableComparison.Om CrystallineSemistableComparison.Om.Cech
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OmCech
namespace GlobalTheory.CompanionTheory.OmCech
theorem _root_.solution : ∀ {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) {ι : Type}
    (U : ι → X.Opens) (hUaff : ∀ (n : ℕ) (i : Fin (n + 1) → ι), IsAffineOpen (⨅ a, U (i a))) (a j : ℕ),
    Function.Bijective (formToCO q U a j) := by
  intro K _ X q ι U hUaff a j
  have hB := formCoch_bijective q U hUaff a
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have hc' : (Glob.formCos q U a).cx.d j c = 0 := hc
    have hx' : formToCO q U a j ((Glob.formCos q U a).cx.cls c hc') = 0 := hx
    rw [formToCO_cls, GroundTheory.Arith.SchemeCoh.cls_eq_zero_iff] at hx'
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    change c ∈ (Glob.formCos q U a).cx.B j
    cases j with
    | zero =>
      rw [coboundaries_zero, AddSubgroup.mem_bot] at hx'
      exact (hB 0).1 (hx'.trans (map_zero _).symm)
    | succ n =>
      rw [coboundaries_succ] at hx'
      obtain ⟨τ, hτ⟩ := hx'
      obtain ⟨b, rfl⟩ := (hB n).2 τ
      exact ⟨b, (hB (n + 1)).1 ((formCoch_d q U a n b).trans hτ)⟩
  · intro y
    obtain ⟨σ, hσ, rfl⟩ := exists_cls (P := (modulesAb (GlobalTheory.HodgeCoh.Omega q a)).obj) (U := U) (n := j) y
    obtain ⟨c, rfl⟩ := (hB j).2 σ
    have hc : (Glob.formCos q U a).cx.d j c = 0 :=
      (hB (j + 1)).1 (((formCoch_d q U a j c).trans hσ).trans (map_zero _).symm)
    exact ⟨(Glob.formCos q U a).cx.cls c hc, formToCO_cls q U a c hc⟩
end GlobalTheory.CompanionTheory.OmCech
