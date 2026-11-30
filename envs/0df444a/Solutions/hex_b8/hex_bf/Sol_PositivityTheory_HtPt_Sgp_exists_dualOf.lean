-- Prove2me | solution 1 for PositivityTheory.HtPt.Sgp.exists_dualOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:49:00.144214+00:00
-- url     : https://prove2.me/submissions/257620e5-00f9-4117-bd2f-42380afe7c20

import Mathlib
import Definitions.hex_af.hex_cd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsDerAt0
import Definitions.hex_f9.hex_fa.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FormMemLin
import Definitions.hex_d1.hex_c5.Def_ReciprocityTheory_DualLattices_PrimeHopfOrderOfAddEquiv
import Definitions.hex_26.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RelatedPairsOrbitalTermEq
import Definitions.hex_1d.hex_cc.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsDualOf
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_02.hex_05.Thm_GlobalTheory_CompanionTheory_Ar_HT_ProjEig_mul_dualInt_eq
import Theorems.hex_8c.hex_4a.Thm_GlobalTheory_CompanionTheory_Ar_HT_ProjEig_sum_dualInt_mul
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT



set_option autoImplicit false
open NumberField ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GR GlobalTheory.CompanionTheory.Ar.Num.FamEx
open PositivityTheory.Xgn.TestGroupPoint
open scoped Matrix
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Sgp
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
variable {R : Type} [CommRing R]
namespace PositivityTheory.HtPt.Sgp
theorem _root_.solution {C : Type} [Field C] [Algebra R C] (hi : Function.Injective (algebraMap R C)) (σ : E →+* C)
    (h1 : ∀ a : 𝓞 E, σ (a : E) ∈ (algebraMap R C).range) (h2 : ∀ k, σ (HT.dualInt E k) ∈ (algebraMap R C).range) :
    ∃ (σ' : 𝓞 E →+* R) (s : Module.Free.ChooseBasisIndex ℤ (𝓞 E) → R),
      (∀ a, algebraMap R C (σ' a) = σ (a : E)) ∧ (∀ k, algebraMap R C (s k) = σ (HT.dualInt E k)) ∧ IsDualOf σ' s := by
  have hsurj : Function.Surjective (algebraMap R C).rangeRestrict := RingHom.rangeRestrict_surjective _
  have hinj : Function.Injective (algebraMap R C).rangeRestrict := fun x y hxy => hi (congrArg Subtype.val hxy)
  let e := RingEquiv.ofBijective (algebraMap R C).rangeRestrict ⟨hinj, hsurj⟩
  let σ0 : 𝓞 E →+* (algebraMap R C).range := (σ.comp (algebraMap (𝓞 E) E)).codRestrict _ (fun a => h1 a)
  let σ' : 𝓞 E →+* R := e.symm.toRingHom.comp σ0
  have hσ' : ∀ a, algebraMap R C (σ' a) = σ (a : E) := by
    intro a
    have h3 : e (σ' a) = σ0 a := by simp [σ']
    have h4 := congrArg Subtype.val h3
    exact h4
  choose s hs using h2
  refine ⟨σ', s, hσ', hs, ?_⟩
  unfold IsDualOf
  refine ⟨?_, ?_⟩
  · apply hi
    rw [map_sum, map_one]
    simp only [map_mul, hs, hσ']
    rw [← map_one σ, ← GlobalTheory.CompanionTheory.Ar.HT.ProjEig.sum_dualInt_mul, map_sum]
    simp [map_mul]
  · intro a l
    apply hi
    simp only [map_mul, map_sum, hs, hσ', map_intCast]
    rw [← map_mul, GlobalTheory.CompanionTheory.Ar.HT.ProjEig.mul_dualInt_eq, map_sum]
    simp [map_mul, map_intCast]
end PositivityTheory.HtPt.Sgp
