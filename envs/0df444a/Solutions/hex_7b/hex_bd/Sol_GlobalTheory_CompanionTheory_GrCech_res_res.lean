-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GrCech.res_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:32:25.285008+00:00
-- url     : https://prove2.me/submissions/9dcd9882-25a4-448a-ad76-dc1aadcbd7bc

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_24.hex_6b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsStrictlySemistable
import Definitions.hex_4b.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubMemOfMk
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GrCech
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C]
namespace GlobalTheory.CompanionTheory.GrCech
theorem _root_.solution (F : C ⥤ ModuleCat.{0} R) {U V W : ObjectProperty C} (h₁ : V ≤ U) (h₂ : W ≤ V) (n : ℕ) (c : HU F U n) :
    (resU F h₂).pull n ((resU F h₁).pull n c) = (resU F (h₂.trans h₁)).pull n c := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rfl
end GlobalTheory.CompanionTheory.GrCech
