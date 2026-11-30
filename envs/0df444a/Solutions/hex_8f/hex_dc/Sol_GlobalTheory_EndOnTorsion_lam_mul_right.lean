-- Prove2me | solution 1 for GlobalTheory.EndOnTorsion.lam_mul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:43:23.206793+00:00
-- url     : https://prove2.me/submissions/914ad94c-d1eb-47a4-8b77-13edc6f5d1ab

import Mathlib
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_12.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsIntegralOfIsAbelianSchemeField
import Definitions.hex_20.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_AppLESurjective
import Definitions.hex_2a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_CardZerosOnTorsionCosetLe
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_d5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueDescendOfTorsionInvariant
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_8e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_EqOfAgreeOnTorsion
import Theorems.hex_df.hex_93.Thm_GlobalTheory_CechPic_lam_comm
import Theorems.hex_3c.hex_22.Thm_GlobalTheory_CechPic_lam_mul_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.EndOnTorsion
open CechPic LBGerm TorsionZero
variable {K : Type} [Field K] (P : PolAV (Sp K))
namespace GlobalTheory.EndOnTorsion
theorem _root_.solution (hc : CubeSt) {T : Over (Sp K)} (x y z : T ⟶ P.A) :
    lam (cls P.L P.isLB) x (y * z) = lam (cls P.L P.isLB) x y + lam (cls P.L P.isLB) x z := by
  obtain ⟨t, ht⟩ := P.rigid
  obtain ⟨c⟩ := (hc _ P ⟨P.L, t, P.isLB, ht⟩ rfl).1
  rw [lam_comm, lam_mul_left P.isLB ⟨c.t, c.isGen⟩, lam_comm _ y, lam_comm _ z]
end GlobalTheory.EndOnTorsion
