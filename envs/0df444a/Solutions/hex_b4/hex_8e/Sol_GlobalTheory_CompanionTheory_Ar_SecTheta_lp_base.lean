-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.SecTheta.lp_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:30:22.90539+00:00
-- url     : https://prove2.me/submissions/624613c3-b401-46a9-9098-382b80b3f181

import Mathlib
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_e6.hex_71.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_SectionsPowThetaFunctions
import Definitions.hex_5a.hex_70.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsThetaBasisOfFactor
import Theorems.hex_60.hex_eb.Thm_GlobalTheory_CompanionTheory_Ar_SecTheta_lp_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SecTheta
variable {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} {g : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.SecTheta
theorem _root_.solution (x x' : 𝟙_ (Over (Sp ℂ)) ⟶ A) : lp x ≫ (A.hom ∣_ ⊤) = lp x' ≫ (A.hom ∣_ ⊤) := by
  rw [← cancel_mono (⊤ : (Sp ℂ).Opens).ι, Category.assoc, Category.assoc, morphismRestrict_ι,
    ← Category.assoc, ← Category.assoc, lp_comp, lp_comp, Over.w x, Over.w x']
end GlobalTheory.CompanionTheory.Ar.SecTheta
