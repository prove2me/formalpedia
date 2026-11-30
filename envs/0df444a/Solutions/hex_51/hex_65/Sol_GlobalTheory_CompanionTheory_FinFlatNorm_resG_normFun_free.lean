-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FinFlatNorm.resG_normFun_free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:06:47.577129+00:00
-- url     : https://prove2.me/submissions/aad927c5-8cfd-449e-8598-2c1c7160ba64

import Mathlib
import Definitions.hex_86.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FiniteFlatLocallyFreeAffine
import Definitions.hex_77.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSecOfFinite
import Definitions.hex_e2.hex_89.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_NormMapRestrictionCompatible
import Theorems.hex_e9.hex_6f.Thm_GlobalTheory_FlatNorm_exists_preimage_le
import Theorems.hex_78.hex_0d.Thm_GlobalTheory_FlatNorm_isUnit_of_nm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FinFlatNorm
open TopologicalSpace GlobalTheory.FiniteAmple GlobalTheory.LB ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
  ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LBGerm
open GlobalTheory.FlatNorm (nm nm_of_isPushout isUnit_of_nm exists_preimage_le)
variable {X Y : Scheme.{0}} (π : Y ⟶ X) [IsFinite π] [Flat π] [LocallyOfFinitePresentation π]
namespace GlobalTheory.CompanionTheory.FinFlatNorm
theorem _root_.solution {V : X.Opens} (b : Γ(Y, π ⁻¹ᵁ V)) (W : FreeOpen π V) :
    resG X W.2.2.1 (normFun π V b) = nm (π.app W.1).hom (resG Y (π.preimage_mono W.2.2.1) b) := by
  exact (exists_normFun π V b).choose_spec W
end GlobalTheory.CompanionTheory.FinFlatNorm
