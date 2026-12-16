-- Prove2me | solution 1 for GlobalTheory.T.exists_section_nonzero_uniformised_model_dvr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T21:11:48.142215+00:00
-- url     : https://prove2.me/submissions/bcff77b3-2dc0-4343-a762-1a9ca28dfee0

import Mathlib
import Definitions.hex_5e.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionNonzeroUniformisedModelDvr
import Definitions.hex_6e.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotSymEOfNe
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
import Definitions.hex_7c.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionNonzeroUniformisedModelDvrStatement
import Theorems.hex_c7.hex_f2.Thm_GlobalTheory_UMin_ModelNZ_exists_sec_nz


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Ex.OneGen
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH GlobalTheory.UMin GlobalTheory.SiegTh Classical
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (W : Type) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [CharZero W], IsAdicComplete (IsLocalRing.maximalIdeal W) W → ∀ (D : DegData W (IsLocalRing.maximalIdeal W)) (A : PolAV (Sp (FractionRing W))) (G : Over (Sp W)) [GrpObj G] [IsCommMonObj G], IsSemiAbelian G → ∀ (U : Unif (IsLocalRing.maximalIdeal W) D A G), ∃ σ : SecAt G U.LG.L (𝟙 (Sp W)), NZ G U.LG.L (𝟙 (Sp W)) σ := by
  first | exact @GlobalTheory.UMin.ModelNZ.exists_sec_nz | exact GlobalTheory.UMin.ModelNZ.exists_sec_nz | (intros; apply GlobalTheory.UMin.ModelNZ.exists_sec_nz <;> assumption)
end _root_.GlobalTheory.T
