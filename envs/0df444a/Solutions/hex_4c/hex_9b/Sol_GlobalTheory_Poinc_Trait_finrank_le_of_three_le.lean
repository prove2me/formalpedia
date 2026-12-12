-- Prove2me | solution 1 for GlobalTheory.Poinc.Trait.finrank_le_of_three_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T07:11:11.102592+00:00
-- url     : https://prove2.me/submissions/7fb97459-7303-409f-a8c9-2b3f3cf0ce23

import Mathlib
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ThetaSetupStructureMapComp
import Definitions.hex_64.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSharpGen
import Definitions.hex_02.hex_df.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsProperOfSubsingleton
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_80.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelTraitCharacterGroupFinrankLeGenusThree
import Theorems.hex_a9.hex_49.Thm_GlobalTheory_Poinc_Trait_finrank_le
import Theorems.hex_b6.hex_24.Thm_GlobalTheory_ExactSeq_finrank_le
import Theorems.hex_6f.hex_30.Thm_GlobalTheory_SymSignature_finrank_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
open MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Poinc
namespace GlobalTheory.Poinc
namespace Trait
theorem _root_.solution : ∀ (g n : ℕ) (F : SFam g n (zetaAway n)), 3 ≤ n → ∀ T : Trait F,
    Module.finrank ℤ T.D.toPre.X ≤ g :=
  fun g n F hn T => Trait.finrank_le g n (by omega) F T
end Trait
end GlobalTheory.Poinc
