-- Prove2me | solution 1 for GlobalTheory.T.exists_torsionLabels_uniformisedDominatingTrait
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T10:26:38.940267+00:00
-- url     : https://prove2.me/submissions/96072228-0f3d-4eaa-b522-4c5eba679678

import Mathlib
import Definitions.hex_c7.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionLabelsUniformisedDominatingTrait
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_d3.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniTrait
import Definitions.hex_bf.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionLabelsUniformisedDominatingTraitStatement
import Theorems.hex_05.hex_6a.Thm_GlobalTheory_Mum_exists_oneTrait
import Theorems.hex_7a.hex_d3.Thm_GlobalTheory_TUniq_MapBy_lab


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R₁ : Type) [CommRing R₁] [IsDomain R₁] [IsLocalRing R₁], Base R₁ → ∀ (D₁ : DegData R₁ (maximalIdeal R₁)) (A : PolAV (Sp (FractionRing R₁))), UniTrait D₁.toPre A → ∃ lab : Labels D₁.toPre A, OneTrait D₁.toPre A lab := by
  first | exact @GlobalTheory.Mum.exists_oneTrait | exact GlobalTheory.Mum.exists_oneTrait | (intros; apply GlobalTheory.Mum.exists_oneTrait <;> assumption)
end _root_.GlobalTheory.T
