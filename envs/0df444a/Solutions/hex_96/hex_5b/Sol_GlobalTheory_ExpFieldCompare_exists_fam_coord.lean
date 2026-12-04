-- Prove2me | solution 1 for GlobalTheory.ExpFieldCompare.exists_fam_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T04:05:58.804457+00:00
-- url     : https://prove2.me/submissions/68d06f68-fbb6-4c64-b572-f6db7a2a9e89

import Mathlib
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_75.hex_47.Def_Development_AbelianVarietyTheory_BlockTheory_UniformisationCharts_BaseChangeCharts
import Definitions.hex_94.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExpansionBijectiveOverFields
import Definitions.hex_bd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ProdSumReindex
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_8f.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsExpandsFScale
import Theorems.hex_82.hex_94.Thm_GlobalTheory_FieldBaseChange_IsCoord_natural
import Theorems.hex_a5.hex_68.Thm_GlobalTheory_FieldBaseChange_isExtension_termPull
import Theorems.hex_ec.hex_9f.Thm_GlobalTheory_globalFns_holds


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace MonoidalCategory
  CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ExpFieldCompare
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.FieldBaseChange
variable {R : Type} [CommRing R] [IsDomain R] (D : DegPre R) (F : Type) [Field F] [Algebra (FractionRing R) F]
namespace GlobalTheory.ExpFieldCompare
theorem _root_.solution (k : ℕ) (s : Fam D F k) (ℓ : F →ₗ[FractionRing R] FractionRing R)
    (Λ : ∀ α, FamTerm D F k α →+ FamTerm D (FractionRing R) k α)
    (hΛ : ∀ α, IsCoord (termPull D (FractionRing R) F k α) ℓ (Λ α)) :
    ∃ f : Fam D (FractionRing R) k, ∀ α, famProj D _ k α f = Λ α (famProj D F k α s) := by
  have hG : GlobalFnsSt := globalFns_holds
  choose Θ hΘ using exists_isShift D (FractionRing R) hG k
  choose Θ' hΘ' using exists_isShift D F hG k
  refine ⟨⟨fun α => Λ α (s.s α), (famFE_iff hG hΘ _).2 fun mu α => ?_⟩, fun _ => rfl⟩
  exact (congrArg (Λ _) ((famFE_iff hG hΘ' s.s).1 s.fe mu α)).trans
    (IsCoord.natural (isExtension_termPull D _ F k α).span (hΛ α) (hΛ _) (Θ mu α) (Θ' mu α)
      (shift_termPull (hΘ mu α) (hΘ' mu α)) _)
end GlobalTheory.ExpFieldCompare
