-- Prove2me | solution 1 for PositivityTheory.HtPt.Mk.card_char_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:45:22.756786+00:00
-- url     : https://prove2.me/submissions/202d748d-35b2-4dd0-bd8f-509cc4d163fb

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_a5.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenWeil
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_06.hex_59.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MkWeil
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Mk
namespace PositivityTheory.HtPt.Mk
theorem _root_.solution (T K : Type) [Group T] [Finite T] [Field K] :
    Finite (T →* Kˣ) ∧ Nat.card (T →* Kˣ) ≤ Nat.card T := by
  classical
  have := Fintype.ofFinite T
  have hinj : Function.Injective (fun χ : T →* Kˣ => (Units.coeHom K).comp χ) := fun a b h =>
    MonoidHom.ext fun t => Units.ext (DFunLike.congr_fun h t)
  have hli := (linearIndependent_monoidHom T K).comp _ hinj
  have hf : Finite (T →* Kˣ) := hli.finite
  refine ⟨hf, ?_⟩
  have := Fintype.ofFinite (T →* Kˣ)
  have h := hli.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card] at h
  rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
end PositivityTheory.HtPt.Mk
