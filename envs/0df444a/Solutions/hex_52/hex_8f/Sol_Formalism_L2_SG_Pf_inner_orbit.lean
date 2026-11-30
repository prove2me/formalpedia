-- Prove2me | solution 1 for Formalism.L2.SG.Pf.inner_orbit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:01:37.348769+00:00
-- url     : https://prove2.me/submissions/cf5d78bc-9aa5-4316-82f0-51e20b68d4c4

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_b1.hex_25.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrExistsMeasRep
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrgCountableField
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_2b.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ProjRows
import Definitions.hex_7d.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_RowsDef
import Definitions.hex_e9.hex_0c.Def_Lemmata_GeneralBFactRightLast_Slot
import Definitions.hex_b6.hex_f0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RowsBij

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField
open scoped InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.MainNotions.S Formalism.L2.SG.ProjRows Formalism.L2.SG.RowsDef
namespace Formalism.L2.SG.Pf
theorem _root_.solution {G K : Type*} [Group G] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (ρ : G → (K →L[ℂ] K)) (hm : ∀ a b, ρ (a * b) = (ρ a).comp (ρ b)) (hi : ∀ a z, ‖ρ a z‖ = ‖z‖)
    (a b : G) (x y : K) : ⟪ρ a x, ρ b y⟫_ℂ = ⟪x, ρ (a⁻¹ * b) y⟫_ℂ := by
  have hb : ρ b = (ρ a).comp (ρ (a⁻¹ * b)) := by rw [← hm, mul_inv_cancel_left]
  rw [hb, ContinuousLinearMap.comp_apply]
  exact LinearIsometry.inner_map_map ⟨(ρ a).toLinearMap, hi a⟩ x (ρ (a⁻¹ * b) y)
end Formalism.L2.SG.Pf
