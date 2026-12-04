-- Prove2me | solution 1 for GlobalTheory.HL.GCoordEx.iF_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T21:22:52.691025+00:00
-- url     : https://prove2.me/submissions/c46c9107-e966-43b5-8dea-b56a0596a92c

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_0f.hex_24.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PlacesOf
import Definitions.hex_3c.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NotField
import Definitions.hex_b1.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_ExistsDualGen
import Definitions.hex_b3.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SpanDifferentEqLocalGenerator
import Definitions.hex_08.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsGlobalCoordinatesRationalFlagPair

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.HL GlobalTheory.LocOver
open scoped Pointwise ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.GCoordEx
open ValuativeRel
variable {D : D7}
namespace GlobalTheory.HL.GCoordEx
theorem _root_.solution (p : PlF D) (x : 𝓞 D.host.F) (hx : x ∉ p.asIdeal) :
    ((D.s.atP p).ιF (x : D.host.F))⁻¹ ∈ 𝒪[(D.s.atP p).Fp] ∧ (D.s.atP p).ιF (x : D.host.F) ≠ 0 := by
  have hv : p.valuation D.host.F (x : D.host.F) = 1 := by
    rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]
    exact hx
  have h1 : (D.s.atP p).ιF 1 ≤ᵥ (D.s.atP p).ιF (x : D.host.F) := by
    rw [(D.s.atP p).val, hv, map_one]
  rw [map_one, Valuation.Compatible.vle_iff_le (v := valuation (D.s.atP p).Fp), map_one] at h1
  have hx0 : (D.s.atP p).ιF (x : D.host.F) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at h1
    exact absurd h1 (not_le.2 zero_lt_one)
  refine ⟨?_, hx0⟩
  rw [Valuation.mem_integer_iff, map_inv₀]
  exact inv_le_one_of_one_le₀ h1
end GlobalTheory.HL.GCoordEx
