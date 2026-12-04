-- Prove2me | solution 1 for GlobalTheory.GraphTr.span_units
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:14:55.460073+00:00
-- url     : https://prove2.me/submissions/3a26b27b-20da-468b-bede-d62fd246e26f

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_0f.hex_24.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PlacesOf
import Definitions.hex_54.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalIsometryExtendsLocalIsometry
import Definitions.hex_49.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalThetaGraphRationalIsometryMovedLattice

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
open GlobalTheory GlobalTheory.GraphTr
namespace GlobalTheory.GraphTr
theorem _root_.solution {K W ι : Type*} [CommRing K] [AddCommGroup W] [Module K W] (u : ι → K)
    (hu : ∀ a, IsUnit (u a)) (v : ι → W) (S : Set ι) :
    Submodule.span K ((fun a => u a • v a) '' S) = Submodule.span K (v '' S) := by
  apply le_antisymm
  · rw [Submodule.span_le]; rintro _ ⟨a, ha, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, rfl⟩)
  · rw [Submodule.span_le]; rintro _ ⟨a, ha, rfl⟩
    obtain ⟨w, hw⟩ := hu a
    have h : u a • v a ∈ Submodule.span K ((fun a => u a • v a) '' S) := Submodule.subset_span ⟨a, ha, rfl⟩
    have h2 := Submodule.smul_mem _ ((w⁻¹ : Kˣ) : K) h
    rwa [smul_smul, ← hw, Units.inv_mul, one_smul] at h2
end GlobalTheory.GraphTr
