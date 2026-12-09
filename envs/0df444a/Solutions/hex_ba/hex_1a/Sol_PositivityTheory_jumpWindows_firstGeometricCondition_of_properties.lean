-- Prove2me | solution 1 for PositivityTheory.jumpWindows.firstGeometricCondition_of_properties
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T17:39:45.29009+00:00
-- url     : https://prove2.me/submissions/89537d68-6cf9-47dd-82b9-361daf993897

import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_bf.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspRapidDecaySiegelGL
import Definitions.hex_22.hex_b4.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_InverseDerivativeContinuity
import Theorems.hex_ea.hex_a9.Thm_PositivityTheory_jumpWindows_InverseDerivativeContinuity_lev_toXB
import Theorems.hex_7f.hex_06.Thm_PositivityTheory_jumpWindows_InverseDerivativeContinuity_hasFDerivAt_orb
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1b.hex_46.Thm_PositivityTheory_jumpWindows_norm_Rt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter BoundedContinuousFunction
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.LFun Formalism.UG Formalism.L2.Host
open PositivityTheory PositivityTheory.jumpWindows
namespace PositivityTheory.jumpWindows
theorem _root_.solution : S1 → G1 := by
  intro hS1 E _ _ _ a π hπ φ hφ
  have hP : PolyBd (repI E a) := ⟨1, 0, zero_le_one, fun g x => by
    rw [pow_zero, one_mul, one_mul]
    exact (norm_Rt _ _).le⟩
  have hsm := hS1 (InfinitePlace E) a (XB E a) (repI E a) hP (LinearMap.range (InverseDerivativeContinuity.toXB π hπ))
    (fun v hv => by
      obtain ⟨ψ, rfl⟩ := LinearMap.mem_range.1 hv
      exact ⟨_, InverseDerivativeContinuity.hasFDerivAt_orb π hπ ψ, fun Z => LinearMap.mem_range.2 ⟨π.op (.lie Z) ψ, rfl⟩⟩)
    (InverseDerivativeContinuity.toXB π hπ ⟨φ, hφ⟩) (LinearMap.mem_range.2 ⟨_, rfl⟩)
  exact ⟨InverseDerivativeContinuity.toXB π hπ ⟨φ, hφ⟩, rfl, hsm, InverseDerivativeContinuity.lev_toXB π hπ ⟨φ, hφ⟩⟩
end PositivityTheory.jumpWindows
