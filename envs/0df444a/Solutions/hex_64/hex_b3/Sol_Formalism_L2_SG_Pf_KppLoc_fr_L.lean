-- Prove2me | solution 1 for Formalism.L2.SG.Pf.KppLoc.fr_L
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T04:33:27.731573+00:00
-- url     : https://prove2.me/submissions/c16bb2b2-14fe-494c-895d-42fa9ba27bd1

import Mathlib
import Definitions.hex_07.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppLocG
import Definitions.hex_83.hex_3c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppLocS
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_24.hex_f9.Thm_Formalism_L2_SG_Pf_KppIdx_kind_cases
import Theorems.hex_2a.hex_4e.Thm_Formalism_L2_SG_Pf_KppLoc_fr_wf
import Theorems.hex_fd.hex_de.Thm_Formalism_L2_SG_Pf_KppLoc_fr_wt
import Theorems.hex_7b.hex_e5.Thm_Formalism_L2_SG_Pf_KppLoc_fr_y
import Theorems.hex_1b.hex_4d.Thm_Formalism_L2_SG_Pf_KppLoc_frame_anisotropic
import Theorems.hex_30.hex_89.Thm_Formalism_L2_SG_Pf_KppLoc_frame_isotropic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.KppLoc
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.RowDictPf PIW.AdelClassFin Formalism.L2.SG.Pf.RedBasicsPf
  Formalism.L2.SG.Pf.unitaryCongruence Formalism.L2.SG.Pf.AllRowsRedKerA Formalism.L2.SG.Pf.KppRedW Formalism.L2.SG.Pf.KppFrameW Formalism.L2.SG.Pf.KppIdx
  Formalism.L2.SG.Pf.AllRowsKpp
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.KppLoc
theorem _root_.solution (ob : Bool) (j : Fin D.R.r) : fr X ob j ∈ X.B.I.Lf := by
  rcases kind_cases (hrD D) j with ⟨a, rfl⟩ | ⟨a, rfl⟩ | rfl | ⟨a, rfl⟩
  · rw [frame_isotropic]; exact (X.vectorsInLattice.1 a).1
  · cases ob
    · rw [fr_wf]; exact (X.vectorsInLattice.2.2 _).2
    · rw [fr_wt]; exact (X.vectorsInLattice.2.2 _).1
  · rw [frame_anisotropic]; exact X.vectorsInLattice.2.1
  · rw [fr_y]; exact (X.vectorsInLattice.1 _).2
end Formalism.L2.SG.Pf.KppLoc
