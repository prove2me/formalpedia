-- Prove2me | solution 2 for Formalism.L2.S.S7.ZsCovInf.umat_ext
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:49:17.60458+00:00
-- url     : https://prove2.me/submissions/6645a34c-ac83-4910-af6b-893ecff4f4fd

import Definitions.hex_36.hex_24.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MeasLev
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_19.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_ZsCovInf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.S7 Formalism.L2.S.S7.ZsCovInf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {n : ℕ} (ε : Fin n → Bool)
theorem solution {g h : Formalism.REAL.UJ ε} (e : PI.CdHaarScale.umat g = PI.CdHaarScale.umat h) : g = h := by 
  first | (apply Subtype.ext; assumption) | (ext; simp_all) | (ext _; simp_all) | (ext _ _; simp_all) | (apply Subtype.ext; ext; simp_all)
