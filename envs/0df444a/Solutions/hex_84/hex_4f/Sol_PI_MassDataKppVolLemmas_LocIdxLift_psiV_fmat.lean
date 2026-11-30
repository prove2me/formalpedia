-- Prove2me | solution 1 for PI.MassDataKppVolLemmas.LocIdxLift_psiV_fmat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:41:09.450487+00:00
-- url     : https://prove2.me/submissions/0487a196-08b4-43f4-be66-3164c69557d3

import Mathlib
import Definitions.hex_6b.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_CompPiVLocGSame
import Definitions.hex_0c.hex_b3.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_BridgeFinK
import Definitions.hex_ca.hex_d6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocIdxLift
import Theorems.hex_51.hex_74.Thm_PI_MassDataKppVolLemmas_Bridge_mat
import Theorems.hex_3f.hex_68.Thm_PI_MassDataKppVolLemmas_Comp_piV_mat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.MassDataKppVolLemmas
open scoped TensorProduct Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Measures Formalism.L2.SG.Sub NumberField IsDedekindDomain
open Formalism.MainNotions.S (AutInst)
variable (I : AutInst)
variable (hb : Formalism.L2.SG.AdBridge.AdBridgeIso I)
namespace PI.MassDataKppVolLemmas
theorem _root_.solution (v : HeightOneSpectrum (𝓞 I.F)) (x : I.Gf) :
    (I.fmat x).map (PI.FinKW.psiV I v) =
      ((HA.mat (Fv I.F v) I.cm.sig I.J (piV I v (tf I hb x)) : GL (Fin I.n) (Fv I.F v ⊗[I.F] I.E)) :
        Matrix (Fin I.n) (Fin I.n) (Fv I.F v ⊗[I.F] I.E)) := by
  rw [Comp_piV_mat, Bridge_mat]
  rfl
end PI.MassDataKppVolLemmas
