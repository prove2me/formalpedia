-- Prove2me | solution 1 for Formalism.L2.SG.Pf.KppLoc.gram_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T03:08:18.615356+00:00
-- url     : https://prove2.me/submissions/03dfcc5b-984a-44b3-9770-1790cdb5b549

import Mathlib
import Definitions.hex_6c.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppLoc
import Definitions.hex_07.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppLocG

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
namespace Formalism.L2.SG.Pf.KppLoc
theorem _root_.solution {I : AutInst} {w : HeightOneSpectrum (𝓞 I.E)} {u v : VA I} {P Q : Prop} [Decidable P] [Decidable Q]
    (h : hhat I u v - (if P then 1 else 0) ∈ Wq I w) (hPQ : P ↔ Q) :
    hhat I u v - (if Q then 1 else 0) ∈ Wq I w := by
  have e : (if P then (1 : I.E ⊗[I.F] Af I.F) else 0) = if Q then 1 else 0 := by
    by_cases hp : P
    · rw [if_pos hp, if_pos (hPQ.1 hp)]
    · rw [if_neg hp, if_neg (fun hq => hp (hPQ.2 hq))]
  rwa [e] at h
end Formalism.L2.SG.Pf.KppLoc
