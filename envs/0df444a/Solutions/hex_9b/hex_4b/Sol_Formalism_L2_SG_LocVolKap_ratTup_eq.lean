-- Prove2me | solution 1 for Formalism.L2.SG.LocVolKap.ratTup_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:44:29.26257+00:00
-- url     : https://prove2.me/submissions/6edd52c1-a3d2-415c-beee-bb2d56791f9d

import Mathlib
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_2a.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocVolKap
import Theorems.hex_6c.hex_67.Thm_Formalism_L2_SG_LocVolKap_rhoV_incl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocVolKap
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets Formalism.L2.SG.HidaSetting
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable (I : Formalism.MainNotions.S.AutInst) (v : HeightOneSpectrum (𝓞 I.F))
namespace Formalism.L2.SG.LocVolKap
theorem _root_.solution {a : ℕ} (Y : Fin a → Fin I.n → I.E) (b : Fin a) :
    ratTup (F := I.F) (Fv I.F v) Y b = rhoV I v (incl I (Y b)) := by
  rw [rhoV_incl]
  rfl
end Formalism.L2.SG.LocVolKap
