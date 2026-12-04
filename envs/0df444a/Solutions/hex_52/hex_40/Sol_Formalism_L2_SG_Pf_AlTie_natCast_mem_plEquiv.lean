-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AlTie.natCast_mem_plEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:30:03.71402+00:00
-- url     : https://prove2.me/submissions/2f5a2762-f49d-4f63-a9d1-1ba12ce9715b

import Mathlib
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_a6.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_AFTransport
import Definitions.hex_ae.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalAdditiveCharContinuous
import Definitions.hex_b9.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTiePl
import Theorems.hex_26.hex_f1.Thm_Formalism_L2_SG_Pf_AlTie_natCast_mem_mapPl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AlTie
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting
open scoped TensorProduct
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.AlTie
theorem _root_.solution (v : HeightOneSpectrum (𝓞 X.B.I.F)) (n : ℕ) :
    ((n : 𝓞 D.host.F) ∈ (plEquiv X v).asIdeal) ↔ ((n : 𝓞 X.B.I.F) ∈ v.asIdeal) := natCast_mem_mapPl (Formalism.L2.GlobalTheoryTheory.AFTransport.iotaF X) v n
end Formalism.L2.SG.Pf.AlTie
