-- Prove2me | solution 1 for Formalism.L2.SG.Pf.VanishNConj.chiL_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T13:14:39.409177+00:00
-- url     : https://prove2.me/submissions/1235f1d4-59fb-4154-b2f3-39939a4c1724

import Mathlib
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_4b.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDictK
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_eb.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_VanishNConj
import Theorems.hex_1b.hex_5c.Thm_Formalism_L2_SG_Pf_modulus_g_ne_zero
import Theorems.hex_55.hex_25.Thm_Formalism_L2_SG_Pf_unitaryCongruence_Z_sum
import Theorems.hex_5e.hex_04.Thm_Formalism_L2_SG_Pf_unitaryCongruence_psi_Z


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
  Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.PoincareInHH.Cut
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.VanishNConj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.VanishNConj
theorem _root_.solution {u : D.what₂.Word} {n : X.B.I.Gf} (hn : n ∈ X.NfinU u) (hnK : n ∈ X.B.I.Kset) :
    chiL X ((X.xu u)⁻¹ * n * X.xu u) = 1 := by
  unfold chiL
  exact unitaryCongruence.psi_Z X.B.I X.B.g X.psiEf_add X.psiEf_int (modulus_g_ne_zero X)
    (unitaryCongruence.Z_sum X.B.I X.B.g _ _ fun i _ => Z_bw hn hnK i)
end Formalism.L2.SG.Pf.VanishNConj
