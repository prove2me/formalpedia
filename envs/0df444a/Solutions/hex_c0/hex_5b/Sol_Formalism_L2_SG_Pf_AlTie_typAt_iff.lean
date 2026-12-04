-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AlTie.typAt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T21:05:43.131882+00:00
-- url     : https://prove2.me/submissions/4bf6e02a-d8d3-4c68-acc8-1c6ed694a698

import Mathlib
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_a6.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_AFTransport
import Definitions.hex_ae.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalAdditiveCharContinuous
import Definitions.hex_b9.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTiePl
import Theorems.hex_fa.hex_c4.Thm_Formalism_L2_SG_Pf_AlTie_resChar_eq_iff
import Theorems.hex_52.hex_40.Thm_Formalism_L2_SG_Pf_AlTie_natCast_mem_plEquiv
import Theorems.hex_fe.hex_69.Thm_Formalism_L2_SG_TypedSets_mem_typSet
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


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
theorem _root_.solution (v : HeightOneSpectrum (𝓞 X.B.I.F)) :
    Formalism.L2.SG.LocVol.TypAt X v ↔
      (Formalism.MainNotions.S.Loc.resChar (plEquiv X v) = D.host.g 0 ∨ Formalism.MainNotions.S.Loc.resChar (plEquiv X v) = D.host.g 1) := by
  unfold Formalism.L2.SG.LocVol.TypAt
  rw [Formalism.L2.SG.TypedSets.mem_typSet _ _ _ (D.host.g_prime 0).ne_zero (D.host.g_prime 1).ne_zero,
    resChar_eq_iff _ (D.host.g_prime 0), resChar_eq_iff _ (D.host.g_prime 1), natCast_mem_plEquiv, natCast_mem_plEquiv]
  rfl
end Formalism.L2.SG.Pf.AlTie
