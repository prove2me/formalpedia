-- Prove2me | solution 1 for Formalism.L2.Th1.E.VAux.subst_lgF_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:25:48.260568+00:00
-- url     : https://prove2.me/submissions/495fca8e-d5bb-4cbd-982e-b8d8465453ee

import Definitions.hex_0d.hex_6b.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementV
import Definitions.hex_11.hex_27.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_ShiftPtsInt
import Definitions.hex_d5.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionRelation
import Definitions.hex_a5.hex_99.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_VIntegral
import Theorems.hex_8b.hex_0a.Thm_Formalism_ELL_FormalGroupPointsTorsion_two_le
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_a4.hex_a0.Thm_Formalism_L2_Th1_D_EAux_cc_theta
import Theorems.hex_12.hex_1a.Thm_Formalism_L2_Th1_D_EAux_log_theta
import Theorems.hex_26.hex_80.Thm_Formalism_L2_Th1_D_Pair_ps_comp
import Theorems.hex_8a.hex_78.Thm_Formalism_L2_Th1_E_Tor_cc_log


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
open Formalism.L2.Th1.E.VAux
variable (l : ℕ) [Fact l.Prime] (L : PeriodPair) (ι : ℂ ≃+* ℂ_[l])
namespace Formalism.L2.Th1.E.VAux
theorem _root_.solution (ε : ℂ_[l]) (f : ℂ → ℂ) :
    (PowerSeries.map (ι : ℂ →+* ℂ_[l]) (Formalism.L2.Th1.F.taylor0 f)).subst
        (C ε * Formalism.InvariantFactorPaths.G7.lgF ℂ_[l] l) =
      (inU l L ι f).subst (Formalism.L2.Th1.D.thetaS l (ι L.g₂) (ι L.g₃) ε) := by
  have hp : l.Prime := Fact.out
  have hθ0 := Formalism.L2.Th1.D.EAux.cc_theta hp.two_le (ι L.g₂) (ι L.g₃) ε
  have hlog := Formalism.L2.Th1.D.EAux.log_theta hp.two_le (ι L.g₂) (ι L.g₃) ε
  rw [← hlog]
  exact Formalism.L2.Th1.D.Pair.ps_comp (τ := Unit) hθ0 (Tor.cc_log l L ι) _
end Formalism.L2.Th1.E.VAux
