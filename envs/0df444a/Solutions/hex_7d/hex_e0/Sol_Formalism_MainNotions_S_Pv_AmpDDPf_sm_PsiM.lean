-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.AmpDDPf.sm_PsiM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T16:50:41.046025+00:00
-- url     : https://prove2.me/submissions/1e233c8e-d7d5-46f1-b52e-34308f3a858f

import Definitions.hex_ec.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_NormPsiOne
import Definitions.hex_6d.hex_92.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_MeasurableMulInvInv
import Theorems.hex_95.hex_f7.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_sm_aM
import Theorems.hex_41.hex_5b.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_continuous_rankOne
import Theorems.hex_f3.hex_e6.Thm_Formalism_FourierDecayAlt_P_B7_meas_mulM
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_55.hex_7d.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdHom_comp_e56caf253ac3
import Theorems.hex_a8.hex_91.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdNice_comp_05c907947cd1
import Theorems.hex_f2.hex_83.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdPin_comp_f04e52f7cbd6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal NNReal
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.AmpDDPf
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}
attribute [local instance] Formalism.FourierDecayAlt.P.B7.properFD
namespace Formalism.MainNotions.S.Pv.AmpDDPf
theorem _root_.solution (L : LocBessel k r) (w0 v v' : L.Hs) (ξ : L.Wp) (ξ' : L.Wq)
    (γ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) :
    StronglyMeasurable (PsiM L w0 v v' ξ ξ' γ) := by
  have hσ : PI.UpqRep.IsDSHpk k r L.ε L.lam L.σ := L.hσ
  have hb := sm_aM hσ L.hz'.2 L.hπ' L.c w0 v' ξ' (t := fun q : PairSp k r × Mt k r => q.2)
    (p1 := fun q : PairSp k r × Mt k r => q.1.2) measurable_snd (measurable_snd.comp measurable_fst)
  have ha := sm_aM hσ L.hz.2 L.hπ L.c w0 v ξ
    (t := fun q : PairSp k r × Mt k r => Formalism.FourierDecayAlt.P.B7.mulM (γ : Mt k r) q.2)
    (p1 := fun q : PairSp k r × Mt k r => q.1.1)
    (Formalism.FourierDecayAlt.P.B7.meas_mulM measurable_const measurable_snd) (measurable_fst.comp measurable_fst)
  exact continuous_rankOne.comp_stronglyMeasurable (hb.prodMk ha)
end Formalism.MainNotions.S.Pv.AmpDDPf
