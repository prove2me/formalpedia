-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.AmpDDPf.PsiM_stab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:58:16.463102+00:00
-- url     : https://prove2.me/submissions/0b44a1bc-ca48-4d33-aa24-98d617cb44e3

import Definitions.hex_13.hex_25.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_ProductFirstZerothParts
import Definitions.hex_67.hex_2e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_ProductFirstParts
import Theorems.hex_ff.hex_e8.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_qG_invM
import Theorems.hex_81.hex_44.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_qG_inv_mem
import Theorems.hex_ca.hex_d0.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_PsiM_eq
import Theorems.hex_06.hex_17.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_Psi_stab
import Theorems.hex_dc.hex_b6.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_inPair_stab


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
variable (L : LocBessel k r) (w0 v v' : L.Hs) (ξ : L.Wp) (ξ' : L.Wq)
  {γ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} {μG μR νR : Measure (Mt k r)}
namespace Formalism.MainNotions.S.Pv.AmpDDPf
theorem _root_.solution (hγ : γ ∈ UH (Hpk k r)) (hrel : IsRelStab L γ) {p : PairSp k r} (hp : InPair L p)
    {a : Mt k r} (ha : Matrix.of a ∈ RStab k r γ) {x : Mt k r} (hx : Matrix.of x ∈ UH (Hpk k r)) :
    PsiM L w0 v v' ξ ξ' γ (mStab γ (p, a), x) = PsiM L w0 v v' ξ ξ' γ (p, qG γ (x, Formalism.FourierDecayAlt.P.B7.invM a)) := by
  have hq := qG_inv_mem hγ hx ha.1.1
  rw [PsiM_eq L w0 v v' ξ ξ' hγ hp hq, qG_invM]
  show PsiM L w0 v v' ξ ξ' γ (stabAct γ (Matrix.of a) p, x) = _
  rw [PsiM_eq L w0 v v' ξ ξ' hγ (inPair_stab L hp ha) hx, Psi_stab L w0 v v' ξ ξ' hγ hrel hp ha x]
end Formalism.MainNotions.S.Pv.AmpDDPf
