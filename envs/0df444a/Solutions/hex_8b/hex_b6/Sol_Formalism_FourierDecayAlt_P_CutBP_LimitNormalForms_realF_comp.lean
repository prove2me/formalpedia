-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms.realF_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:12:42.801796+00:00
-- url     : https://prove2.me/submissions/ae91866f-4b14-4140-b376-64b82f75eb1f

import Definitions.hex_3e.hex_09.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_OpLocal
import Definitions.hex_86.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellHermitian
import Definitions.hex_85.hex_0d.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_HatProd
import Theorems.hex_b1.hex_6d.Thm_Formalism_FourierDecayAlt_P_CutBP_LimitNormalForms_trJB_congr
import Theorems.hex_f4.hex_90.Thm_Formalism_FourierDecayAlt_P_CutBP_LimitNormalForms_ffb_op
import Theorems.hex_ff.hex_2a.Thm_Formalism_FourierDecayAlt_P_CutBP_LimitNormalForms_pInv_comp
import Theorems.hex_1c.hex_cc.Thm_Formalism_FourierDecayAlt_P_CutBP_LimitNormalForms_realF_congr
import Theorems.hex_43.hex_fb.Thm_Formalism_FourierDecayAlt_P_CutBP_LimitNormalForms_realF_listsum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
set_option linter.unusedSectionVars false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms
open Formalism.FourierDecayAlt.P.CutMP
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
variable {P : M.Par} {Bs : B.RealPlaceData P.k P.r Wp Wq}
variable {e : M.Ty P → ℂ → (Wq →L[ℂ] Wp)} {L : R.LevelData (MA.A P (MA.DQ P)) P.r} {o κ : ℕ}
namespace Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms
theorem _root_.solution (hpl : Q.IsPlace P Bs.z Bs.z' Bs.π Bs.π') {o' κ' : ℕ} {Θ : B.DiffOp P.k P.r Wp Wq}
    (hΘ : PInv P Bs o' κ' Θ) {Φ : (B.Mat P.k P.r → (Wq →L[ℂ] Wp)) → M.Ty P → MA.SmQ P.r P.TT}
    (hΦ : RealF P Bs e L o κ Φ) : RealF P Bs e L (o + o') (κ + κ') (fun J => Φ (B.opApply Θ J)) := by
  obtain ⟨ts, hts, hJ⟩ := hΦ
  refine realF_congr (fun J hJJ => hJ _ (ffb_op hΘ hJJ)) (realF_listsum ts
    (fun t J => MA.actA P t.1 (Gauge.trJB P Bs e (B.opApply t.2 (B.opApply Θ J)))) fun t ht => ?_)
  obtain ⟨Θ', h1, h2⟩ := pInv_comp (hts t ht).2 hΘ
  refine ⟨[(t.1, Θ')], fun t' ht' => ?_, fun J hJJ => ?_⟩
  · rw [List.mem_singleton] at ht'
    subst ht'
    exact ⟨(hts t ht).1, h1⟩
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [trJB_congr hpl e (h2 J hJJ)]
end Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms
