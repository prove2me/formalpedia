-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.truncated_pairing_eq_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T15:45:50.381831+00:00
-- url     : https://prove2.me/submissions/019481fe-1dca-410d-8a34-e839fbfeff36

import Definitions.hex_9e.hex_fa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFId
import Definitions.hex_4b.hex_33.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutDomCutInt
import Definitions.hex_3b.hex_f7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutFpmDecay
import Definitions.hex_98.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFIdBetaLim
import Theorems.hex_54.hex_09.Thm_Formalism_FourierDecayAlt_P_CutBP_hsVec_ofReal_smul
import Theorems.hex_75.hex_4a.Thm_Formalism_FourierDecayAlt_P_JCTx2_JF_cutF
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_ab.hex_22.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_Four_inner


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.CutBP
theorem _root_.solution (p : KB.Pl P Wp Wq) (F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (χ : ℝ → ℝ) (ε : ℝ)
    (w : List C.Letter) :
    pair0 p F (D.cutF p.T.base χ F ε) w =
      ∫ q, ((χ (Gf P.k P.r p.T.base.z p.T.base.z' (bigCell P.k P.r q.1 (p.T.base.μsec q.2)) / ε) : ℝ) : ℂ) *
        levelZeroRadialIntegral p w F q := by
  unfold pair0 B.beta betaBig
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  show (bcWeight P.k P.r (Tz P.k P.r p.T.base.z) (Tz P.k P.r p.T.base.z') q : ℂ) *
      inner ℂ (B.hsVec (B.JF p.T.base (D.cutF p.T.base χ F ε) (bigCell P.k P.r q.1 (p.T.base.μsec q.2))))
        (B.hsVec (B.JF p.T.base (w.foldr (fun a H => M.sgn P p.l0 • Q.CV P.k P.r (a.2 : ℂ) H) F)
          (bigCell P.k P.r q.1 (p.T.base.μsec q.2)))) = _
  rw [Formalism.FourierDecayAlt.P.JCTx2.JF_cutF, hsVec_ofReal_smul, inner_smul_left, Complex.conj_ofReal]
  unfold levelZeroRadialIntegral
  ring
end Formalism.FourierDecayAlt.P.CutBP
