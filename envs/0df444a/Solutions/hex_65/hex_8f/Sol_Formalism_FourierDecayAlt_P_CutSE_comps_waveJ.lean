-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.comps_waveJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:29:07.991475+00:00
-- url     : https://prove2.me/submissions/33e195ca-34b6-47fe-a669-491133d113b8

import Definitions.hex_43.hex_e9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WaveOperatorLeL2Subspace
import Definitions.hex_8d.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DecayPairEstimate
import Definitions.hex_72.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEDecayAsm
import Theorems.hex_72.hex_57.Thm_Formalism_FourierDecayAlt_P5_HerD_herKc0_le_waveJ
import Theorems.hex_4a.hex_d6.Thm_Formalism_FourierDecayAlt_P5_HerD_rr_waveJ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB Formalism.FourierDecayAlt.P5.HerC
  Formalism.FourierDecayAlt.P5.HerD
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {S : Type} [Fintype S] [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.CutSE
theorem _root_.solution (P : M.Par) (z z' : Fin (2 * P.r + P.k + 1) → ℂ) (π : Mx P.k P.r → (Wp →L[ℂ] Wp))
    (π' : Mx P.k P.r → (Wq →L[ℂ] Wq)) (X : ActualOps P.k P.r z z' π π') (μ : Measure (Mt P.k P.r))
    (L : R.LevelData (Pr (RadSp P.k P.r z z' π π')) P.r) (st : Fr.Start (Pr (RadSp P.k P.r z z' π π'))) (l0 : ℕ)
    (D : B.RealPlaceData P.k P.r Wp Wq) (hD : IsData P z z' π π' X μ L st l0) (hz : D.z = z) (hz' : D.z' = z')
    (hπ : D.π = π) (hπ' : D.π' = π') (l : Fin P.r) (hl0 : l.castSucc = 0) (w : List (Letter ℂ S))
    (hw : WordOK P z z' π π' st l0 w) (x : Ix S → RadSp P.k P.r z z' π π')
    (hx : InK (herKc S P z z' π π' L st l0 D 0) x) (a : Ix S) :
    act (RRi L st 0 w) x a ∈ waveJ P z z' π π' D l := by
  unfold act
  refine Submodule.sum_mem _ (fun b _ => ?_)
  exact HerD.rr_waveJ P z z' π π' X μ L st l0 D hD hz hz' hπ hπ' l hl0 w hw a b (x b)
    (HerD.herKc0_le_waveJ P z z' π π' X μ L st l0 D hD hz hz' hπ hπ' l hl0 (hx b))
end Formalism.FourierDecayAlt.P.CutSE
