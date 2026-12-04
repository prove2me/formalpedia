-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutHB.phx_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:17:37.479044+00:00
-- url     : https://prove2.me/submissions/51d19dda-e3e1-431c-b626-1c2bc55fe92f

import Definitions.hex_bf.hex_3d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsOpenDomP
import Definitions.hex_ce.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UpperMinorOfLevelPoint
import Definitions.hex_1e.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralIdentities
import Definitions.hex_e3.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHB2
import Theorems.hex_f6.hex_ea.Thm_Formalism_FourierDecayAlt_P_CutHB_jointSmooth
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutHB
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.LevelPointCoordinates Formalism.FourierDecayAlt.P.PBQ
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.CutHB
theorem _root_.solution (hW : WordSmooth) (hP : Pts) (hC : CurveSmooth) {P : M.Par} (p : KB.Pl P Wp Wq) (F)
    (j : ℕ) (hj : j + 1 ≤ P.r) (w : List C.Letter) (h : C.LPt) (hh : D.IsLocPt h j)
    (γ : B.Mat P.k (P.r - (j + 1))) (hF : KB.CptCoef p.T.base F) (hw : KB.CutWord P p.l0 w)
    (hγ : γ ∈ B.GV P.k (P.r - (j + 1)))
    (hΩ : γ ∈ Q.OmPlus P.k (P.r - (j + 1)) (p.T.bs (j + 1)).z (p.T.bs (j + 1)).z') (v : XH h)
    (e : Wd.Ix (Fin w.length)) : (phx p F j hj w h hh.2 γ v e : ℂ → (Wq →L[ℂ] Wp)) = phf p F j hj w h hh.2 γ v e := by
  have hc : ContDiffOn ℝ ∞ (phf p F j hj w h hh.2 γ v e) {τ | τ ≠ 0} := by
    have hj2 := jointSmooth hW hP hC p F j hj w h hh γ hF hw hγ hΩ e
    have hg : ContDiffOn ℝ ∞ (fun τ : ℂ => ((v, τ) : XH h × ℂ)) {τ : ℂ | τ ≠ 0} :=
      contDiffOn_const.prodMk contDiffOn_id
    have hm : Set.MapsTo (fun τ : ℂ => ((v, τ) : XH h × ℂ)) {τ : ℂ | τ ≠ 0}
        (Set.univ ×ˢ {τ : ℂ | τ ≠ 0}) := fun τ hτ => Set.mk_mem_prod (Set.mem_univ v) hτ
    have hk := hj2.comp hg hm
    exact hk.congr fun τ _ => rfl
  unfold phx
  rw [dif_pos hc]
end Formalism.FourierDecayAlt.P.CutHB
