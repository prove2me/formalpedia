-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBO.rr_top_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:21:59.340833+00:00
-- url     : https://prove2.me/submissions/0c5e5b10-e31f-4f99-9bfe-9ca6d3b69212

import Definitions.hex_4f.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableOfDecay4
import Definitions.hex_82.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyContinuousOn
import Definitions.hex_14.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThetaCompactSupport
import Definitions.hex_ec.hex_0f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousZetaL
import Definitions.hex_9c.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSettingBis
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_e5.hex_cb.Def_Formalism_HermitianCurvature_HerGenC
import Definitions.hex_33.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StandardPairingDecay
import Theorems.hex_02.hex_9c.Thm_P2M_Formalism_FourierDecayAlt_P_PBO_hsInner_zero_left__478283933907
import Theorems.hex_05.hex_3f.Thm_Formalism_FourierDecayAlt_P_PBO_vecV_zero_small
import Theorems.hex_a1.hex_92.Thm_Formalism_FourierDecayAlt_P_PBD_ptG_app
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_11.hex_26.Thm_Formalism_FourierDecayAlt_P_theta_compact_support


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBO
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.P5
namespace Formalism.FourierDecayAlt.P.PBO
theorem _root_.solution {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par) (p : KB.Pl P Wp Wq)
    (F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (w : List C.Letter) (h h' : C.LPt) (hh : D.IsLocPt h P.r)
    (Cb : ℝ) (hθ : KB.InDDplus2 P p.l0 p.T.base Cb p.Θ) (hF : KB.CptCoef p.T.base F) (hw : KB.CutWord P p.l0 w) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c : ℂ, Complex.normSq c - P.T * P.T' < δ →
      p.RR F (P.r + 1) w (h ++ [(1, c)]) (h' ++ [(1, c)]) = 0 := by
  classical

  have hθc := fun e => Formalism.FourierDecayAlt.P.theta_compact_support Wp Wq P p F w e Cb hθ hF hw
  choose F' hF'c hF'd hF'v using hθc
  obtain ⟨εF, hεF, hGF⟩ := hF.2.2
  choose εe hεe hGe using fun e => (hF'c e).2.2
  let Sε : Finset ℝ := insert εF (Finset.univ.image εe)
  have hne : Sε.Nonempty := ⟨εF, Finset.mem_insert_self _ _⟩
  set ε := Sε.min' hne with hεdef
  have hε : 0 < ε := by
    rw [hεdef, Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact hεF
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hy
      exact hεe a
  have hεF' : ε ≤ εF := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have hεe' : ∀ e, ε ≤ εe e := fun e =>
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ e)))
  set Dh := Complex.normSq (D.ptMatN h P.r).det with hDh
  have hD0 : 0 ≤ Dh := Complex.normSq_nonneg _
  have hD1 : 0 < Dh + 1 := by linarith
  refine ⟨ε / (Dh + 1), div_pos hε hD1, fun c hc => ?_⟩
  have hTT : Tz P.k P.r p.T.base.z * Tz P.k P.r p.T.base.z' = P.T * P.T' := by
    rw [p.hP.2.2.2.1, p.hP.2.2.2.2.1]
  have hpt : D.ptG (Tz P.k P.r p.T.base.z * Tz P.k P.r p.T.base.z') P.r (h ++ [(1, c)]) < ε := by
    rw [hTT, Formalism.FourierDecayAlt.P.PBD.ptG_app _ c h P.r hh.2]
    by_cases hs : Complex.normSq c - P.T * P.T' ≤ 0
    · have : Dh * (Complex.normSq c - P.T * P.T') ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hD0 hs
      linarith
    · push Not at hs
      have h1 : Dh * (Complex.normSq c - P.T * P.T') ≤ (Dh + 1) * (Complex.normSq c - P.T * P.T') := by nlinarith
      have h2 : (Dh + 1) * (Complex.normSq c - P.T * P.T') < (Dh + 1) * (ε / (Dh + 1)) :=
        mul_lt_mul_of_pos_left hc hD1
      rw [mul_div_cancel₀ _ hD1.ne'] at h2
      linarith
  unfold KB.Pl.RR D.RRplace
  split_ifs with hloc hi hi2 hw0
  · omega
  · have hv : D.vecV p.T.base p.ν' p.m₀ F (h ++ [(1, c)]) = 0 :=
      vecV_zero_small p.T.base p.ν' p.m₀ (fun g hg h0 => le_trans hεF' (hGF g hg h0)) _ hpt
    rw [hv, hsInner_zero_left']
  · unfold Top.topOf
    refine Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun ρ _ => ?_
    have hv : D.vecV p.T.base p.ν' p.m₀ (p.Θ.Θ w e F) (h ++ [(1, c)]) = 0 := by
      have := hF'v e (h ++ [(1, c)])
      unfold KB.Pl.V at this
      rw [this]
      exact vecV_zero_small p.T.base p.ν' p.m₀ (fun g hg h0 => le_trans (hεe' e) (hGe e g hg h0)) _ hpt
    rw [hv, ContinuousLinearMap.comp_zero, hsInner_zero_left', mul_zero]
  · omega
  · rfl
end Formalism.FourierDecayAlt.P.PBO
