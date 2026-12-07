-- Prove2me | solution 1 for GlobalTheory.PointwiseBoundDecay.ptBound_of_xiExists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:49:46.457782+00:00
-- url     : https://prove2.me/submissions/20ffe07b-b0c5-405e-b71c-b49a8c17e1aa

import Mathlib
import Definitions.hex_0a.hex_0d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Cut_BPEq
import Definitions.hex_3f.hex_22.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimENF
import Definitions.hex_e5.hex_cb.Def_Formalism_HermitianCurvature_HerGenC
import Definitions.hex_9e.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsAuxiliaryXi
import Definitions.hex_d9.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_BesselIntegrals_BesselXiIntegrable
import Definitions.hex_d0.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LimPosOfLimEvTOfCompactPositivity
import Definitions.hex_d8.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WaveIsometryOfRadial
import Definitions.hex_1d.hex_00.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelZeroLimitOfXiExists
import Theorems.hex_78.hex_2a.Thm_Formalism_FourierDecayAlt_P_CutBP_corS_of_apx
import Theorems.hex_37.hex_f1.Thm_Formalism_FourierDecayAlt_P_CutBP_cptCoef_apx
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_a0.hex_1f.Thm_Formalism_FourierDecayAlt_P_corSOfLemmaS_statement
import Theorems.hex_c0.hex_36.Thm_Formalism_FourierDecayAlt_P_lemma_s_induction_base
import Theorems.hex_af.hex_e3.Thm_Formalism_FourierDecayAlt_P_lemma_s_induction_up
import Theorems.hex_ce.hex_17.Thm_Formalism_FourierDecayAlt_P_lemma_s_of_parts
import Theorems.hex_0e.hex_f3.Thm_Formalism_FourierDecayAlt_P_limit_zero_at_place
import Theorems.hex_b3.hex_8a.Thm_Formalism_FourierDecayAlt_P_point_bound_of_corollary_s
import Theorems.hex_e0.hex_7f.Thm_Formalism_FourierDecayAlt_P_vector_truncation_at_place
import Theorems.hex_b7.hex_eb.Thm_GlobalTheory_HCXi_LeOne_base
import Theorems.hex_fc.hex_0f.Thm_GlobalTheory_LiftBoundCpt_liftBound_of_xiExists
import Theorems.hex_9d.hex_2f.Thm_GlobalTheory_ListDuality_listDuality_cpt
import Theorems.hex_a7.hex_56.Thm_GlobalTheory_PointwiseBound_extension_at_zero
import Theorems.hex_45.hex_d1.Thm_GlobalTheory_PointwiseBound_waveIsometry_of_radial
import Theorems.hex_08.hex_df.Thm_GlobalTheory_RadialModule_radialModuleForm_of_xiExists
import Theorems.hex_11.hex_d9.Thm_GlobalTheory_WeightedFormPos_formPosCpt_of_xiExists
import Theorems.hex_04.hex_00.Thm_GlobalTheory_WeightedFormPos_posAt_of_cptCoef_of_xiExists
import Theorems.hex_36.hex_ee.Thm_GlobalTheory_WeightedFormPos_radialModuleForm_of_xiExists
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_planeWave_bound_of_xiExists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP2 Formalism.FourierDecayAlt.P.CutBPEq Formalism.QuantumDeterminants
open Filter Topology
open GlobalTheory GlobalTheory.PointwiseBoundDecay
open GlobalTheory.PointwiseBound
namespace GlobalTheory.PointwiseBoundDecay
theorem _root_.solution (hXi : B.XiExists) (hA : P5.ThmPActualCpt) : ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par) (p : KB.Pl P Wp Wq) (F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (Λ κ₀ : ℝ) (χ nn : ℝ → ℝ) (Y : Finset ℝ) (K N : ℕ) (Cb : ℝ), 1 ≤ Λ → 0 < κ₀ → 3 ≤ K → (P.r + 1) * K ≤ N → C6.IsCut0 χ → (∀ y, 0 < nn y) → KB.InDDplus2 P p.l0 p.T.base Cb p.Θ → B.CkOn ⊤ (B.GV P.k P.r) F → TBBx5.WaveGrid p nn Y Λ K N → TBBx5.LiftGrid p nn Y Λ K N → (∀ ε : ℝ, 0 < ε → ∀ n : ℕ, TBB.BlockGrowthBound p nn (apx (D.cutF p.T.base χ F ε) n) Y K N) → (∀ ε : ℝ, 0 < ε → LimTopN p nn (D.cutF p.T.base χ F ε)) → (∀ ε : ℝ, 0 < ε → LimZeroN p nn (D.cutF p.T.base χ F ε) Y N) → LimE p nn χ F Y N → LemB p F κ₀ → TBB.PtBound p F (κ₀ * (C₂ * Λ ^ 2) ^ (P.r + 1)) := by
  have hRad := GlobalTheory.WeightedFormPos.radialModuleForm_of_xiExists hXi
  have hSS := GlobalTheory.ListDuality.listDuality_cpt hRad
  have hVI := waveIsometry_of_radial hRad
  have hFP := GlobalTheory.WeightedFormPos.formPosCpt_of_xiExists hXi
  have hI4 := GlobalTheory.LiftBoundCpt.liftBound_of_xiExists hXi hA hSS hFP
  obtain ⟨C₂, hC₂, hLS⟩ := Formalism.FourierDecayAlt.P.lemma_s_of_parts Formalism.FourierDecayAlt.P.lemma_s_induction_base
    Formalism.FourierDecayAlt.P.lemma_s_induction_up
  refine ⟨C₂, hC₂, ?_⟩
  intro Wp Wq _ _ _ _ _ _ P p F Λ κ₀ χ nn Y K N Cb hΛ hκ hK hKN hχ hnn hCb hF hWG hLG hI5 hTN hZN hE hB
  refine Formalism.FourierDecayAlt.P.point_bound_of_corollary_s Wp Wq P p nn χ F Y Λ K N C₂ κ₀ hC₂.le hκ hnn
    ⟨1, one_pos, fun ε hε _ => ?_⟩ (Formalism.FourierDecayAlt.P.vector_truncation_at_place p χ F hχ.2.2)
    (Formalism.FourierDecayAlt.P.limit_zero_at_place p nn χ F Y N κ₀ hE hB)
  refine corS_of_apx p nn _ Y Λ K N C₂ (fun n => ?_) (hTN ε hε) (hZN ε hε)
  have hG := cptCoef_apx P p.T.base hχ hF hε n
  have hPos := GlobalTheory.WeightedFormPos.posAt_of_cptCoef_of_xiExists hXi hA Wp Wq P p nn _ Y N (fun y => (hnn y).le) hG
  exact Formalism.FourierDecayAlt.P.corSOfLemmaS_statement Wp Wq P p nn _ Y Λ K N C₂ hKN hC₂.le hPos
    (hLS Wp Wq P p nn _ Y Λ K N hK hΛ hPos (extension_at_zero hXi hA p nn _ Y N Cb hCb hG)
      (GlobalTheory.planeWave_bound_of_xiExists hXi hA hVI hSS hFP Wp Wq P p nn _ Y Λ K N Cb hCb hG hnn hWG)
      (hI4 Wp Wq P p nn _ Y Λ K N hG hnn hLG) (hI5 ε hε n))
end GlobalTheory.PointwiseBoundDecay
