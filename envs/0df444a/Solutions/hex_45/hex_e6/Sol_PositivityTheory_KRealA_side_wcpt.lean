-- Prove2me | solution 1 for PositivityTheory.KRealA.side_wcpt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:26:31.896378+00:00
-- url     : https://prove2.me/submissions/0e74135d-7f69-4b88-a9c9-e6e58cf1931a

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_49.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialsLocallyFiniteRationalWeights
import Definitions.hex_c2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorIrreducibleModules
import Definitions.hex_ef.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyFinitePiTensorSumOfFactorOperators
import Definitions.hex_65.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeakExponentialActionOnFockVectors
import Definitions.hex_fc.hex_1b.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_KRealAsmOne
import Definitions.hex_b3.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLActs
import Definitions.hex_17.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_EvIHalfTrace
import Definitions.hex_94.hex_1e.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFock
import Definitions.hex_00.hex_82.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLines
import Definitions.hex_86.hex_32.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFrame
import Definitions.hex_1c.hex_07.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLParity
import Definitions.hex_14.hex_71.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_EigenKilling_PolRange
import Definitions.hex_6e.hex_b9.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_KRealAsm
import Theorems.hex_47.hex_84.Thm_PositivityTheory_KRealA_map_sumPl
import Theorems.hex_ce.hex_9e.Thm_PositivityTheory_KRealA_i_locfin
import Theorems.hex_7c.hex_bf.Thm_PositivityTheory_KRealA_i_expact
import Theorems.hex_b4.hex_bd.Thm_PositivityTheory_KRealA_i_actslaws
import Theorems.hex_92.hex_1e.Thm_PositivityTheory_KRealA_locFin_fock2
import Theorems.hex_35.hex_21.Thm_PositivityTheory_KRealA_isLift_fock2
import Theorems.hex_58.hex_af.Thm_PositivityTheory_KRealA_pol_eq
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open PositivityTheory PositivityTheory.KRealA
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d P Q R S : ℕ} {Y : Spc F E n} {W : Spc F E d} (B : Base F E) (M : Model σ Y W) (om : Rep σ Y W)
  (N : InfinitePlace F → GKMod R S) (p : ∀ w, Formalism.BasicNotions.TH.Pol P Q R S →ₗ[ℂ] (N w).V)
  (Φ : Tens F P Q R S →ₗ[ℂ] SInf F (Fin n × Fin d)) (Ψ : SInf F (Fin n × Fin d) →ₗ[ℂ] Tens F P Q R S)
namespace PositivityTheory.KRealA
theorem _root_.solution (x t : InfinitePlace F → ℚ) (hp : ∀ w, IsLift (x w) (t w) (N w) (p w)) (c c' : InfinitePlace F → ℂ)
    (hct : ∀ w, c w = (t w : ℂ) + c' w) (hΨ : Ψ ∘ₗ Φ = LinearMap.id) (hrange : LinearMap.range Φ = M.Pol B.ψ B.emb)
    (C : InfinitePlace F → Matrix (Fin d) (Ix R S) ℂ)
    (hact : ActsBy B.emb C (om.comp (MonoidHom.inr _ _)) Φ (fockAct2 P Q R S) c)
    (hadm : ∀ g, ∀ l ∈ (adeleClass F).adm (Fin n × Fin d), l ∘ₗ om g ∈ (adeleClass F).adm (Fin n × Fin d))
    (γ : Multiplicative ℝ →* UG (cA σ) (incM F W.J)) (hγ : γ ∈ RLines σ (incM F W.J)) (Yg : InfinitePlace F → Mat R S)
    (hY : IsGen B.emb C γ Yg) (hKC : ∀ w, IsKC (Yg w)) {k : UA σ W.J} (hγ1 : γ (Multiplicative.ofAdd 1) = k)
    {f f₁ : SInf F (Fin n × Fin d)} (hf : f ∈ M.Pol B.ψ B.emb) (hf₁ : Acts (evI F) (om (1, k)) f f₁) :
    ∃ (T : Tens F P Q R S) (L U : Module.End ℂ (Tens F P Q R S)), (PiTensorProduct.map p ∘ₗ Ψ) f = PiTensorProduct.map p T ∧
      (PiTensorProduct.map p ∘ₗ Ψ) f₁ = PiTensorProduct.map p (U T) ∧ IsExp L U ∧
      PiTensorProduct.map p ∘ₗ L = sumPl (fun w => (N w).act (Yg w) + (c' w * (Yg w).trace) • 1) ∘ₗ PiTensorProduct.map p := by
  have hpΦ : ∀ T, (PiTensorProduct.map p ∘ₗ Ψ) (Φ T) = PiTensorProduct.map p T := fun T => by
    rw [LinearMap.comp_apply, ← LinearMap.comp_apply Ψ Φ, hΨ, LinearMap.id_apply]
  obtain ⟨T, rfl⟩ := pol_eq B M Φ hrange hf
  have hloc := i_locfin _ _ _ (fun w => locFin_fock2 P Q R S (Yg w) (hKC w) (c w * (Yg w).trace))
  obtain ⟨U, hU, hSA⟩ := i_expact F (Fin n × Fin d) _ Φ _ ((om.comp (MonoidHom.inr _ _)).comp γ) hloc
    (fun t l hl => hadm _ l hl) (fun T => hact γ hγ Yg hY T)
  have h1 := (i_actslaws F _ (Φ T) (Φ (U T)) f₁).2.1 _ (map_zero _) (hSA T)
  rw [MonoidHom.comp_apply, hγ1] at h1
  have e := (i_actslaws F _ (Φ T) _ f₁).2.2.2.1 _ h1 hf₁
  exact ⟨T, _, U, hpΦ T, by rw [← e, hpΦ], hU, map_sumPl p _ _ fun w => isLift_fock2 (hp w) _ _ _ (hct w)⟩
end PositivityTheory.KRealA
