-- Prove2me | solution 1 for GlobalTheory.IndLine.lowPart_frobInf_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T01:57:59.292305+00:00
-- url     : https://prove2.me/submissions/6e185e7c-512e-4a2b-aac3-f05520341d6e

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_eb.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffPartLe
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchOperatorCompactUnitaryWStatement
import Definitions.hex_44.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAThetaUnramifiedStatement
import Definitions.hex_59.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAThetaLocalFactorStatement
import Definitions.hex_33.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAThetaGlobalFactorStatement
import Definitions.hex_5f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAThetaVanishingStatement
import Definitions.hex_43.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAInductionThetaLift
import Theorems.hex_83.hex_c5.Thm_GlobalTheory_IndLine_frobInf_offEig
import Theorems.hex_c7.hex_aa.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_left
import Theorems.hex_b4.hex_e9.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_right
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_a1.hex_00.Thm_GlobalTheory_Grow_IsQuotIntL1_left
import Theorems.hex_83.hex_27.Thm_GlobalTheory_Grow_RapidDec_left
import Theorems.hex_55.hex_68.Thm_GlobalTheory_T_config_a_theta_global_factor
import Theorems.hex_7b.hex_65.Thm_GlobalTheory_T_config_a_theta_local_factor
import Theorems.hex_16.hex_e1.Thm_GlobalTheory_T_config_a_theta_unramified
import Theorems.hex_87.hex_d0.Thm_GlobalTheory_T_config_a_theta_vanishing
import Theorems.hex_35.hex_d3.Thm_P2M_GlobalTheory_Grow_ModGrowth__left_ad4ff7802fa8
import Theorems.hex_57.hex_6e.Thm_P2M_GlobalTheory_Grow_ModGrowth__right_4ead7db9ff11


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.IndLine
namespace GlobalTheory.IndLine
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (b a' : ℕ) (G : Geo σ (b + 2) a') (G₁ : Geo σ b a') (H : Plane E (b + 2) b)
    (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' →
    ∀ (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (R : RealMaps F (b + 2) a') (Rf : FinMaps F (b + 2) a')
      (om₁ : Rep σ G₁.V G₁.W) (om₁' : Rep σ G₁.V' G₁.W) (R₁ : RealMaps F b a') (Rf₁ : FinMaps F b a'),
      IsMatched B G X om om' R Rf → IsMatched B G₁ X om₁ om₁' R₁ Rf₁ →
      ∀ φ φ' : R.Pi →ₗ[ℂ] R₁.Pi, IsFrobInf B G.M G₁.M om om₁ R.p R₁.p H' X.α ((a' : ℝ) / 2) φ →
        IsFrobInf B G.M G₁.M om om₁ R.p R₁.p H' X.α ((a' : ℝ) / 2) φ' →
        (∀ x ∈ lowPartInf B G.M R.p, φ x = 0) ∨ ∃ c : ℂ, ∀ x ∈ lowPartInf B G.M R.p, φ' x = c • φ x := by
  intro hK F E _ _ _ _ _ σ B b a' G G₁ H H' hC X om om' R Rf om₁ om₁' R₁ Rf₁ hM hM₁ φ φ' hφ hφ'
  have hdec := GlobalTheory.T.config_a_theta_unramified hK F E σ B b a' G G₁ H H' hC X om om' R Rf om₁ om₁' R₁ Rf₁ hM hM₁
  have hS := GlobalTheory.T.config_a_theta_vanishing hK F E σ B b a' G G₁ H H' hC X om om' R Rf om₁ om₁' R₁ Rf₁ hM hM₁
    (GlobalTheory.T.config_a_theta_local_factor hK F E σ B b a' G G₁ H H' hC X om om' R Rf om₁ om₁' R₁ Rf₁ hM hM₁)
    (GlobalTheory.T.config_a_theta_global_factor hK F E σ B b a' G G₁ H H' hC X om om' R Rf om₁ om₁' R₁ Rf₁ hM hM₁) φ φ' hφ hφ'
  have hoff : ∀ ψ : R.Pi →ₗ[ℂ] R₁.Pi, IsFrobInf B G.M G₁.M om om₁ R.p R₁.p H' X.α ((a' : ℝ) / 2) ψ →
      ∀ z ∈ offPart B G.M om R.p G₁.W H' X.α ((a' : ℝ) / 2) (lowPartInf B G.M R.p), ψ z = 0 :=
    fun ψ hψ z hz => LinearMap.mem_ker.1 ((Submodule.span_le.2 fun y hy =>
      LinearMap.mem_ker.2 (frobInf_offEig hM hM₁ hψ hy.2)) hz)
  rcases hS with h0 | ⟨c, hc⟩
  · left
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (hdec hx)
    rw [map_add, h0 y hy, hoff φ hφ z hz, add_zero]
  · right
    refine ⟨c, fun x hx => ?_⟩
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (hdec hx)
    rw [map_add, map_add, hc y hy, hoff φ hφ z hz, hoff φ' hφ' z hz, smul_add, smul_zero]
end GlobalTheory.IndLine
