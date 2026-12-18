-- Prove2me | solution 1 for GlobalTheory.IndLine.config_b_real_place_h1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T02:57:42.343354+00:00
-- url     : https://prove2.me/submissions/3e4f02dc-c868-4d41-bf15-0d046a6a53a4

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_59.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KStab
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_99.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KEqOnId
import Definitions.hex_52.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowPartCompactStableStatement
import Definitions.hex_c7.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowPartEndomorphismScalarStatement
import Definitions.hex_f9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBRealPlaceH1BranchStatement
import Definitions.hex_06.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBThetaNonvanishing
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_a1.hex_00.Thm_GlobalTheory_Grow_IsQuotIntL1_left
import Theorems.hex_83.hex_27.Thm_GlobalTheory_Grow_RapidDec_left
import Theorems.hex_6c.hex_79.Thm_GlobalTheory_IndLine_lowPartInf_ne_bot
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_a5.hex_43.Thm_GlobalTheory_T_config_b_real_place_h1_branch
import Theorems.hex_cc.hex_6b.Thm_GlobalTheory_T_low_part_compact_stable
import Theorems.hex_55.hex_bf.Thm_GlobalTheory_T_low_part_endomorphism_scalar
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
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.IndLine
namespace GlobalTheory.IndLine
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (a b : ℕ) (G : Geo σ a (b + 2)) (G₁ : Geo σ a b) (H : Plane E (b + 2) b)
    (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' →
    ∀ (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (R : RealMaps F a (b + 2)) (Rf : FinMaps F a (b + 2))
      (om₁ : Rep σ G₁.V G₁.W) (om₁' : Rep σ G₁.V' G₁.W) (R₁ : RealMaps F a b) (Rf₁ : FinMaps F a b),
      IsMatched B G X om om' R Rf → IsMatched B G₁ X om₁ om₁' R₁ Rf₁ →
      ∃ V : Submodule ℂ R.Pi, V ≠ ⊥ ∧ KStab B G.M om R.p V ∧
        ∀ φ φ' : R.Pi →ₗ[ℂ] R₁.Pi, IsFrobInf B G.M G₁.M om om₁ R.p R₁.p H' X.β ((a : ℝ) / 2) φ →
          IsFrobInf B G.M G₁.M om om₁ R.p R₁.p H' X.β ((a : ℝ) / 2) φ' →
          (∀ v ∈ V, φ v = 0) ∨ ∃ c : ℂ, ∀ v ∈ V, φ' v = c • φ v := by
  intro hKP F E _ _ _ _ _ σ B a b G G₁ H H' hC X om om' R Rf om₁ om₁' R₁ Rf₁ hM hM₁
  have hS := (GlobalTheory.T.low_part_compact_stable) hKP F E σ B a (b + 2) G X om om' R Rf hM
  have hMu := (GlobalTheory.T.low_part_endomorphism_scalar) hKP F E σ B a b G₁ X om₁ om₁' R₁ Rf₁ hM₁
  obtain ⟨π, hπ', hπ⟩ := (GlobalTheory.T.config_b_real_place_h1_branch) hKP F E σ B a b G G₁ H H' hC X om om' R Rf om₁ om₁' R₁ Rf₁ hM hM₁
  refine ⟨lowPartInf B G.M R.p, ?_, hS, ?_⟩
  · apply lowPartInf_ne_bot
    haveI := hM.real.nontriv
    obtain ⟨y, hy⟩ := exists_ne (0 : R.Pi)
    have hy' : y ∈ (G.M.Pol B.ψ B.emb).map R.p := by rw [hM.real.quot.onto]; trivial
    obtain ⟨f, hf, rfl⟩ := hy'
    exact ⟨f, hf, hy⟩
  · intro φ φ' hφ hφ'
    obtain ⟨T, hT, hφT⟩ := hπ φ hφ
    obtain ⟨T', hT', hφT'⟩ := hπ φ' hφ'
    obtain ⟨c, hc⟩ := hMu T hT
    obtain ⟨c', hc'⟩ := hMu T' hT'
    by_cases h0 : c = 0
    · left
      intro v hv
      rw [hφT v hv, hc _ (hπ' v hv), h0, zero_smul]
    · right
      refine ⟨c' / c, fun v hv => ?_⟩
      rw [hφT' v hv, hφT v hv, hc' _ (hπ' v hv), hc _ (hπ' v hv), smul_smul, div_mul_cancel₀ _ h0]
end GlobalTheory.IndLine
