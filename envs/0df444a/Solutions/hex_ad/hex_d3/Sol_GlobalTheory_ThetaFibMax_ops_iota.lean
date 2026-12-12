-- Prove2me | solution 1 for GlobalTheory.ThetaFibMax.ops_iota
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T12:02:07.852488+00:00
-- url     : https://prove2.me/submissions/8414eeba-7ca8-43e6-9405-6eca2b5b1add

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_8a.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureLApply
import Definitions.hex_94.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLinePolynomialEquivarianceStatement
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_1b.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftLeftInvariant
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_86.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivOpSpec
import Definitions.hex_dc.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaNonvanishing
import Theorems.hex_76.hex_da.Thm_P2M_GlobalTheory_ThetaFibMax_hasDerivAt_pure__9174ceaf451d
import Theorems.hex_b4.hex_01.Thm_P2M_GlobalTheory_ThetaFibMax_acts_pure__40b23ca4d105
import Theorems.hex_38.hex_b3.Thm_GlobalTheory_ThetaFibMax_good_std
import Theorems.hex_c7.hex_bc.Thm_GlobalTheory_ThetaFibMax_smul_mk
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_6d.hex_3c.Thm_GlobalTheory_ThetaFibMax_derivOp_eq
import Theorems.hex_fa.hex_82.Thm_GlobalTheory_ThetaFibMax_iota_apply
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_c9.hex_0d.Thm_ReciprocityTheory_ChartRestriction_G_FD_TraceIntegralBasis_iota_apply
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaFibMax
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d : ℕ} {Y : Spc F E n} {W : Spc F E d}
set_option synthInstance.maxHeartbeats 400000
variable (B : Base F E) (M : Model σ Y W) (om : Rep σ Y W) (N : Submodule ℂ (Fn F n d))
  (hN : GlobalTheory.ThetaFac.WStable B om (PolData B M) N)
variable {B M om N hN}
namespace GlobalTheory.ThetaFibMax
theorem _root_.solution
    (hstd : ∀ᶠ v in Filter.cofinite, M.vac v = Set.indicator {x | ∀ i, x i ∈ v.adicCompletionIntegers F} 1)
    (hP3 : ∀ γ ∈ Lines σ W, ∀ f ∈ M.Pol B.ψ B.emb, ∃ f₁ ∈ M.Pol B.ψ B.emb,
      ActsD (evI F) (fun t => om (1, γ (Multiplicative.ofAdd t))) f f₁ ∧ ∀ f₂ : SInf F (Fin n × Fin d),
        ActsD (evI F) (fun t => om (1, γ (Multiplicative.ofAdd t))) f f₂ → f₂ = f₁)
    (hP4 : ∀ k ∈ KInf σ W B.emb, ∀ f ∈ M.Pol B.ψ B.emb, ∃ f₁ ∈ M.Pol B.ψ B.emb,
      Acts (evI F) (om (1, k)) f f₁ ∧ ∀ f₂ : SInf F (Fin n × Fin d), Acts (evI F) (om (1, k)) f f₂ → f₂ = f₁)
    {φ : ∀ v : Pl F, (Fin n × Fin d → Fv F v) → ℂ} (hφ : Good M φ)
    (A : Module.End ℂ (PolData B M)) (hA : A ∈ ops B om (PolData B M)) (f : M.Pol B.ψ B.emb) :
    ∃ f₁ : M.Pol B.ψ B.emb, (⟨A, Algebra.subset_adjoin hA⟩ : Alg B M om) • iota B M om N hN φ hφ f =
      iota B M om N hN φ hφ f₁ ∧
      ∀ P : Submodule ℂ (SInf F (Fin n × Fin d)), GlobalTheory.Published.ThetaSubInf M B.ψ B.emb om P → f.1 ∈ P → f₁.1 ∈ P := by
  have hs := good_std hstd hφ
  rw [iota_apply, smul_mk B M om N hN A hA]
  rcases hA with ⟨γ, hγ, hex, rfl⟩ | ⟨k, hk, hk', rfl⟩
  · obtain ⟨f₁, hf₁, hact, -⟩ := hP3 γ hγ f.1 f.2
    refine ⟨⟨f₁, hf₁⟩, ?_, fun P hP hfP => hP.2.2.2.1 γ hγ f.1 hfP f₁ hact⟩
    rw [iota_apply]
    congr 1
    exact Subtype.ext (derivOp_eq hex _ _ (hasDerivAt_pure' φ hφ.1 hs hact))
  · obtain ⟨f₁, hf₁, hact, -⟩ := hP4 k hk f.1 f.2
    refine ⟨⟨f₁, hf₁⟩, ?_, fun P hP hfP => hP.2.2.2.2 k hk f.1 hfP f₁ hact⟩
    rw [iota_apply]
    congr 1
    exact Subtype.ext (acts_pure' φ hφ.1 hs hact)
end GlobalTheory.ThetaFibMax
