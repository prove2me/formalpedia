-- Prove2me | solution 1 for GlobalTheory.ThK.EvTwoNe.comp_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T02:23:06.040485+00:00
-- url     : https://prove2.me/submissions/2368bf78-7126-4355-8d86-e69095e08c05

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_07.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneZeroInsertionLinearApply
import Definitions.hex_63.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneDarbouxCoordinatesExistStatement
import Definitions.hex_6f.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneDarbouxCoordinatesCompatibleStatement
import Definitions.hex_cd.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicEvaluationPreservesSchwartzStatement
import Definitions.hex_5d.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalEvaluationSchwartzBruhatImageStatement
import Definitions.hex_55.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEigenIntertwinerModelsStatement
import Definitions.hex_6d.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerArchimedeanStatement
import Definitions.hex_35.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerSkewPlaneUniqueDual
import Definitions.hex_e1.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerExtension
import Definitions.hex_10.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsProductSchwartzGlue
import Definitions.hex_07.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairDoubleDescentModels
import Theorems.hex_da.hex_dc.Thm_GlobalTheory_ThK_EvTwoNe_infRel_surjective
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_54.hex_a6.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_good
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_c6.hex_eb.Thm_GlobalTheory_BigCell_e1
import Theorems.hex_6d.hex_a8.Thm_GlobalTheory_BigCell_e2
import Theorems.hex_76.hex_a9.Thm_GlobalTheory_BigCell_skew
import Theorems.hex_1e.hex_60.Thm_GlobalTheory_BigNZ_Fam_std
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_f0.hex_f4.Thm_GlobalTheory_FinWeil_IsHeis_skew
import Theorems.hex_51.hex_17.Thm_GlobalTheory_FunObj_SquareTriple_of_forall
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_61.hex_a1.Thm_GlobalTheory_RealWeil_Sm_good
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_73.hex_b7.Thm_GlobalTheory_TensUniq_pure_mem_schA
import Theorems.hex_41.hex_92.Thm_GlobalTheory_ThK_EvNeZero_pure_ne_zero
import Theorems.hex_65.hex_be.Thm_GlobalTheory_ThK_EvUniq_infRel_of_isEv
import Theorems.hex_97.hex_99.Thm_GlobalTheory_WeylFourier_pure_mem_schA
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.EvTwoNe
open GlobalTheory.ThK.PlaneEv
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThK.EvTwoNe
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (n d n₁ d₁ : ℕ) (X : Spc F E n) (W : Spc F E d) (X₁ : Spc F E n₁) (W₁ : Spc F E d₁) (M : Model σ X W) (χX χW : Chr F E) (om : Rep σ X W) (r s r' s' : ℕ),
    IsPair B M χX χW om r s r' s' → ∀ (H : Plane E n n₁) (H' : Plane E d d₁) (j₀ j₁ i₀ i₁ : ℕ) (Ma : Model σ X W₁) (oma : Rep σ X W₁) (r₁ s₁ : ℕ)
    (M₁ : Model σ X₁ W₁), H.IsAdapted σ B X X₁ j₀ j₁ → H'.IsAdapted σ B W W₁ i₀ i₁ → IsPair B Ma χX χW oma r s r₁ s₁ → M₁.IsGood B.ψ →
    ∀ e₁ e₂, IsEv B M Ma 1 H'.ι (iso0 n H') e₁ → IsEv B Ma M₁ H.ι 1 {u | ∃ z, u = Matrix.vecMulVec (incV F H.x) z} e₂ →
    ∃ Φ ∈ schA F (Fin n × Fin d), e₂ (e₁ Φ) ≠ 0 := by
  intro hP F E _ _ _ _ _ σ B n d n₁ d₁ X W X₁ W₁ M χX χW om r s r' s' hPr H H' j₀ j₁ i₀ i₁ Ma oma r₁ s₁ M₁ hH hH' hPa hM₁
    e₁ e₂ he₁ he₂
  obtain ⟨ei₁, ev₁, hei₁, hv₁, hl₁⟩ := he₁.loc
  obtain ⟨ei₂, ev₂, hei₂, hv₂, hl₂⟩ := he₂.loc
  have hR := GlobalTheory.ThK.EvUniq.infRel_of_isEv F E σ B n d d₁ r s r' s' i₀ i₁ X W W₁ H' M Ma hPr.base hPr.herm hPr.skew
    hPr.good hH' hPa.good e₁ he₁ ei₁ ev₁ hei₁ hv₁ hl₁
  have hsurj := infRel_surjective hP B hPr.base hPr.herm hPr.skew hPr.good hH' hPa.good ei₁ hei₁ hR
  obtain ⟨g, hg⟩ : ∃ g, ei₂ g ≠ 0 := by
    by_contra h
    push_neg at h
    exact hei₂ (ContinuousLinearMap.ext h)
  obtain ⟨f, rfl⟩ := hsurj g
  have hvacM : ∀ v, M.vac v ∈ SB _ := fun v => (hPr.good.vac v).1
  refine ⟨pure f M.vac, GlobalTheory.TensUniq.pure_mem_schA f M.vac hvacM hPr.good.std, ?_⟩
  rw [hl₁ f M.vac hvacM (Filter.Eventually.of_forall fun _ => rfl)]
  have e1 : (fun v => ev₁ v (M.vac v)) = Ma.vac := funext fun v => (hv₁ v).1
  rw [e1, hl₂ (ei₁ f) Ma.vac (fun v => (hPa.good.vac v).1) (Filter.Eventually.of_forall fun _ => rfl)]
  have e2 : (fun v => ev₂ v (Ma.vac v)) = M₁.vac := funext fun v => (hv₂ v).1
  rw [e2]
  exact GlobalTheory.ThK.EvNeZero.pure_ne_zero (ei₂ (ei₁ f)) hg M₁.vac (fun v => (hM₁.vac v).2.1) hM₁.std
end GlobalTheory.ThK.EvTwoNe
