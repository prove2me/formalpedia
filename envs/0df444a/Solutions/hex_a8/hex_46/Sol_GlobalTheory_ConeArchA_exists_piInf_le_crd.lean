-- Prove2me | solution 1 for GlobalTheory.ConeArchA.exists_piInf_le_crd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T00:08:45.825588+00:00
-- url     : https://prove2.me/submissions/de2af8ac-9544-4725-8f23-e5760b653986

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_78.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerGlobalEval
import Definitions.hex_65.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableIdelesPowerDecay
import Definitions.hex_4c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartEqual
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ConeArchA
open GlobalTheory.XTermDecay GlobalTheory.HeisSchA GlobalTheory.DiffDecay GlobalTheory.EvZeroInf GlobalTheory.Published.Metaplectic GlobalTheory.ConeArchB
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ConeArchA
theorem _root_.solution (τ : ∀ w : InfinitePlace F, EmbOver E w) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z : AE F E, 1 + ∑ w, ‖piInf (τ w) z‖ ≤
      A * (1 + ∑ i, ∑ v : InfinitePlace F, ‖(GlobalTheory.XTermMaj.crd F E z i).1 v‖) := by
  set A := ∑ i, ∑ w, ‖(τ w).1 (Module.finBasis F E i)‖ with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨1 + A, by linarith, fun z => ?_⟩
  set x := GlobalTheory.XTermMaj.crd F E z with hx
  have hz : z = ∑ i, x i ⊗ₜ[F] Module.finBasis F E i := by
    rw [← (Algebra.TensorProduct.basis (AF F) (Module.finBasis F E)).sum_equivFun z]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.TensorProduct.basis_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rfl
  have h1 : ∑ w, ‖piInf (τ w) z‖ ≤ A * ∑ i, ∑ v : InfinitePlace F, ‖(x i).1 v‖ := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    conv_lhs => rw [hz, map_sum]
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    change ‖InfinitePlace.Completion.extensionEmbedding w ((x i).1 w) * (τ w).1 _‖ ≤ _
    rw [norm_mul, (InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero (map_zero _), mul_comm]
    gcongr
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ w, ‖(τ w).1 (Module.finBasis F E i)‖)
      (fun _ _ => by positivity) (Finset.mem_univ i))
    exact Finset.single_le_sum (f := fun w => ‖(τ w).1 (Module.finBasis F E i)‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ w)
  have h2 : 0 ≤ ∑ i, ∑ v : InfinitePlace F, ‖(x i).1 v‖ := by positivity
  nlinarith
end GlobalTheory.ConeArchA
