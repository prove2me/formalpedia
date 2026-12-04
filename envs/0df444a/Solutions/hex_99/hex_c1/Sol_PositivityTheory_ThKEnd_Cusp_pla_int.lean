-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Cusp.pla_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:03:47.532308+00:00
-- url     : https://prove2.me/submissions/988c1222-c24f-4462-b3c4-f95c25565503

import Definitions.hex_cd.hex_7a.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_KeyThree
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_b1.hex_78.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_PlaContinuous
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_3b.hex_50.Thm_GlobalTheory_OpTrace_IsTraceClass_add
import Theorems.hex_e7.hex_e9.Thm_GlobalTheory_Orb_HasOrbInt_add
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_SplitHecke_IntM_add
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Cusp
open scoped TensorProduct
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace PositivityTheory.ThKEnd.Cusp
theorem _root_.solution (z : AE F E) : ∀ᶠ v : Pl F in cofinite, ∀ t : E →ₐ[F] Fv F v, piW t z ∈ v.adicCompletionIntegers F := by
  induction z using TensorProduct.induction_on with
  | zero => exact Eventually.of_forall fun v t => by rw [map_zero]; exact zero_mem _
  | add y z hy hz => filter_upwards [hy, hz] with v h h' t using by rw [map_add]; exact add_mem (h t) (h' t)
  | tmul a e =>
    have : Algebra.IsAlgebraic ℤ E := IsFractionRing.comap_isAlgebraic_iff.2 (inferInstance : Algebra.IsAlgebraic ℚ E)
    obtain ⟨d, hd, hi⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ℤ) e).exists_integral_multiple
    have hd' : (d : F) ≠ 0 := Int.cast_ne_zero.2 hd
    have h1 : ∀ᶠ v : Pl F in cofinite, algebraMap F (Fv F v) (d : F)⁻¹ ∈ v.adicCompletionIntegers F :=
      (algebraMap F (Af F) (d : F)⁻¹).2
    have h2 : ∀ᶠ v : Pl F in cofinite, evFin F v a ∈ v.adicCompletionIntegers F := a.2.2
    filter_upwards [h1, h2] with v hv hv' t
    have h3 : t (d • e) ∈ v.adicCompletionIntegers F := apply_coe_mem t (⟨d • e, hi⟩ : 𝓞 E)
    have h4 : t e = algebraMap F (Fv F v) (d : F)⁻¹ * t (d • e) := by
      rw [← Int.cast_smul_eq_zsmul F, map_smul, Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hd', map_one, one_mul]
    show evFin F v a * t e ∈ _
    rw [h4]
    exact mul_mem hv' (mul_mem hv h3)
end PositivityTheory.ThKEnd.Cusp
