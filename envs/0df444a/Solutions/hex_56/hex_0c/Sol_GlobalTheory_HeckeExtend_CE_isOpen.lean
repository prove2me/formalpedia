-- Prove2me | solution 1 for GlobalTheory.HeckeExtend.CE_isOpen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:04:06.784058+00:00
-- url     : https://prove2.me/submissions/c795cab5-7e48-4fbf-830e-0579574c7172

import Mathlib
import Definitions.hex_05.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntFOneMul
import Definitions.hex_51.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenNsmulAdelicCompletionOfVectorSet
import Definitions.hex_a2.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenIntegralTensorAdeleMultiples
import Theorems.hex_69.hex_71.Thm_GlobalTheory_HeckeExtend_intF_isOpen
import Theorems.hex_08.hex_f3.Thm_GlobalTheory_HeckeExtend_exists_intF_one_mul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_24.hex_f8.Thm_GlobalTheory_SplitFlip_CondLE_mul
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF GlobalTheory.HeckeExtend
noncomputable section
namespace GlobalTheory.HeckeExtend
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (N : ℕ), 0 < N → IsOpen (CE F E N : Set (AF F ⊗[F] E)) := by
  intro F E _ _ _ _ _ N hN
  haveI : IsTopologicalAddGroup (AF F ⊗[F] E) := IsModuleTopology.topologicalAddGroup (AF F) _
  haveI : Module.Finite F E := Module.Finite.of_restrictScalars_finite ℚ _ _
  let b₀ := Module.finBasis F E
  have hint : ∀ i, ∃ d : ℕ, 0 < d ∧ IsIntegral ℤ ((d : E) * b₀ i) := by
    intro i
    have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
    have : Algebra.IsAlgebraic ℤ E := Algebra.IsAlgebraic.trans ℤ ℚ E
    obtain ⟨y, hy, h⟩ := IsAlgebraic.exists_integral_multiple (R := ℤ) (z := b₀ i) (Algebra.IsAlgebraic.isAlgebraic _)
    refine ⟨(y * y).natAbs, Int.natAbs_pos.2 (mul_ne_zero hy hy), ?_⟩
    have h1 : (((y * y).natAbs : ℕ) : E) = (y : E) * (y : E) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg (mul_self_nonneg y), Int.cast_mul]
    rw [h1, mul_assoc]
    rw [zsmul_eq_mul] at h
    exact (isIntegral_algebraMap (x := y)).mul h
  choose d hd hdint using hint
  let B := Algebra.TensorProduct.basis (AF F) b₀
  let U : Set (AF F ⊗[F] E) := ⋂ i, (fun z => B.repr z i) ⁻¹' intF F (N * d i)
  have hU : IsOpen U := by
    refine isOpen_iInter_of_finite fun i => (intF_isOpen F _ (Nat.mul_pos hN (hd i))).preimage ?_
    exact IsModuleTopology.continuous_of_linearMap (B.coord i)
  have h0 : (0 : AF F ⊗[F] E) ∈ U := by
    refine Set.mem_iInter.2 fun i => ⟨0, fun v => zero_mem _, ?_⟩
    show (B.repr 0 i).2 = (N * d i) • 0
    rw [map_zero, smul_zero]
    rfl
  have hsub : U ⊆ (CE F E N : Set (AF F ⊗[F] E)) := by
    intro z hz
    have hz' : ∀ i, B.repr z i ∈ intF F (N * d i) := fun i => Set.mem_iInter.1 hz i
    choose s hs hsx using fun i => exists_intF_one_mul (N * d i) (Nat.mul_pos hN (hd i)) (hz' i)
    refine mem_CE.2 ⟨∑ i, algebraMap (AF F) (AF F ⊗[F] E) (s i) * incAF F E ((⟨(d i : E) * b₀ i, hdint i⟩ : 𝓞 E) : E),
      sum_mem fun i _ => AddSubgroup.subset_closure ⟨s i, hs i, ⟨(d i : E) * b₀ i, hdint i⟩, rfl⟩, ?_⟩
    rw [Finset.smul_sum]
    conv_rhs => rw [← B.sum_repr z]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hsx i, Algebra.TensorProduct.basis_apply, nsmul_eq_mul, Algebra.smul_def]
    have h1 : incAF F E ((d i : E) * b₀ i) = (d i : AF F ⊗[F] E) * (1 ⊗ₜ b₀ i) := by
      rw [map_mul, map_natCast]
      rfl
    have hc : ((⟨(d i : E) * b₀ i, hdint i⟩ : 𝓞 E) : E) = (d i : E) * b₀ i := rfl
    rw [hc, h1, map_mul, map_natCast]
    push_cast
    ring
  exact (CE F E N).isOpen_of_mem_nhds (g := 0) (Filter.mem_of_superset (hU.mem_nhds h0) hsub)
end GlobalTheory.HeckeExtend
