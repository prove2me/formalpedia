-- Prove2me | solution 1 for GlobalTheory.TamOne.coe_intLoc_eq_locOrder
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:15:08.311941+00:00
-- url     : https://prove2.me/submissions/f2ce8a4d-4760-407b-aa51-0371f39e695a

import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_38.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalUnitaryConjugateTranspose
import Theorems.hex_de.hex_70.Thm_GlobalTheory_TamOne_algebraMap_locAlg_tmul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_44.hex_0e.Thm_GlobalTheory_SelfDualGenus_locEmb_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdelicU GlobalTheory.TamOne
open GlobalTheory GlobalTheory.TamOne
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.TamOne
theorem _root_.solution (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))) :
    ((intLoc (maximalRealSubfield E) E v : Subring _) :
        Set (Fv (maximalRealSubfield E) v ⊗[maximalRealSubfield E] E)) =
      ((GlobalTheory.SelfDualGenus.locOrder v : Subalgebra _ _) : Set (GlobalTheory.SelfDualGenus.LocAlg v)) := by
  apply Set.Subset.antisymm
  · intro z hz
    have h : (intLoc (maximalRealSubfield E) E v).toAddSubgroup ≤
        (GlobalTheory.SelfDualGenus.locOrder v).toSubring.toAddSubgroup := by
      change AddSubgroup.closure _ ≤ _
      rw [AddSubgroup.closure_le]
      rintro _ ⟨a, ha, x, rfl⟩
      have e : (a ⊗ₜ[maximalRealSubfield E] (x : E) : GlobalTheory.SelfDualGenus.LocAlg v) =
          algebraMap (v.adicCompletionIntegers (maximalRealSubfield E)) (GlobalTheory.SelfDualGenus.LocAlg v)
            ⟨a, ha⟩ * GlobalTheory.SelfDualGenus.locEmb v x := by
        rw [GlobalTheory.SelfDualGenus.locEmb_apply, algebraMap_locAlg_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
      change _ ∈ GlobalTheory.SelfDualGenus.locOrder v
      rw [e]
      exact mul_mem (Subalgebra.algebraMap_mem _ _) (GlobalTheory.SelfDualGenus.locEmb_mem_locOrder v x)
    exact h hz
  · intro z hz
    change z ∈ GlobalTheory.SelfDualGenus.locOrder v at hz
    induction hz using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      exact tmul_mem_intLoc (one_mem _) a
    | algebraMap a =>
      rw [algebraMap_locAlg_tmul]
      exact tmul_mem_intLoc (F := maximalRealSubfield E) (E := E) (v := v) a.2 (1 : 𝓞 E)
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
end GlobalTheory.TamOne
