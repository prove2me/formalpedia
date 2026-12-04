-- Prove2me | solution 1 for GlobalTheory.PlaceComp.IntLocal.mem_intA_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T19:46:42.099523+00:00
-- url     : https://prove2.me/submissions/c8f580e0-dba8-470f-9364-f655fab7ee8e

import Mathlib
import Definitions.hex_b8.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIdemOfAlgebraMap
import Definitions.hex_c4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemIntegralFiniteAdelesTensorIffLocalOrders
import Theorems.hex_88.hex_fb.Thm_GlobalTheory_PlaceComp_IntLocal_exists_int_generators
import Theorems.hex_02.hex_8b.Thm_GlobalTheory_PlaceComp_IntLocal_exists_coeff
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_ad.hex_88.Thm_GlobalTheory_LatticeLocalGlobal_exists_coeff
import Theorems.hex_6c.hex_53.Thm_GlobalTheory_PlaceComp_evF_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField GlobalTheory.PlaceComp
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.PlaceComp GlobalTheory.PlaceComp.IntLocal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.PlaceComp.IntLocal
theorem _root_.solution :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
      (z : Af F ⊗[F] E),
      z ∈ intA F E ↔ ∀ v : HeightOneSpectrum (𝓞 F), evF E v z ∈ ordAt E v := by
  intro F E _ _ _ _ _ z
  constructor
  · intro hz v
    induction hz using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨a, ha, x, rfl⟩ := hy
      exact Subring.subset_closure ⟨_, ha v, x, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | neg y _ hy => rw [map_neg]; exact neg_mem hy
  · intro h
    obtain ⟨k, x, hx⟩ := exists_int_generators E
    choose a ha ea using fun v => exists_coeff x hx v _ (h v)
    let A : Fin k → Af F := fun j =>
      ⟨fun v => a v j, Filter.Eventually.of_forall fun v => ha v j⟩
    have e : z = ∑ j, A j ⊗ₜ[F] (x j : E) := by
      apply evF_ext
      intro v
      rw [ea v, map_sum]
      exact Finset.sum_congr rfl fun j _ => rfl
    rw [e]
    exact sum_mem fun j _ => AddSubgroup.subset_closure ⟨A j, fun v => ha v j, x j, rfl⟩
end GlobalTheory.PlaceComp.IntLocal
