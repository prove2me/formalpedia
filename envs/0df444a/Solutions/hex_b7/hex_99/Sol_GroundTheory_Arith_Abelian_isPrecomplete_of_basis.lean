-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.isPrecomplete_of_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:36:51.094086+00:00
-- url     : https://prove2.me/submissions/22165a10-51a8-49ce-ba39-830a8bfb7ba0

import Mathlib
import Definitions.hex_02.hex_58.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_CompleteIntegralClosure
import Theorems.hex_c1.hex_46.Thm_GroundTheory_Arith_Abelian_mem_ideal_smul_top_self_iff
import Theorems.hex_77.hex_d1.Thm_GroundTheory_Arith_Abelian_mem_ideal_smul_top_iff_repr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
noncomputable section
open IsLocalRing
variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Finite ι]
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (I : Ideal R) [IsPrecomplete I R] (b : Module.Basis ι R M) :
    IsPrecomplete I M := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨fun f hf => ?_⟩
  have hc : ∀ i, ∃ c : R, ∀ n, b.repr (f n) i ≡ c [SMOD (I ^ n • ⊤ : Submodule R R)] := fun i =>
    IsPrecomplete.prec inferInstance fun {m n} hmn => by
      have h := hf hmn
      rw [SModEq.sub_mem, mem_ideal_smul_top_iff_repr b] at h
      rw [SModEq.sub_mem, mem_ideal_smul_top_self_iff]
      simpa using h i
  choose c hc using hc
  refine ⟨∑ i, c i • b i, fun n => ?_⟩
  rw [SModEq.sub_mem, mem_ideal_smul_top_iff_repr b]
  intro i
  have h := hc i n
  rw [SModEq.sub_mem, mem_ideal_smul_top_self_iff] at h
  simpa [b.repr_sum_self, Finsupp.single_apply] using h
end GroundTheory.Arith.Abelian
