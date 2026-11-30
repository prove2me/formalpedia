-- Prove2me | solution 1 for UpperTheory.V.Loc.Thick.Red.desc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:34:19.625206+00:00
-- url     : https://prove2.me/submissions/e1544ea9-c41d-44bb-b813-63f688f15554

import Mathlib
import Definitions.hex_7e.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TypeDeformAlg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.Thick
variable {Q E B : Type} [Field Q] [Field E] [CommRing B] [Algebra Q E] [Algebra Q B] [Algebra E B]
  [IsScalarTower Q E B] (π : B →ₐ[E] E)
variable {π}
variable {X X' : Type} [AddCommGroup X] [Module B X] [Module Q X] [AddCommGroup X'] [Module E X'] [Module Q X']
  {p : X →ₗ[Q] X'} {Λ : (B →ₗ[E] E) → X →ₗ[Q] X'}
omit [Algebra Q E] [Algebra Q B] [IsScalarTower Q E B]
namespace UpperTheory.V.Loc.Thick
namespace Red
theorem _root_.solution (h : Red π p Λ) {J J' : Ideal B} {t : B} {f : B →ₗ[E] E} (ht : t ∈ J)
    (hft : f t = 1) (hf : ∀ j ∈ J, ∀ a, f (a * j) = π a * f j) (hJ : ∀ j ∈ J, f j = 0 → j ∈ J')
    {y : X} (hy : y ∈ (J • ⊤ : Submodule B X)) {x : X} (hx : p x = Λ f y) :
    y - t • x ∈ (J' • ⊤ : Submodule B X) := by
  have h1 : ∃ z, p z = Λ f y ∧ y - t • z ∈ (J' • ⊤ : Submodule B X) := by
    refine Submodule.smul_induction_on hy (fun j hj w _ => ⟨algebraMap E B (f j) • w, ?_, ?_⟩) ?_
    · rw [h.smul, h.form f j (hf j hj)]; simp
    · rw [smul_smul, ← sub_smul]
      refine Submodule.smul_mem_smul (hJ _ (J.sub_mem hj (J.mul_mem_right _ ht)) ?_) trivial
      rw [map_sub, mul_comm, hf t ht, hft]; simp
    · rintro a b ⟨z, h1, h2⟩ ⟨w, h3, h4⟩
      refine ⟨z + w, by rw [map_add, map_add, h1, h3], ?_⟩
      convert Submodule.add_mem _ h2 h4 using 1
      rw [smul_add]; abel
  obtain ⟨z, h1, h2⟩ := h1
  have h3 : t • (z - x) ∈ (J' • ⊤ : Submodule B X) := by
    refine Submodule.smul_induction_on (p := fun w => t • w ∈ (J' • ⊤ : Submodule B X))
      (h.ker (z - x) (by rw [map_sub, h1, hx, sub_self])) (fun j hj w _ => ?_) fun a b ha hb => ?_
    · rw [smul_smul]
      refine Submodule.smul_mem_smul (hJ _ (J.mul_mem_right _ ht) ?_) trivial
      rw [mul_comm, hf t ht, RingHom.mem_ker.1 hj, zero_mul]
    · rw [smul_add]; exact Submodule.add_mem _ ha hb
  convert Submodule.add_mem _ h2 h3 using 1
  rw [smul_sub]; abel
end Red
end UpperTheory.V.Loc.Thick
