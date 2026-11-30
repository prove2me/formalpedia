-- Prove2me | solution 1 for UpperTheory.V.Loc.Thick.step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:34:23.532612+00:00
-- url     : https://prove2.me/submissions/c7d24c59-9891-4de2-85a3-575daad5b1dd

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
namespace UpperTheory.V.Loc.Thick
theorem _root_.solution [Module.Finite E B] (hπ : ∀ a, π a = 0 → IsNilpotent a) (J : Ideal B) (hJ : J ≠ ⊥) :
    ∃ (J' : Ideal B) (t : B) (f : B →ₗ[E] E), J' < J ∧ t ∈ J ∧ f t = 1 ∧ (∀ j ∈ J, ∀ a, f (a * j) = π a * f j) ∧
      ∀ j ∈ J, f j = 0 → j ∈ J' := by
  haveI : IsNoetherianRing B := isNoetherian_of_tower E inferInstance
  have hn : IsNilpotent (RingHom.ker π) :=
    (Ideal.FG.isNilpotent_iff_le_nilradical (IsNoetherian.noetherian _)).2 fun a ha => hπ a ha
  have h1 : ¬ J ≤ RingHom.ker π * J := by
    intro h
    obtain ⟨k, hk⟩ := hn
    have : ∀ i, J ≤ RingHom.ker π ^ i * J := by
      intro i
      induction i with
      | zero => simp
      | succ i ih => exact ih.trans (by rw [pow_succ, mul_assoc]; exact Ideal.mul_mono_right h)
    exact hJ (by simpa [hk] using this k)
  obtain ⟨t, ht, ht'⟩ := Set.not_subset.1 h1
  obtain ⟨f, hf1, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
    (p := (RingHom.ker π * J).restrictScalars E) ht' inferInstance
  have hf0 : ∀ x ∈ RingHom.ker π * J, f x = 0 := fun x hx =>
    (Submodule.mem_bot E).1 (hf ▸ Submodule.mem_map_of_mem hx)
  have hm : ∀ j ∈ J, ∀ a, f (a * j) = π a * f j := by
    intro j hj a
    have := hf0 ((a - algebraMap E B (π a)) * j) (Ideal.mul_mem_mul (by simp [RingHom.mem_ker]) hj)
    rw [sub_mul, map_sub, ← Algebra.smul_def, map_smul, sub_eq_zero] at this
    exact this
  let J' : Ideal B :=
    { carrier := {j | j ∈ J ∧ f j = 0}
      zero_mem' := ⟨J.zero_mem, map_zero f⟩
      add_mem' := fun ha hb => ⟨J.add_mem ha.1 hb.1, by rw [map_add, ha.2, hb.2, add_zero]⟩
      smul_mem' := fun c j hj => ⟨J.smul_mem c hj.1, by rw [smul_eq_mul, hm j hj.1, hj.2, mul_zero]⟩ }
  refine ⟨J', t, (f t)⁻¹ • f, lt_of_le_of_ne (fun j hj => hj.1) fun h => hf1 (show t ∈ J' from h ▸ ht).2, ht,
    by simp [hf1], fun j hj a => by simp [hm j hj a, mul_left_comm], fun j hj h => ⟨hj, by simpa [hf1] using h⟩⟩
end UpperTheory.V.Loc.Thick
