-- Prove2me | solution 1 for GlobalTheory.T.exists_tensorDecomposition_commutingFamilies
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:22:28.095+00:00
-- url     : https://prove2.me/submissions/5bbd51e3-7f00-4466-ab1b-72c0f2f669be

import Mathlib
import Definitions.hex_fd.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsTensorDecompositionCommutingFamilies
import Definitions.hex_3f.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsTensorDecompositionCommutingFamiliesStatement
import Theorems.hex_02.hex_65.Thm_GlobalTheory_Chain_IoLift_position_tprod
import Theorems.hex_5a.hex_92.Thm_GlobalTheory_TensorDecomp_absIrr_of_irr
import Theorems.hex_03.hex_d6.Thm_GlobalTheory_TensorDecomp_eq_cyc_of_min
import Theorems.hex_ef.hex_00.Thm_GlobalTheory_TensorDecomp_mu_apply
import Theorems.hex_10.hex_6f.Thm_GlobalTheory_TensorDecomp_mu_update
import Theorems.hex_78.hex_9b.Thm_GlobalTheory_TensorDecomp_prodAt_base
import Theorems.hex_a6.hex_56.Thm_GlobalTheory_TensorIrr_eq_top_of_stable
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.TensorDecomp
open GlobalTheory.Chain.IoLift Module
section Cyclic
variable {ι : Type} {W : Type} [AddCommGroup W] [Module ℂ W] {G : ι → Type}
  (a : ∀ i, G i → Module.End ℂ W)
variable {a}
end Cyclic
end GlobalTheory.TensorDecomp
end
end
section
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.TensorDecomp
open GlobalTheory.Chain.IoLift Module
section Cyclic
variable {ι : Type} {W : Type} [AddCommGroup W] [Module ℂ W] {G : ι → Type}
  (a : ∀ i, G i → Module.End ℂ W)
variable {a}
end Cyclic
end GlobalTheory.TensorDecomp
end
end
section
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.TensorDecomp
open GlobalTheory.Chain.IoLift Module
theorem tensor_decomp : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] [Nontrivial W] (G : ι → Type) (a : ∀ i, G i → Module.End ℂ W), (∀ i j, i ≠ j → ∀ g h, a i g * a j h = a j h * a i g) → (∀ N : Submodule ℂ W, (∀ i g, ∀ x ∈ N, a i g x ∈ N) → N = ⊥ ∨ N = ⊤) → ∃ (X : ι → Type) (_ : ∀ i, AddCommGroup (X i)) (_ : ∀ i, Module ℂ (X i)) (_ : ∀ i, FiniteDimensional ℂ (X i)) (b : ∀ i, G i → Module.End ℂ (X i)) (m : ∀ i, X i →ₗ[ℂ] W) (e : (⨂[ℂ] i, X i) ≃ₗ[ℂ] W), (∀ i, Function.Injective (m i)) ∧ (∀ i g x, m i (b i g x) = a i g (m i x)) ∧ (∀ i, ∀ N : Submodule ℂ (X i), (∀ g, ∀ x ∈ N, b i g x ∈ N) → N = ⊥ ∨ N = ⊤) ∧ ∀ i g (x : ∀ i, X i), e (PiTensorProduct.tprod ℂ (Function.update x i (b i g (x i)))) = a i g (e (PiTensorProduct.tprod ℂ x)) := by
  intro ι _ _ W _ _ _ _ G a hc hirr
  classical
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : W)
  have hex : ∃ n, ∃ w : W, w ≠ 0 ∧ ∑ i, finrank ℂ (cyc a i w) = n := ⟨_, v₀, hv₀, rfl⟩
  obtain ⟨w₀, hw₀, hw₀n⟩ := Nat.find_spec hex
  have hmin : ∀ w : W, w ≠ 0 → ∑ i, finrank ℂ (cyc a i w₀) ≤ ∑ i, finrank ℂ (cyc a i w) := by
    intro w hw
    rw [hw₀n]
    exact Nat.find_min' hex ⟨w, hw, rfl⟩
  have hsec : ∀ i, ∃ t : cyc a i w₀ →ₗ[ℂ] alg a i, (ev a i w₀).rangeRestrict ∘ₗ t = LinearMap.id :=
    fun i => (ev a i w₀).rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  choose s hs0 using hsec
  have hs : ∀ i y, (s i y : Module.End ℂ W) w₀ = y := by
    intro i y
    exact congrArg Subtype.val (LinearMap.congr_fun (hs0 i) y)
  have hirr_i : ∀ i, ∀ N : Submodule ℂ (cyc a i w₀), (∀ g, ∀ x ∈ N, res a i w₀ g x ∈ N) → N = ⊥ ∨ N = ⊤ := by
    intro i N hN
    by_cases hN0 : N = ⊥
    · exact Or.inl hN0
    right
    have hmap : N.map (cyc a i w₀).subtype = cyc a i w₀ := by
      refine eq_cyc_of_min hc hmin i _ (Submodule.map_subtype_le _ _) ?_ ?_
      · rintro g _ ⟨y, hy, rfl⟩
        exact ⟨res a i w₀ g y, hN g y hy, rfl⟩
      · intro h
        exact hN0 (Submodule.map_injective_of_injective (cyc a i w₀).injective_subtype
          (h.trans (Submodule.map_bot _).symm))
    apply Submodule.map_injective_of_injective (cyc a i w₀).injective_subtype
    rw [hmap, Submodule.map_subtype_top]
  have habs : ∀ i, AbsIrr (res a i w₀) := by
    intro i
    haveI : Nontrivial (cyc a i w₀) :=
      ⟨⟨⟨w₀, self_mem_cyc i w₀⟩, 0, fun h => hw₀ (congrArg Subtype.val h)⟩⟩
    exact absIrr_of_irr _ (hirr_i i)
  obtain ⟨e0, he0⟩ : ∃ e0 : (⨂[ℂ] i, cyc a i w₀) →ₗ[ℂ] W,
      ∀ x, e0 (PiTensorProduct.tprod ℂ x) = mu hc s hs x :=
    ⟨PiTensorProduct.lift (mu hc s hs), fun x => PiTensorProduct.lift.tprod x⟩
  have hint : ∀ i g, e0 ∘ₗ intersection_update_fsHerm_neg_one i (res a i w₀ g) = a i g ∘ₗ e0 := by
    intro i g
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro x
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, position_tprod, he0]
    exact mu_update hc s hs x i g
  have hbase : e0 (PiTensorProduct.tprod ℂ (fun i => (⟨w₀, self_mem_cyc i w₀⟩ : cyc a i w₀))) = w₀ := by
    rw [he0, mu_apply]
    exact prodAt_base hc s hs Finset.univ
  have hsurj : LinearMap.range e0 = ⊤ := by
    have hstab : ∀ i g, ∀ x ∈ LinearMap.range e0, a i g x ∈ LinearMap.range e0 := by
      rintro i g _ ⟨t, rfl⟩
      have h := LinearMap.congr_fun (hint i g) t
      rw [LinearMap.comp_apply, LinearMap.comp_apply] at h
      exact LinearMap.mem_range.2 ⟨_, h⟩
    rcases hirr _ hstab with h | h
    · exfalso
      apply hw₀
      have hm : w₀ ∈ LinearMap.range e0 := ⟨_, hbase⟩
      rw [h] at hm
      exact (Submodule.mem_bot ℂ).1 hm
    · exact h
  have hker : LinearMap.ker e0 = ⊥ := by
    by_contra hne
    have hstab : ∀ i g, ∀ x ∈ LinearMap.ker e0, intersection_update_fsHerm_neg_one i (res a i w₀ g) x ∈ LinearMap.ker e0 := by
      intro i g x hx
      rw [LinearMap.mem_ker] at hx ⊢
      have h := LinearMap.congr_fun (hint i g) x
      simp only [LinearMap.comp_apply] at h
      rw [h, hx, map_zero]
    have htop := GlobalTheory.TensorIrr.eq_top_of_stable ι (fun i => cyc a i w₀) G (fun i => res a i w₀) habs
      (LinearMap.ker e0) hstab hne
    apply hw₀
    rw [← hbase]
    have hm : PiTensorProduct.tprod ℂ (fun i => (⟨w₀, self_mem_cyc i w₀⟩ : cyc a i w₀)) ∈ LinearMap.ker e0 := by
      rw [htop]
      exact Submodule.mem_top
    exact LinearMap.mem_ker.1 hm
  let e := LinearEquiv.ofBijective e0 ⟨LinearMap.ker_eq_bot.1 hker, LinearMap.range_eq_top.1 hsurj⟩
  refine ⟨fun i => cyc a i w₀, fun i => inferInstance, fun i => inferInstance, fun i => inferInstance,
    fun i => res a i w₀, fun i => (cyc a i w₀).subtype, e, fun i => (cyc a i w₀).injective_subtype,
    fun i g x => rfl, hirr_i, ?_⟩
  intro i g x
  show e0 _ = a i g (e0 _)
  rw [he0, he0]
  exact mu_update hc s hs x i g
end GlobalTheory.TensorDecomp
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
set_option maxHeartbeats 1000000
theorem solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] [Nontrivial W] (G : ι → Type) (a : ∀ i, G i → Module.End ℂ W), (∀ i j, i ≠ j → ∀ g h, a i g * a j h = a j h * a i g) → (∀ N : Submodule ℂ W, (∀ i g, ∀ x ∈ N, a i g x ∈ N) → N = ⊥ ∨ N = ⊤) → ∃ (X : ι → Type) (_ : ∀ i, AddCommGroup (X i)) (_ : ∀ i, Module ℂ (X i)) (_ : ∀ i, FiniteDimensional ℂ (X i)) (b : ∀ i, G i → Module.End ℂ (X i)) (m : ∀ i, X i →ₗ[ℂ] W) (e : (⨂[ℂ] i, X i) ≃ₗ[ℂ] W), (∀ i, Function.Injective (m i)) ∧ (∀ i g x, m i (b i g x) = a i g (m i x)) ∧ (∀ i, ∀ N : Submodule ℂ (X i), (∀ g, ∀ x ∈ N, b i g x ∈ N) → N = ⊥ ∨ N = ⊤) ∧ ∀ i g (x : ∀ i, X i), e (PiTensorProduct.tprod ℂ (Function.update x i (b i g (x i)))) = a i g (e (PiTensorProduct.tprod ℂ x)) := by
  first | exact @GlobalTheory.TensorDecomp.tensor_decomp | exact GlobalTheory.TensorDecomp.tensor_decomp | (intros; apply GlobalTheory.TensorDecomp.tensor_decomp <;> assumption)
