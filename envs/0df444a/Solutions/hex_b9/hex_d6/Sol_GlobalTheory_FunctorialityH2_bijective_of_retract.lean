-- Prove2me | solution 1 for GlobalTheory.FunctorialityH2.bijective_of_retract
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T20:34:59.195325+00:00
-- url     : https://prove2.me/submissions/00aeb341-798e-46b5-b480-bb188a2d82f9

import Mathlib
import Definitions.hex_09.hex_e1.Def_Formalism_WachLatticeTwists_LatticeDualFibres_FibreDualStable
import Definitions.hex_22.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BijectiveOfRetract
import Theorems.hex_cf.hex_1c.Thm_GlobalTheory_FunctorialityH2_map_H2_id
import Theorems.hex_88.hex_42.Thm_GlobalTheory_FunctorialityH2_map_H2_comp
import Theorems.hex_c1.hex_24.Thm_GlobalTheory_FunctorialityH2_map_H2_sum
import Theorems.hex_ba.hex_ee.Thm_GlobalTheory_FunctorialityH2_phi_natural
import Theorems.hex_41.hex_67.Thm_GlobalTheory_FunctorialityH2_twist_equiv
import Theorems.hex_8a.hex_ca.Thm_GlobalTheory_FunctorialityH2_cont_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC
open GlobalTheory GlobalTheory.FunctorialityH2
variable {O : Type} [CommRing O] [TopologicalSpace O] [IsTopologicalRing O]
  {G : Type} [Group G] [TopologicalSpace G] (ε : G →* Oˣ) (z : H2 (twist ε O))
namespace GlobalTheory.FunctorialityH2
theorem _root_.solution (M : Type) [AddCommGroup M] [Module O M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [ContinuousConstSMul O M] [ContinuousSMul O M]
    {ι κ : Type} [Fintype ι] [Fintype κ]
    (N : ι → Type) [∀ j, AddCommGroup (N j)] [∀ j, Module O (N j)] [∀ j, TopologicalSpace (N j)]
    [∀ j, IsTopologicalAddGroup (N j)] [∀ j, ContinuousConstSMul O (N j)]
    [∀ j, ContinuousSMul O (N j)]
    (N' : κ → Type) [∀ i, AddCommGroup (N' i)] [∀ i, Module O (N' i)] [∀ i, TopologicalSpace (N' i)]
    [∀ i, IsTopologicalAddGroup (N' i)] [∀ i, ContinuousConstSMul O (N' i)]
    [∀ i, ContinuousSMul O (N' i)]
    (p : ∀ j, M →ₗ[O] N j) (s : ∀ j, N j →ₗ[O] M) (p' : ∀ i, M →ₗ[O] N' i)
    (s' : ∀ i, N' i →ₗ[O] M) (hp : ∀ j, Continuous (p j)) (hs : ∀ j, Continuous (s j))
    (hp' : ∀ i, Continuous (p' i)) (hs' : ∀ i, Continuous (s' i))
    (hid : ∀ m, ∑ j, s j (p j m) + ∑ i, s' i (p' i m) = m)
    (hN : ∀ j, Function.Bijective (phi ε z (N j)))
    (hN' : ∀ i, Function.Bijective (phi ε z (N' i))) :
    Function.Bijective (phi ε z M) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro m hm
    have h1 : ∀ j, p j m = 0 := fun j => (injective_iff_map_eq_zero _).1 (hN j).1 _ (by
      rw [← phi_natural ε z M (N j) (p j) (hp j) (twist_equiv ε (p j)), hm, map_zero])
    have h2 : ∀ i, p' i m = 0 := fun i => (injective_iff_map_eq_zero _).1 (hN' i).1 _ (by
      rw [← phi_natural ε z M (N' i) (p' i) (hp' i) (twist_equiv ε (p' i)), hm, map_zero])
    rw [← hid m]
    simp [h1, h2]
  · intro w
    choose n hn using fun j =>
      (hN j).2 (mapH2 (twist ε M) (twist ε (N j)) (p j) (hp j) (twist_equiv ε (p j)) w)
    choose n' hn' using fun i =>
      (hN' i).2 (mapH2 (twist ε M) (twist ε (N' i)) (p' i) (hp' i) (twist_equiv ε (p' i)) w)
    refine ⟨∑ j, s j (n j) + ∑ i, s' i (n' i), ?_⟩
    have k1 : ∀ j, phi ε z M (s j (n j)) = mapH2 (twist ε M) (twist ε M) (s j ∘ₗ p j)
        ((hs j).comp (hp j)) (twist_equiv ε _) w := by
      intro j
      rw [← phi_natural ε z (N j) M (s j) (hs j) (twist_equiv ε (s j)), hn j,
        map_H2_comp (twist ε M) (twist ε (N j)) (twist ε M) (p j) (hp j) (twist_equiv ε _) (s j)
          (hs j) (twist_equiv ε _)]
      rfl
    have k2 : ∀ i, phi ε z M (s' i (n' i)) = mapH2 (twist ε M) (twist ε M) (s' i ∘ₗ p' i)
        ((hs' i).comp (hp' i)) (twist_equiv ε _) w := by
      intro i
      rw [← phi_natural ε z (N' i) M (s' i) (hs' i) (twist_equiv ε (s' i)), hn' i,
        map_H2_comp (twist ε M) (twist ε (N' i)) (twist ε M) (p' i) (hp' i) (twist_equiv ε _) (s' i)
          (hs' i) (twist_equiv ε _)]
      rfl
    rw [map_add, map_sum, map_sum, Finset.sum_congr rfl (fun j _ => k1 j),
      Finset.sum_congr rfl (fun i _ => k2 i), ← LinearMap.sum_apply, ← LinearMap.sum_apply,
      ← map_H2_sum (twist ε M) (twist ε M) _ _ _ _ (cont_sum _ _ fun j => (hs j).comp (hp j))
        (twist_equiv ε _),
      ← map_H2_sum (twist ε M) (twist ε M) _ _ _ _ (cont_sum _ _ fun i => (hs' i).comp (hp' i))
        (twist_equiv ε _),
      ← LinearMap.add_apply,
      ← map_H2_add (twist ε M) (twist ε M) _ _ _ _ _ _
        ((cont_sum _ _ fun j => (hs j).comp (hp j)).add
          (cont_sum _ _ fun i => (hs' i).comp (hp' i))) (twist_equiv ε _),
      map_H2_congr (twist ε M) (twist ε M)
        (LinearMap.ext fun m => by simpa using hid m : (∑ j, s j ∘ₗ p j) + ∑ i, s' i ∘ₗ p' i =
          LinearMap.id) _ _ continuous_id (fun _ _ => rfl), map_H2_id]
    rfl
end GlobalTheory.FunctorialityH2
