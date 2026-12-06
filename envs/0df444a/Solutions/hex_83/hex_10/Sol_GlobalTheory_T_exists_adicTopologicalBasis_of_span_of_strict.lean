-- Prove2me | solution 1 for GlobalTheory.T.exists_adicTopologicalBasis_of_span_of_strict
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:30:49.70172+00:00
-- url     : https://prove2.me/submissions/94be3dc4-7046-4a27-9c32-777ea8c4a306

import Mathlib
import Definitions.hex_3c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAdicTopologicalBasisOfSpanOfStrict
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_23.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAdicTopologicalBasisOfSpanOfStrictStatement
import Theorems.hex_05.hex_bb.Thm_GlobalTheory_BSP_TopBasisCons_Approx_add
import Theorems.hex_0a.hex_20.Thm_GlobalTheory_BSP_TopBasisCons_Approx_approx
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_BSP_TopBasisCons_Approx_finite
import Theorems.hex_9b.hex_bb.Thm_GlobalTheory_BSP_TopBasisCons_Approx_mul
import Theorems.hex_ab.hex_34.Thm_GlobalTheory_BSP_TopBasisCons_approx_single
import Theorems.hex_0e.hex_32.Thm_GlobalTheory_BSP_TopBasisCons_exists_approx
import Theorems.hex_4e.hex_c0.Thm_GlobalTheory_BSP_TopBasisCons_exists_step
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
noncomputable section
namespace GlobalTheory.BSP.TopBasisCons
variable {S A : Type} [CommRing S] [CommRing A] {s : S →+* A} {I : Ideal S} {ι : Type} {b : ι → A}
theorem smodEq_iff (x y : S) (n : ℕ) : x ≡ y [SMOD (I ^ n • ⊤ : Submodule S S)] ↔ x - y ∈ I ^ n := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
end GlobalTheory.BSP.TopBasisCons
end
end
section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
noncomputable section
namespace GlobalTheory.BSP.TopBasisCons
variable {S A : Type} [CommRing S] [CommRing A] {s : S →+* A} {I : Ideal S} {ι : Type} {b : ι → A}
theorem Approx.eq_zero (hH : IsHausdorff I S)
    (hst : ∀ n : ℕ, ∃ m : ℕ, ∀ a : ι →₀ S, a.sum (fun i y => s y * b i) ∈ (I ^ m).map s → ∀ i, a i ∈ I ^ n)
    {h : ι → S} (hh : Approx s I b 0 h) : h = 0 := by
  classical
  funext i
  refine hH.haus (h i) fun n => ?_
  rw [smodEq_iff, sub_zero]
  obtain ⟨m, hm⟩ := hst n
  obtain ⟨F, hF, hs⟩ := hh (max n m)
  by_cases hi : i ∈ F
  · have key := hm (Finsupp.onFinset F (fun j => if j ∈ F then h j else 0)
      (fun j hj => by by_contra hj'; simp [hj'] at hj)) ?_ i
    · simpa [hi] using key
    · rw [Finsupp.onFinset_sum _ (fun j => by simp)]
      have e : ∑ j ∈ F, s (if j ∈ F then h j else 0) * b j = -(0 - ∑ j ∈ F, s (h j) * b j) := by
        rw [zero_sub, neg_neg]
        exact Finset.sum_congr rfl fun j hj => by rw [if_pos hj]
      rw [e]
      exact neg_mem (Ideal.map_mono (Ideal.pow_le_pow_right (le_max_right n m)) hs)
  · exact Ideal.pow_le_pow_right (le_max_left n m) (hF i hi)
end GlobalTheory.BSP.TopBasisCons
end
end
section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory.BSP.TopBasisCons
theorem GlobalTheory.BSP.exists_topBasis_of_span_of_strict : ∀ (S A : Type) [CommRing S] [CommRing A] (s : S →+* A)
    (I : Ideal S) (ι : Type) (b : ι → A) (i₀ : ι), b i₀ = 1 → I.FG → IsAdicComplete I S →
    IsAdicComplete (I.map s) A → (∀ x : A, ∃ a : ι →₀ S, x - a.sum (fun i y => s y * b i) ∈ I.map s) →
    (∀ n : ℕ, ∃ m : ℕ, ∀ a : ι →₀ S, a.sum (fun i y => s y * b i) ∈ (I ^ m).map s → ∀ i, a i ∈ I ^ n) →
    ∃ TB : TopBasis s I ι, TB.b = b := by
  intro S A _ _ s I ι b i₀ hb0 _ hS hA hsp hst
  classical
  choose! g hg1 hg2 using exists_step (s := s) (I := I) (b := b) hsp
  have hex : ∀ x, ∃ f, Approx s I b x f := exists_approx hS.toIsPrecomplete g hg1 hg2
  choose coef hcoef using hex
  have huniq : ∀ {x : A} {f g : ι → S}, Approx s I b x f → Approx s I b x g → f = g := by
    intro x f g hf hg
    have h := hf.add (hg.mul (-1))
    have e : x + s (-1) * x = 0 := by simp
    rw [e] at h
    have := h.eq_zero hS.toIsHausdorff hst
    funext i
    have hi := congrFun this i
    simp only [Pi.add_apply, Pi.zero_apply, neg_one_mul] at hi
    exact sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact hi)
  let c : ι → A →+ S := fun i =>
    AddMonoidHom.mk' (fun x => coef x i) fun x y => congrFun (huniq (hcoef (x + y)) ((hcoef x).add (hcoef y))) i
  refine ⟨⟨b, c, ?_, ?_, ?_, ?_, ?_, hA, i₀, hb0⟩, rfl⟩
  · intro i a x
    change coef (s a * x) i = a * coef x i
    rw [huniq (hcoef (s a * x)) ((hcoef x).mul a)]
  · intro i
    change coef (b i) i = 1
    rw [huniq (hcoef (b i)) (approx_single i)]
    simp
  · intro i j hij
    change coef (b j) i = 0
    rw [huniq (hcoef (b j)) (approx_single j)]
    exact Pi.single_eq_of_ne hij _
  · intro x n
    exact (hcoef x).finite n
  · intro x n F hF
    exact (hcoef x).approx n F hF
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
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
set_option maxHeartbeats 1000000
theorem solution : ∀ (S A : Type) [CommRing S] [CommRing A] (s : S →+* A) (I : Ideal S) (ι : Type) (b : ι → A) (i₀ : ι), b i₀ = 1 → I.FG → IsAdicComplete I S → IsAdicComplete (I.map s) A → (∀ x : A, ∃ a : ι →₀ S, x - a.sum (fun i y => s y * b i) ∈ I.map s) → (∀ n : ℕ, ∃ m : ℕ, ∀ a : ι →₀ S, a.sum (fun i y => s y * b i) ∈ (I ^ m).map s → ∀ i, a i ∈ I ^ n) → ∃ TB : TopBasis s I ι, TB.b = b := by
  first | exact @GlobalTheory.BSP.exists_topBasis_of_span_of_strict | exact GlobalTheory.BSP.exists_topBasis_of_span_of_strict | (intros; apply GlobalTheory.BSP.exists_topBasis_of_span_of_strict <;> assumption)
