-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.LC.CoreD.psi_sum_left
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:06:00.454744+00:00
-- url     : https://prove2.me/submissions/829f6d75-99c2-4ed7-9ab1-00cc690a0f61

import Definitions.hex_61.hex_d4.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_SymKEqZeroOfOm
import Definitions.hex_0f.hex_99.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_SymbolFirstFamilyOfMem
import Mathlib.Tactic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LC
open PositivityTheory.Rg.Sw.LC.CoreD
variable {m n : ℕ} {ε : Fin m → Bool}

lemma pl (p q : Sym m n) (T : Finset ((Fin m × Fin n × Bool) ⊕ (Fin m × Fin n × Bool) →₀ ℕ)) (h : ∀ u, p.coeff u ≠ 0 → q.coeff u ≠ 0 → u ∈ T) :
    psi p q = ∑ u ∈ T, star (p.coeff u) * q.coeff u * ∏ k ∈ u.support, ((u k).factorial : ℂ) := by
  classical
  unfold psi
  have z : ∀ (A B : Finset ((Fin m × Fin n × Bool) ⊕ (Fin m × Fin n × Bool) →₀ ℕ)), (∀ u, p.coeff u ≠ 0 → q.coeff u ≠ 0 → u ∈ B) →
      ∑ u ∈ A, star (p.coeff u) * q.coeff u * ∏ k ∈ u.support, ((u k).factorial : ℂ) =
      ∑ u ∈ A ∩ B, star (p.coeff u) * q.coeff u * ∏ k ∈ u.support, ((u k).factorial : ℂ) := by
    intro A B hB
    refine (Finset.sum_subset Finset.inter_subset_left fun u hu hn => ?_).symm
    by_cases h1 : p.coeff u = 0
    · simp [h1]
    by_cases h2 : q.coeff u = 0
    · simp [h2]
    exact absurd (Finset.mem_inter.mpr ⟨hu, hB u h1 h2⟩) hn
  rw [z _ T h, z T (p.support ∪ q.support) (fun u h1 _ => Finset.mem_union_left _ (MvPolynomial.mem_support_iff.mpr h1)), Finset.inter_comm]

lemma psiSumL {ι : Type*} (p : Sym m n) (F : Finset ι) (f : ι → Sym m n) :
    psi (∑ x ∈ F, f x) p = ∑ x ∈ F, psi (f x) p := by
  have h : ∀ g : Sym m n, psi g p = ∑ u ∈ p.support, star (g.coeff u) * p.coeff u * ∏ k ∈ u.support, ((u k).factorial : ℂ) :=
    fun g => pl g p _ fun u _ h2 => MvPolynomial.mem_support_iff.mpr h2
  simp only [h]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => by rw [MvPolynomial.coeff_sum, star_sum, Finset.sum_mul, Finset.sum_mul]

lemma psiSumR {ι : Type*} (p : Sym m n) (F : Finset ι) (f : ι → Sym m n) :
    psi p (∑ x ∈ F, f x) = ∑ x ∈ F, psi p (f x) := by
  have h : ∀ g : Sym m n, psi p g = ∑ u ∈ p.support, star (p.coeff u) * g.coeff u * ∏ k ∈ u.support, ((u k).factorial : ℂ) :=
    fun g => pl p g _ fun u h1 _ => MvPolynomial.mem_support_iff.mpr h1
  simp only [h]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => by rw [MvPolynomial.coeff_sum, Finset.mul_sum, Finset.sum_mul]

theorem _root_.solution {ι : Type*} (p : Sym m n) (F : Finset ι) (f : ι → Sym m n) :
    psi (∑ x ∈ F, f x) p = ∑ x ∈ F, psi (f x) p  := by
  exact psiSumL p F f
