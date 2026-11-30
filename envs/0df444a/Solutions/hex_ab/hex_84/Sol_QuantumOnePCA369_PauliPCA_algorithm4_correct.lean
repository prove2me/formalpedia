-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.algorithm4_correct
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:17:51.600415+00:00
-- url     : https://prove2.me/submissions/54aaa358-ab9f-48c3-a6a4-57947e301d18
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic
import Definitions.hex_f2.hex_a7.Def_QuantumOnePCA369_PauliPCA_Protocol
import Definitions.hex_9f.hex_73.Def_QuantumOnePCA369_PauliPCA_SubspacePruning
import Theorems.hex_21.hex_a1.Thm_QuantumOnePCA369_PauliPCA_algorithm4_output_unit
import Theorems.hex_b3.hex_6d.Thm_QuantumOnePCA369_PauliPCA_algorithm4_copies
import Theorems.hex_52.hex_e0.Thm_QuantumOnePCA369_PauliPCA_algorithm4_success
open Matrix
open scoped ComplexOrder InnerProductSpace
namespace QuantumOnePCA369.PauliPCA.A43Aux
open QuantumOnePCA369.PauliPCA
variable {ι : Type} [Fintype ι] [DecidableEq ι]
lemma braket_eq_inner (a b : ι → ℂ) :
    braket a b = ⟪(WithLp.toLp 2 a : EuclideanSpace ℂ ι), WithLp.toLp 2 b⟫_ℂ := by
  rw [braket, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]
lemma braket_sum (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (u v : ι → ℂ) :
    braket u v = ∑ i, star (braket (⇑(b i)) u) * braket (⇑(b i)) v := by
  rw [braket_eq_inner, ← b.sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [braket_eq_inner, braket_eq_inner]
  congr 1
  rw [← inner_conj_symm]
  rfl
lemma braket_mulVec_herm (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (u v : ι → ℂ) :
    braket u (A.mulVec v) = braket (A.mulVec u) v := by
  simp only [braket]
  change star u ⬝ᵥ (A *ᵥ v) = star (A *ᵥ u) ⬝ᵥ v
  rw [Matrix.star_mulVec, hA.eq, Matrix.dotProduct_mulVec]
lemma braket_self_re (u : ι → ℂ) : (braket u u).re = normSq2 u := by
  simp [braket, normSq2, Complex.re_sum, Complex.normSq_apply, mul_comm]
lemma braket_smul_right (u v : ι → ℂ) (c : ℂ) : braket u (c • v) = c * braket u v := by
  simp [braket, Finset.mul_sum, mul_left_comm]
lemma braket_smul_left (u v : ι → ℂ) (c : ℂ) : braket (c • u) v = star c * braket u v := by
  simp [braket, Finset.mul_sum, mul_assoc]
lemma braket_rsmul_left (u v : ι → ℂ) (r : ℝ) : braket (r • u) v = (r : ℂ) * braket u v := by
  simp [braket, Finset.mul_sum, mul_assoc, Complex.real_smul]
lemma eig_le_one {n : ℕ} (ρ : Matrix (Bits n) (Bits n) ℂ) (hρ : IsDensity ρ) (ψ : Bits n → ℂ)
    (hψ : normSq2 ψ = 1) (lam : ℝ) (heig : ρ.mulVec ψ = (lam : ℂ) • ψ) : lam ≤ 1 := by
  have hH : ρ.IsHermitian := hρ.1.isHermitian
  set b := hH.eigenvectorBasis
  have hnn : ∀ j, 0 ≤ hH.eigenvalues j := fun j => hρ.1.eigenvalues_nonneg j
  have htr : ∑ j, hH.eigenvalues j = 1 := by
    have h := hH.trace_eq_sum_eigenvalues
    rw [hρ.2] at h
    have := congrArg Complex.re h
    simpa [Complex.re_sum] using this.symm
  have hle1 : ∀ j, hH.eigenvalues j ≤ 1 := fun j => by
    rw [← htr]; exact Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ _)
  set c : (Bits n → ℂ) → Bits n → ℂ := fun u i => braket (⇑(b i)) u
  have hc_mul : ∀ u i, c (ρ.mulVec u) i = (hH.eigenvalues i : ℂ) * c u i := by
    intro u i
    simp only [c]
    rw [braket_mulVec_herm ρ hH, hH.mulVec_eigenvectorBasis, braket_rsmul_left]
  have hq : braket ψ (ρ.mulVec ψ) = ∑ i, (hH.eigenvalues i : ℂ) * (Complex.normSq (c ψ i) : ℂ) := by
    rw [braket_sum b]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hc_mul ψ i
    simp only [c] at this ⊢
    rw [this, Complex.normSq_eq_conj_mul_self]
    simp [mul_comm, mul_left_comm]
  have hn : normSq2 ψ = ∑ i, Complex.normSq (c ψ i) := by
    rw [← braket_self_re, braket_sum b, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := Complex.normSq_eq_conj_mul_self (z := c ψ i)
    simp only [c] at this ⊢
    rw [show star (braket (⇑(b i)) ψ) = (starRingEnd ℂ) (braket (⇑(b i)) ψ) from rfl, ← this,
      Complex.ofReal_re]
  have hlam : (braket ψ (ρ.mulVec ψ)).re = lam := by
    rw [heig, braket_smul_right, Complex.mul_re, braket_self_re, hψ]
    have : (braket ψ ψ).im = 0 := by
      simp [braket, Complex.im_sum, Complex.mul_im, mul_comm]
    rw [this]; simp
  rw [← hlam, hq, Complex.re_sum, ← hψ, hn]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_le_of_le_one_left (Complex.normSq_nonneg _) (hle1 i)
lemma exists_orth {n : ℕ} (hn : 1 ≤ n) (ψ : Bits n → ℂ) :
    ∃ w : Bits n → ℂ, braket ψ w = 0 ∧ normSq2 w ≠ 0 := by
  set a : Bits n := fun _ => 0
  set a' : Bits n := fun i => if i.val = 0 then 1 else 0
  have haa : a ≠ a' := by
    intro h
    have := congrFun h ⟨0, by omega⟩
    simp [a, a'] at this
  by_cases h0 : ψ a = 0 ∧ ψ a' = 0
  · refine ⟨Pi.single a 1, ?_, ?_⟩
    · simp [braket, Pi.single_apply, h0.1]
    · simp [normSq2, Pi.single_apply]
  · refine ⟨fun x => if x = a then star (ψ a') else if x = a' then -star (ψ a) else 0, ?_, ?_⟩
    · unfold braket
      rw [Fintype.sum_eq_add a a' haa]
      · simp [haa.symm, mul_comm]
      · intro x hx
        simp [hx.1, hx.2]
    · intro hz
      apply h0
      have hnn : ∀ k ∈ Finset.univ, 0 ≤ Complex.normSq
          ((fun x => if x = a then star (ψ a') else if x = a' then -star (ψ a) else 0) k) :=
        fun k _ => Complex.normSq_nonneg _
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hz a (Finset.mem_univ _)
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hz a' (Finset.mem_univ _)
      simp [haa.symm] at h1 h2
      exact ⟨h2, h1⟩
lemma gap_le_one {n : ℕ} (hn : 1 ≤ n) (ρ : Matrix (Bits n) (Bits n) ℂ) (hρ : IsDensity ρ)
    (ψ : Bits n → ℂ) (hψ : normSq2 ψ = 1) (lam Δ : ℝ) (heig : ρ.mulVec ψ = (lam : ℂ) • ψ)
    (hgap : ∀ w : Bits n → ℂ, braket ψ w = 0 →
        (braket w (ρ.mulVec w)).re ≤ (lam - Δ) * normSq2 w) : Δ ≤ 1 := by
  obtain ⟨w, hw, hw0⟩ := exists_orth hn ψ
  have hpos : 0 < normSq2 w := lt_of_le_of_ne
    (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _) (Ne.symm hw0)
  have h1 := hgap w hw
  have h2 : 0 ≤ (braket w (ρ.mulVec w)).re := by
    have := hρ.1.re_dotProduct_nonneg w
    simpa [braket, dotProduct, mul_comm] using this
  have h3 := eig_le_one ρ hρ ψ hψ lam heig
  nlinarith
end QuantumOnePCA369.PauliPCA.A43Aux
open QuantumOnePCA369.PauliPCA QuantumOnePCA369.PauliPCA.A43Aux in
theorem solution :
    ∃ CM C a : ℝ, ∀ (ch : SpectralChooser) (n : ℕ) (ρ : Matrix (Bits n) (Bits n) ℂ)
      (ψ : Bits n → ℂ) (lam Δ η ε δ : ℝ),
      1 ≤ n → IsDensity ρ → normSq2 ψ = 1 → ρ.mulVec ψ = (lam : ℂ) • ψ → 1 - η ≤ lam →
      (∀ w : Bits n → ℂ, braket ψ w = 0 →
        (braket w (ρ.mulVec w)).re ≤ (lam - Δ) * normSq2 w) →
      0 < Δ → 0 < η → 0 < ε → ε ≤ η → 0 < δ →
      (alg4 ch CM n Δ η ε δ).copies ≤
          ⌈C * 2 ^ n * η ^ 2 / (Δ ^ 3 * ε ^ 3) * polylogL n Δ η ε ^ a * confD δ⌉₊ ∧
        (∀ (r : (alg4 ch CM n Δ η ε δ).Rand) (y : (alg4 ch CM n Δ η ε δ).Copy → Bits n),
          normSq2 ((alg4 ch CM n Δ η ε δ).output r y).toVec = 1) ∧
        1 - δ ≤ (alg4 ch CM n Δ η ε δ).prob ρ
          (fun r y => 1 - ε ≤ Complex.normSq (braket ((alg4 ch CM n Δ η ε δ).output r y).toVec ψ)) := by
  obtain ⟨CM, hS⟩ := algorithm4_success
  obtain ⟨C, a, hC⟩ := algorithm4_copies CM
  refine ⟨CM, C, a, ?_⟩
  intro ch n ρ ψ lam Δ η ε δ hn hρ hψ heig hη hgap hΔ hη0 hε hεη hδ
  have hΔ1 : Δ ≤ 1 := gap_le_one hn ρ hρ ψ hψ lam Δ heig hgap
  exact ⟨hC ch n Δ η ε δ hn hΔ hΔ1 hη0 hε hεη hδ,
    algorithm4_output_unit ch CM n Δ η ε δ hn hΔ hη0 hε,
    hS ch n ρ ψ lam Δ η ε δ hn hρ hψ heig hη hgap hΔ hη0 hε hεη hδ⟩
