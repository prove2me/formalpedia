-- Prove2me | solution 1 for PrettyGoodCriterion.corollary_18
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:41:34.643772+00:00
-- url     : https://prove2.me/submissions/1c3e1262-dd40-45c9-8ba6-52775421fe40

import Mathlib
import Definitions.hex_9d.hex_de.Def_PrettyGoodCriterion_rateFunction
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_77.hex_eb.Def_PrettyGoodCriterion_pgmError
import Definitions.hex_79.hex_57.Def_PrettyGoodCriterion_OutputSymmetric
import Definitions.hex_9d.hex_06.Def_PrettyGoodCriterion_codePGM
import Theorems.hex_4e.hex_dd.Thm_PrettyGoodCriterion_theorem_17

open scoped ComplexOrder

open PrettyGoodCriterion

namespace C18

open Matrix

lemma wordState_psd {A D : Type} [Fintype D] [DecidableEq D] (S : A → Matrix D D ℂ)
    (hS : ∀ a, (S a).PosSemidef) : ∀ (n : ℕ) (u : Fin n → A), (HolevoCQ.wordState S n u).PosSemidef := by
  intro n
  induction n with
  | zero =>
    intro u
    have h : HolevoCQ.wordState S 0 u = 1 := by
      ext i j
      have : i = j := Subsingleton.elim _ _
      subst this
      simp [HolevoCQ.wordState]
    rw [h]; exact PosSemidef.one
  | succ n ih =>
    intro u
    have h : HolevoCQ.wordState S (n + 1) u =
        (Matrix.kroneckerMap (· * ·) (HolevoCQ.wordState S n (fun l => u (Fin.castSucc l)))
          (S (u (Fin.last n)))).submatrix
          (fun a : Fin (n + 1) → D => ((fun l => a (Fin.castSucc l)), a (Fin.last n)))
          (fun a : Fin (n + 1) → D => ((fun l => a (Fin.castSucc l)), a (Fin.last n))) := by
      ext a b
      simp [HolevoCQ.wordState, Matrix.kroneckerMap_apply, Fin.prod_univ_castSucc]
    rw [h]
    exact ((ih _).kronecker (hS _)).submatrix _

lemma wordState_trace {A D : Type} [Fintype D] (S : A → Matrix D D ℂ)
    (hS : ∀ a, (S a).trace = 1) (n : ℕ) (u : Fin n → A) : (HolevoCQ.wordState S n u).trace = 1 := by
  unfold Matrix.trace
  simp only [Matrix.diag, HolevoCQ.wordState, Matrix.of_apply]
  rw [← Fintype.prod_sum (fun l d => S (u l) d d)]
  apply Finset.prod_eq_one
  intro l _
  exact hS (u l)

lemma trace_mul_psd_nonneg {ι : Type} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace.re := by
  have hspec := hB.1.spectral_theorem
  set U := hB.1.eigenvectorUnitary with hU
  set lam := hB.1.eigenvalues with hlam
  have e0 : (A * B).trace = (star (U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ) *
      diagonal (RCLike.ofReal ∘ lam)).trace := by
    conv_lhs => rw [hspec]
    rw [Unitary.conjStarAlgAut_apply]
    rw [show A * ((U : Matrix ι ι ℂ) * diagonal (RCLike.ofReal ∘ lam) * star (U : Matrix ι ι ℂ)) =
      (A * ((U : Matrix ι ι ℂ) * diagonal (RCLike.ofReal ∘ lam))) * star (U : Matrix ι ι ℂ) by
        simp only [Matrix.mul_assoc]]
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have e1 : (A * B).trace = ∑ k, ((lam k : ℝ) : ℂ) *
      (star (fun i => (U : Matrix ι ι ℂ) i k) ⬝ᵥ (A *ᵥ (fun i => (U : Matrix ι ι ℂ) i k))) := by
    rw [e0]
    unfold Matrix.trace
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.diag, Matrix.mul_diagonal, Function.comp_apply]
    simp only [dotProduct, mulVec, Matrix.mul_apply, Matrix.star_apply, Pi.star_apply,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hc : (RCLike.ofReal (lam k) : ℂ) = ((lam k : ℝ) : ℂ) := rfl
    rw [hc]
    simp only [RCLike.star_def]
    ring
  rw [e1, Complex.re_sum]
  apply Finset.sum_nonneg
  intro k _
  rw [Complex.re_ofReal_mul]
  exact mul_nonneg (hB.eigenvalues_nonneg k) (hA.re_dotProduct_nonneg _)

lemma invSqrt_herm {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    (invSqrt A).IsHermitian := by
  unfold invSqrt
  exact (cfc_predicate (fun t : ℝ => (Real.sqrt t)⁻¹) A : IsSelfAdjoint _)

lemma trace_sandwich {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (hA : A.PosSemidef) :
    (A * (invSqrt A * A * invSqrt A)).trace = A.trace := by
  have hH := hA.1
  have hS : invSqrt A = hH.cfc (fun t : ℝ => (Real.sqrt t)⁻¹) := by
    unfold invSqrt; exact hH.cfc_eq _
  set U := hH.eigenvectorUnitary with hU
  set lam := hH.eigenvalues with hlam
  have hspec : A = (U : Matrix ι ι ℂ) * diagonal (fun i => ((lam i : ℝ) : ℂ)) * star (U : Matrix ι ι ℂ) := by
    conv_lhs => rw [hH.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply]; rfl
  have hS' : invSqrt A = (U : Matrix ι ι ℂ) *
      diagonal (fun i => (((Real.sqrt (lam i))⁻¹ : ℝ) : ℂ)) * star (U : Matrix ι ι ℂ) := by
    rw [hS]; unfold Matrix.IsHermitian.cfc; rw [Unitary.conjStarAlgAut_apply]; rfl
  have hUU : star (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ) = 1 := Unitary.coe_star_mul_self U
  set D1 := diagonal (fun i => ((lam i : ℝ) : ℂ)) with hD1
  set D2 := diagonal (fun i => (((Real.sqrt (lam i))⁻¹ : ℝ) : ℂ)) with hD2
  have hprod : A * (invSqrt A * A * invSqrt A) =
      (U : Matrix ι ι ℂ) * (D1 * D2 * D1 * D2) * star (U : Matrix ι ι ℂ) := by
    rw [hS']
    conv_lhs => rw [hspec]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star (U : Matrix ι ι ℂ)) (U : Matrix ι ι ℂ), hUU, Matrix.one_mul,
      ← Matrix.mul_assoc (star (U : Matrix ι ι ℂ)) (U : Matrix ι ι ℂ), hUU, Matrix.one_mul,
      ← Matrix.mul_assoc (star (U : Matrix ι ι ℂ)) (U : Matrix ι ι ℂ), hUU, Matrix.one_mul]
  rw [hprod, Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
  conv_rhs => rw [hspec, Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
  rw [hD1, hD2]
  simp only [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h0 : 0 ≤ lam i := hA.eigenvalues_nonneg i
  rcases eq_or_lt_of_le h0 with h | h
  · rw [← h]; simp
  · have hs : Real.sqrt (lam i) * Real.sqrt (lam i) = lam i := Real.mul_self_sqrt h0
    have hne : Real.sqrt (lam i) ≠ 0 := (Real.sqrt_pos.mpr h).ne'
    rw [show ((lam i : ℝ) : ℂ) * (((Real.sqrt (lam i))⁻¹ : ℝ) : ℂ) * ((lam i : ℝ) : ℂ) *
        (((Real.sqrt (lam i))⁻¹ : ℝ) : ℂ) =
        (((lam i * (Real.sqrt (lam i))⁻¹ * lam i * (Real.sqrt (lam i))⁻¹) : ℝ) : ℂ) by push_cast; ring]
    congr 1
    have e : lam i * (Real.sqrt (lam i))⁻¹ * lam i * (Real.sqrt (lam i))⁻¹ =
        lam i * lam i / (Real.sqrt (lam i) * Real.sqrt (lam i)) := by
      field_simp
    rw [e, hs, mul_div_assoc, div_self (ne_of_gt h), mul_one]

end C18

/-- **Corollary 18 (Constant successful block decoding)**, Alrabiah–Guruswami,
arXiv:2608.09347 (held version), p.22 (PDF 24).

Under the hypotheses of Theorem 17, if moreover `d_min(𝒞) ⩾ δn` for some `δ > 0`, then
`Pr[ĉ = c] ⩾ 1 − p_e(σ₀, σ₁)/δ`. In particular, if `p_e(σ₀, σ₁) < δ` then `Pr[ĉ = c] ⩾ Ω(1)`.

**Formalization Note.** `Ω(1)` is read as a positive constant `κ`, chosen after `σ` and `δ` and
before `n` and `𝒞`, that lower-bounds `Pr[ĉ = c]` for every `n` and every code `𝒞` with
`|𝒞| ⩾ 2` and `d_min(𝒞) ⩾ δn`. -/
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (σ : Fin 2 → Matrix ι ι ℂ)
    (hσ : ∀ b, QAlgorithms.IsDensityMatrix (σ b)) (hsym : OutputSymmetric σ) (δ : ℝ) (hδ : 0 < δ) :
    (∀ (n : ℕ) (C : Finset (Fin n → Fin 2)), 2 ≤ C.card → BeatingGV42.MinDistAtLeast C (δ * n) →
        1 - pgmBitErrorUniform σ / δ ≤ pgmBlockSuccess σ C) ∧
      (pgmBitErrorUniform σ < δ → ∃ κ : ℝ, 0 < κ ∧
        ∀ (n : ℕ) (C : Finset (Fin n → Fin 2)), 2 ≤ C.card → BeatingGV42.MinDistAtLeast C (δ * n) →
          κ ≤ pgmBlockSuccess σ C) := by
  have hmain : ∀ (n : ℕ) (C : Finset (Fin n → Fin 2)), 2 ≤ C.card →
      BeatingGV42.MinDistAtLeast C (δ * n) → 1 - pgmBitErrorUniform σ / δ ≤ pgmBlockSuccess σ C := by
    intro n C hC hmd
    have h17 := theorem_17 σ hσ hsym C hC
    have hn : 1 ≤ n := by
      by_contra h
      push Not at h
      have h0 : n = 0 := by omega
      subst h0
      have : C.card ≤ 1 := by
        calc C.card ≤ Fintype.card (Fin 0 → Fin 2) := Finset.card_le_univ C
          _ = 1 := by simp
      omega
    have hCpos : (0 : ℝ) < C.card := by exact_mod_cast (show 0 < C.card by omega)
    set q : ℝ := ((C.card : ℝ))⁻¹ with hq
    have hq0 : 0 ≤ q := by rw [hq]; positivity
    set Sb := HolevoCQ.avgState (codeStates σ C) (codePrior C) with hSb
    set S := invSqrt Sb with hSdef
    set P : C → C → ℝ := fun c ch => (HolevoCQ.wordState σ n c.1 * codePGM σ C ch).trace.re with hP
    have hpsd : ∀ c : C, (HolevoCQ.wordState σ n c.1).PosSemidef :=
      fun c => C18.wordState_psd σ (fun b => (hσ b).1) n c.1
    have htr : ∀ c : C, (HolevoCQ.wordState σ n c.1).trace = 1 :=
      fun c => C18.wordState_trace σ (fun b => (hσ b).2) n c.1
    have hSH : S.IsHermitian := C18.invSqrt_herm Sb
    have hMpsd : ∀ ch : C, (codePGM σ C ch).PosSemidef := by
      intro ch
      unfold codePGM pgm
      apply Matrix.PosSemidef.smul _ (by
        show (0 : ℂ) ≤ ((codePrior C ch : ℝ) : ℂ)
        exact Complex.zero_le_real.mpr (by unfold codePrior; positivity))
      have := (hpsd ch).mul_mul_conjTranspose_same S
      rw [hSH.eq] at this
      exact this
    have hP0 : ∀ c ch, 0 ≤ P c ch := fun c ch => C18.trace_mul_psd_nonneg (hpsd c) (hMpsd ch)
    -- the average state
    have hSbpsd : Sb.PosSemidef := by
      rw [hSb]; unfold HolevoCQ.avgState
      exact Matrix.posSemidef_sum _ (fun c _ => (hpsd c).smul
        (Complex.zero_le_real.mpr (by unfold codePrior; positivity)))
    have hSbtr : Sb.trace = 1 := by
      rw [hSb]; unfold HolevoCQ.avgState
      rw [Matrix.trace_sum]
      simp only [Matrix.trace_smul, codeStates, htr, smul_eq_mul, mul_one, codePrior]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      push_cast
      field_simp
    have hsumM : ∑ ch : C, codePGM σ C ch = S * Sb * S := by
      unfold codePGM pgm
      rw [hSb]
      unfold HolevoCQ.avgState
      rw [Matrix.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ch _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul]
      rfl
    have htot : ∑ c : C, ∑ ch : C, q * P c ch = 1 := by
      have e : ∑ c : C, ∑ ch : C, q * P c ch = (Sb * (S * Sb * S)).trace.re := by
        rw [← hsumM, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ch _ => ?_
        rw [hSb]; unfold HolevoCQ.avgState
        rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
        rfl
      rw [e, hSdef, C18.trace_sandwich Sb hSbpsd, hSbtr, Complex.one_re]
    have hsucc : pgmBlockSuccess σ C = ∑ c : C, q * P c c := rfl
    have hdist : pgmExpectedDistance σ C = ∑ c : C, ∑ ch : C, q * P c ch * (hammingDist ch.1 c.1 : ℝ) := rfl
    have hkey : δ * n * (1 - pgmBlockSuccess σ C) ≤ pgmExpectedDistance σ C := by
      rw [hsucc, hdist, ← htot, ← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro c _
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ c), add_sub_cancel_right, Finset.mul_sum]
      calc ∑ ch ∈ Finset.univ.erase c, δ * n * (q * P c ch)
          ≤ ∑ ch ∈ Finset.univ.erase c, q * P c ch * (hammingDist ch.1 c.1 : ℝ) := by
            apply Finset.sum_le_sum
            intro ch hch
            have hne : ch ≠ c := Finset.ne_of_mem_erase hch
            have hd : δ * n ≤ (hammingDist ch.1 c.1 : ℝ) :=
              hmd ch.1 ch.2 c.1 c.2 (fun h => hne (Subtype.ext h))
            have := mul_nonneg hq0 (hP0 c ch)
            nlinarith
        _ ≤ ∑ ch : C, q * P c ch * (hammingDist ch.1 c.1 : ℝ) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            intro ch _ _
            exact mul_nonneg (mul_nonneg hq0 (hP0 c ch)) (Nat.cast_nonneg _)
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : δ * n * (1 - pgmBlockSuccess σ C) ≤ n * pgmBitErrorUniform σ := le_trans hkey h17
    have h2 : δ * (1 - pgmBlockSuccess σ C) ≤ pgmBitErrorUniform σ := by
      have := h1
      nlinarith
    have h3 : 1 - pgmBlockSuccess σ C ≤ pgmBitErrorUniform σ / δ := by
      rw [le_div_iff₀ hδ]; linarith
    linarith
  refine ⟨hmain, fun hlt => ⟨1 - pgmBitErrorUniform σ / δ, ?_, fun n C hC hmd => hmain n C hC hmd⟩⟩
  rw [sub_pos, div_lt_one hδ]
  exact hlt
