-- Prove2me | solution 1 for StochGameMemory.lemma_1_memory_tail_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:34:44.4285+00:00
-- url     : https://prove2.me/submissions/e976694f-c81e-460c-b180-ce4bd68364d2

import Mathlib
import Definitions.hex_a9.hex_8b.Def_StochGameMemory_SigmaEML
import Definitions.hex_cb.hex_6e.Def_StochGameMemory_GenUpdate
import Theorems.hex_4f.hex_c9.Thm_StochGameMemory_general_memory_bound
import Theorems.hex_4e.hex_de.Thm_StochGameMemory_discValue_spec

open MeasureTheory ProbabilityTheory Finset StochGameMemory

namespace StochGameMemory.GMPfL1

theorem sec4_eq {Z I J : Type*} [Fintype Z] [Fintype I] [Fintype J] (Γ : StochasticGame Z I J)
    (ε M : ℝ) (lamf : ℝ → ℝ) :
    Γ.sec4Update ε M lamf = Γ.encUpdate ε M lamf id (fun k _ => k) (fun z _ a b => Γ.r z a b) := by
  funext t z k a b z'
  simp only [StochasticGame.encUpdate, StochasticGame.sec4Update, levelLaw, id]
  exact (PMF.map_id _).symm

theorem sum_bound (M : ℝ) (hM : 2 ≤ M) (n : ℕ) (g : ℝ) (hg : 0 < g) :
    ∑ i ∈ Icc 1 n, (M + 2 * ((i : ℝ) - 1)) / g ≤ M * (n : ℝ) ^ 2 / g := by
  have hterm : ∀ i ∈ Icc 1 n, (M + 2 * ((i : ℝ) - 1)) / g ≤ (M + 2 * ((n : ℝ) - 1)) / g := by
    intro i hi
    have : (i : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.1 hi).2
    exact div_le_div_of_nonneg_right (by linarith) hg.le
  calc _ ≤ ∑ i ∈ Icc 1 n, (M + 2 * ((n : ℝ) - 1)) / g := Finset.sum_le_sum hterm
    _ = n * ((M + 2 * ((n : ℝ) - 1)) / g) := by simp
    _ ≤ M * (n : ℝ) ^ 2 / g := by
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hg]
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp
      · have hn : (1 : ℝ) ≤ n := by exact_mod_cast h
        have e : M * (n:ℝ) ^ 2 - n * (M + 2 * ((n : ℝ) - 1)) = n * (n - 1) * (M - 2) := by ring
        have h2 : 0 ≤ (n:ℝ) * (n - 1) * (M - 2) :=
          mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
        linarith

end StochGameMemory.GMPfL1

open StochGameMemory.GMPfL1 in
theorem solution
    {Z I J : Type*} [Fintype Z] [Fintype I] [Fintype J] [Nonempty Z] [Nonempty I] [Nonempty J]
    (Γ : StochasticGame Z I J) (hr : ∀ z a b, 0 ≤ Γ.r z a b ∧ Γ.r z a b ≤ 1)
    (ε M : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hM : 2 < M) (lamf : ℝ → ℝ) (hlam : ∀ s, 1 < s → 0 < lamf s ∧ lamf s < 1)
    (hlaw : Γ.Sec4LawIsProb ε M lamf)
    (act : StationaryMemStrategy Z I ℕ) (K : ℝ) (hK : 4 / Real.log (gammaEps ε) ≤ K)
    (τ : P2Strategy Z ℕ I J) (z₁ : Z) (n : ℕ) (hn : M ≤ n) :
    Γ.sec4Measure ε M lamf act τ z₁ {ω | K * Real.log n ≤ (maxMem ω n : ℝ)} ≤
      ENNReal.ofReal (1 / (n : ℝ) ^ 2) := by
  have hγ : 1 < gammaEps ε := by unfold gammaEps; linarith
  have hM0 : 0 < M := by linarith
  have hdrift : ∀ z (m : ℕ) a b z', Γ.r z a b - Γ.discValue (lamf (sOf ε M (id m))) z' + ε / 2 ≤ 2 := by
    intro z m a b z'
    have hs : 1 < sOf ε M m := by
      unfold sOf
      have : (1 : ℝ) ≤ gammaEps ε ^ m := one_le_pow₀ hγ.le
      nlinarith
    obtain ⟨h0, h1⟩ := hlam _ hs
    have hv := (discValue_spec Γ _ h0 h1.le).2.2.2.1 0 (fun z a b => (hr z a b).1) z'
    have := (hr z a b).2
    simp only [id] at hv ⊢
    linarith
  have hGM := general_memory_bound Γ ε M hε0 hM0 lamf id (fun k _ => k)
    (fun z _ a b => Γ.r z a b) (fun _ _ => rfl) hdrift 0 rfl act.toStrategy τ z₁
    (Γ.sec4Measure ε M lamf act τ z₁) (by
      unfold StochasticGame.sec4Measure; rw [sec4_eq])
  set P := Γ.sec4Measure ε M lamf act τ z₁
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hnpos : 0 < n := by exact_mod_cast (show (0:ℝ) < n by linarith)
  set k := ⌈K * Real.log n⌉₊ with hk
  have hsub : {ω : Play Z ℕ I J | K * Real.log n ≤ (maxMem ω n : ℝ)} ⊆
      ⋃ i ∈ Icc 1 n, {ω | k ≤ id (memAt ω i)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup (Icc 1 n)
      ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hnpos⟩⟩ (memAt ω)
    simp only [Set.mem_iUnion]
    refine ⟨i, hi, ?_⟩
    show k ≤ memAt ω i
    rw [← heq]
    exact Nat.ceil_le.2 hω
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hlogγ : 0 < Real.log (gammaEps ε) := Real.log_pos hγ
  have hpow : (n : ℝ) ^ 4 ≤ gammaEps ε ^ k := by
    have hkK : K * Real.log n ≤ k := Nat.le_ceil _
    have h4 : 4 * Real.log n ≤ k * Real.log (gammaEps ε) := by
      have : 4 / Real.log (gammaEps ε) * Real.log n ≤ K * Real.log n :=
        mul_le_mul_of_nonneg_right hK hlogn
      rw [div_mul_eq_mul_div, div_le_iff₀ hlogγ] at this
      nlinarith
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast; linarith
  have hg : 0 < gammaEps ε ^ k * M := by positivity
  calc P {ω | K * Real.log n ≤ (maxMem ω n : ℝ)}
      ≤ P (⋃ i ∈ Icc 1 n, {ω | k ≤ id (memAt ω i)}) := measure_mono hsub
    _ ≤ ∑ i ∈ Icc 1 n, P {ω | k ≤ id (memAt ω i)} := measure_biUnion_finset_le _ _
    _ ≤ ∑ i ∈ Icc 1 n, ENNReal.ofReal ((M + 2 * ((i : ℝ) - 1)) / (gammaEps ε ^ k * M)) :=
        Finset.sum_le_sum fun i hi => hGM.2 i k (Finset.mem_Icc.1 hi).1
    _ = ENNReal.ofReal (∑ i ∈ Icc 1 n, (M + 2 * ((i : ℝ) - 1)) / (gammaEps ε ^ k * M)) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        intro i hi
        have : (1 : ℝ) ≤ i := by exact_mod_cast (Finset.mem_Icc.1 hi).1
        apply div_nonneg _ hg.le; linarith
    _ ≤ ENNReal.ofReal (1 / (n : ℝ) ^ 2) := by
        apply ENNReal.ofReal_le_ofReal
        refine (sum_bound M hM.le n _ hg).trans ?_
        rw [div_le_div_iff₀ hg (by positivity)]
        have : M * (n : ℝ) ^ 2 * (n : ℝ) ^ 2 ≤ 1 * (gammaEps ε ^ k * M) := by
          have : (n:ℝ) ^ 2 * (n:ℝ) ^ 2 = (n : ℝ) ^ 4 := by ring
          nlinarith
        linarith
