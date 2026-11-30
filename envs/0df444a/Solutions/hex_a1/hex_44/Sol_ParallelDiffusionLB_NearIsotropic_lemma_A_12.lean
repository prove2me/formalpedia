-- Prove2me | solution 1 for ParallelDiffusionLB.NearIsotropic.lemma_A_12
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T22:34:21.09197+00:00
-- url     : https://prove2.me/submissions/39adb9ea-bb28-4cca-bdc4-a9dd93151096

import Theorems.hex_ea.hex_f9.Thm_ParallelDiffusionLB_NearIsotropic_lemma_A_10
import Theorems.hex_9c.hex_52.Thm_ParallelDiffusionLB_NearIsotropic_lemma_A_11
import Definitions.hex_a5.hex_1b.Def_ParallelDiffusionLB_NearIsotropic_Simulation

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
open ParallelDiffusionLB.NearIsotropic

noncomputable section

lemma F13_uniformFinset_isProb {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (T : Finset α) (hT : T.Nonempty) : IsProbabilityMeasure (uniformFinset T) := by
  constructor
  have hc : (T.card : ℝ≥0∞) ≠ 0 := by simpa using hT.card_pos.ne'
  simp only [uniformFinset, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
    measure_univ, Finset.sum_const, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hc (by simp)

lemma F13_codebookLaw_isProb (m n : ℕ) (hn : n ≤ 2 ^ m) : IsProbabilityMeasure (codebookLaw m n) := by
  apply F13_uniformFinset_isProb
  rw [Finset.powersetCard_nonempty]
  simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hn

lemma F13_suffix_marginal {B m : ℕ} (μ : Fin B → Measure (Finset (Cube m)))
    [∀ j, IsProbabilityMeasure (μ j)] (θ : Fin B → Finset (Cube m)) (k : ℕ) (j : Fin B)
    (hj : ¬ j.val < k) (A : Set (Finset (Cube m))) :
    (suffixLaw μ θ k).real {S' | S' j ∈ A} = (μ j).real A := by
  haveI : ∀ i : Fin B, IsProbabilityMeasure (if i.val < k then Measure.dirac (θ i) else μ i) := by
    intro i; split_ifs <;> infer_instance
  have h := (measurePreserving_eval (α := fun _ : Fin B => Finset (Cube m)) (fun i : Fin B => if i.val < k then Measure.dirac (θ i) else μ i) j).measure_preimage
    (s := A) (MeasurableSet.of_discrete).nullMeasurableSet
  unfold suffixLaw
  simp only [Measure.real]
  exact congrArg ENNReal.toReal (h.trans (by rw [if_neg hj]))

lemma F13_gate_nonneg {m : ℕ} (B : ℕ) (ε ρ : ℝ) (S : Finset (Cube m)) (τ : ℝ) (x : E m) :
    0 ≤ gate B ε ρ S τ x :=
  le_min zero_le_one (le_max_left _ _)

/-- Deterministic: a difference between the full and (r+1)-truncated answers forces a later block
with all earlier gates nonzero and a non-null local answer. -/
lemma F13_diff (L : Layout) (γ ε ρ : ℝ) (S : L.Books) (r : Fin L.B) (q : Query L.d)
    (h : L.oracle γ ε ρ S q ≠ L.truncated γ ε ρ S (r.val + 1) q) :
    ∃ j : Fin L.B, r < j ∧
      (∏ i ∈ Finset.univ.filter (fun i : Fin L.B => i < j),
        gate L.B ε ρ (S i) (Real.sqrt (γ ^ 2 + q.2.val ^ 2)) (L.block q.1 i)) ≠ 0 ∧
      localAnswer L.B ε (S j) (Real.sqrt (γ ^ 2 + q.2.val ^ 2)) ≠
        nullScore L.m (Real.sqrt (γ ^ 2 + q.2.val ^ 2)) := by
  by_contra hc
  apply h
  simp only [not_exists, not_and, not_not] at hc
  unfold Layout.oracle Layout.truncated Layout.totalOracle Layout.truncatedTotal
  congr 1
  funext j
  split_ifs with hj
  · rfl
  · have hrj : r < j := by
      rw [Fin.lt_def]; omega
    unfold Layout.oracleBlock
    by_cases hp : (∏ i ∈ Finset.univ.filter (fun i : Fin L.B => i < j),
        gate L.B ε ρ (S i) (Real.sqrt (γ ^ 2 + q.2.val ^ 2)) (L.block q.1 i)) = 0
    · rw [hp, zero_smul, add_zero]
    · rw [hc j hrj hp, sub_self, smul_zero, add_zero]

theorem solution (γ : ℝ) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : Layout) (n : Fin L.B → ℕ) (P : ℕ)
      (ε ρ H : ℝ), L.m = L.d / L.B → 2 ≤ L.m → Real.sqrt 2 * γ ≤ L.m →
      L.sizesValid n → 1 ≤ P → 0 < ε → ε ≤ 1 → 0 < ρ → ρ ≤ 1/10 →
      LargeH L.d L.m L.B P γ ε ρ H → L.separated n H C →
      ∀ r : Fin L.B, ∀ S : L.Books,
        PrefixInSupport (fun j => codebookLaw L.m (n j)) S r.val →
        ∀ batch : Fin P → Query L.d,
          (suffixLaw (fun j => codebookLaw L.m (n j)) S r.val).real
            {S' | ∃ p, L.oracle γ ε ρ S' (batch p) ≠
              L.truncated γ ε ρ S' (r.val+1) (batch p)} ≤
            P * L.B * hidingBudget L.d P ρ := by
  obtain ⟨C, hC, hA11⟩ := lemma_A_11 γ hγ
  refine ⟨C, hC, ?_⟩
  intro L n P ε ρ H _hmfl hm2 hmg hval hP hε hε1 hρ hρ1 hH hsep r S _hsupp batch
  have hB1 : 1 ≤ L.B := L.B_pos
  have hm1 : 1 ≤ L.m := L.m_pos
  have hmd : L.m ≤ L.d := by
    unfold Layout.d; nlinarith
  have hBd : L.B ≤ L.d := by
    unfold Layout.d; nlinarith
  haveI hprob : ∀ j, IsProbabilityMeasure (codebookLaw L.m (n j)) :=
    fun j => F13_codebookLaw_isProb _ _ (hval j).2
  set δ := hidingBudget L.d P ρ with hδdef
  set μs := suffixLaw (fun j => codebookLaw L.m (n j)) S r.val with hμs
  haveI : IsFiniteMeasure μs := by
    rw [hμs]; unfold suffixLaw
    haveI : ∀ i : Fin L.B, IsProbabilityMeasure (if i.val < r.val then Measure.dirac (S i)
      else codebookLaw L.m (n i)) := by intro i; split_ifs <;> infer_instance
    infer_instance
  have hδnn : 0 ≤ δ := by
    rw [hδdef]; unfold hidingBudget; positivity
  have hTS : 0 ≤ transitionScale L.m H := by
    unfold transitionScale
    have : 0 ≤ H := le_trans zero_le_one hH.1
    positivity
  -- per-query bound
  have hq : ∀ p, μs.real {S' | L.oracle γ ε ρ S' (batch p) ≠
      L.truncated γ ε ρ S' (r.val+1) (batch p)} ≤ L.B * δ := by
    intro p
    set x := (batch p).1
    set τ := Real.sqrt (γ ^ 2 + (batch p).2.val ^ 2) with hτdef
    have hτ : γ ≤ τ := by
      rw [hτdef]; apply Real.le_sqrt_of_sq_le; nlinarith [sq_nonneg (batch p).2.val]
    have hA10 := fun j : Fin L.B => lemma_A_10 L.d L.m L.B P (n j) hm2 hB1 hP (hval j).1 (hval j).2
      γ ε ρ H τ hγ hmg hε hε1 hρ hρ1 hmd hBd hH hτ
    obtain ⟨_hlo, _hup, hwidth⟩ := hA11 L.d L.m L.B P hm2 hB1 hP hmg hmd hBd ε ρ H hε hε1 hρ hρ1 hH τ hτ
    by_cases hsp : rate L.m (n r) ≤ lowerRate L.d L.m L.B P ε ρ τ
    · -- sparse: the gate of block r is closed w.h.p.
      have hsub : {S' : L.Books | L.oracle γ ε ρ S' (batch p) ≠
          L.truncated γ ε ρ S' (r.val+1) (batch p)} ⊆
          {S' | S' r ∈ {T | 0 < gate L.B ε ρ T τ (L.block x r)}} := by
        intro S' hS'
        obtain ⟨j, hrj, hprod, _⟩ := F13_diff L γ ε ρ S' r (batch p) hS'
        simp only [Set.mem_setOf_eq]
        by_contra h0
        apply hprod
        apply Finset.prod_eq_zero (i := r) (by simp [hrj])
        exact le_antisymm (not_lt.mp h0) (F13_gate_nonneg _ _ _ _ _ _)
      calc μs.real _ ≤ μs.real {S' | S' r ∈ {T | 0 < gate L.B ε ρ T τ (L.block x r)}} :=
            measureReal_mono hsub (measure_ne_top _ _)
        _ = (codebookLaw L.m (n r)).real {T | 0 < gate L.B ε ρ T τ (L.block x r)} := by
            rw [hμs]; exact F13_suffix_marginal _ S r.val r (lt_irrefl _) _
        _ ≤ δ := (hA10 r).1 hsp (L.block x r)
        _ ≤ L.B * δ := by
            have : (1:ℝ) ≤ L.B := by exact_mod_cast hB1
            nlinarith
    · -- dense: every later block uses the null score w.h.p.
      push Not at hsp
      have hlater : ∀ i (hi : i < L.B), r.val < i →
          upperRate L.m γ H τ < rate L.m (n ⟨i, hi⟩) := by
        intro i hi hri
        induction i, (show r.val + 1 ≤ i by omega) using Nat.le_induction with
        | base =>
          have := hsep r ⟨r.val + 1, hi⟩ rfl
          linarith
        | succ k hk ih =>
          have := hsep ⟨k, by omega⟩ ⟨k + 1, hi⟩ rfl
          have := ih (by omega) (by omega)
          nlinarith
      have hsub : {S' : L.Books | L.oracle γ ε ρ S' (batch p) ≠
          L.truncated γ ε ρ S' (r.val+1) (batch p)} ⊆
          ⋃ j ∈ Finset.univ.filter (fun j : Fin L.B => r < j),
            {S' | S' j ∈ {T | localAnswer L.B ε T τ ≠ nullScore L.m τ}} := by
        intro S' hS'
        obtain ⟨j, hrj, _, hla⟩ := F13_diff L γ ε ρ S' r (batch p) hS'
        simp only [Set.mem_iUnion, Set.mem_setOf_eq, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨j, hrj, hla⟩
      have hj : ∀ j ∈ Finset.univ.filter (fun j : Fin L.B => r < j),
          μs.real {S' | S' j ∈ {T | localAnswer L.B ε T τ ≠ nullScore L.m τ}} ≤ δ := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rw [hμs, F13_suffix_marginal _ S r.val j (by rw [Fin.lt_def] at hj; omega)]
        have hrate : upperRate L.m γ H τ ≤ rate L.m (n j) :=
          (hlater j.val j.isLt (by rw [Fin.lt_def] at hj; exact hj)).le
        have h2 := (hA10 j).2 hrate
        have hc : {T : Finset (Cube L.m) | localAnswer L.B ε T τ ≠ nullScore L.m τ} =
            {T | localAnswer L.B ε T τ = nullScore L.m τ}ᶜ := rfl
        rw [hc, measureReal_compl (MeasurableSet.of_discrete), probReal_univ]
        linarith
      calc μs.real _ ≤ μs.real (⋃ j ∈ Finset.univ.filter (fun j : Fin L.B => r < j),
            {S' | S' j ∈ {T | localAnswer L.B ε T τ ≠ nullScore L.m τ}}) := measureReal_mono hsub (measure_ne_top _ _)
        _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin L.B => r < j),
            μs.real {S' | S' j ∈ {T | localAnswer L.B ε T τ ≠ nullScore L.m τ}} :=
            measureReal_biUnion_finset_le _ _
        _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin L.B => r < j), δ := Finset.sum_le_sum hj
        _ ≤ L.B * δ := by
            rw [Finset.sum_const, nsmul_eq_mul]
            have : ((Finset.univ.filter (fun j : Fin L.B => r < j)).card : ℝ) ≤ L.B := by
              exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
            exact mul_le_mul_of_nonneg_right this hδnn
  calc μs.real {S' | ∃ p, L.oracle γ ε ρ S' (batch p) ≠ L.truncated γ ε ρ S' (r.val+1) (batch p)}
      ≤ μs.real (⋃ p ∈ (Finset.univ : Finset (Fin P)), {S' | L.oracle γ ε ρ S' (batch p) ≠
          L.truncated γ ε ρ S' (r.val+1) (batch p)}) := by
        refine measureReal_mono ?_ (measure_ne_top _ _)
        intro S' ⟨p, hp⟩
        exact Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_univ p)) hp
    _ ≤ ∑ p ∈ (Finset.univ : Finset (Fin P)), μs.real {S' | L.oracle γ ε ρ S' (batch p) ≠
          L.truncated γ ε ρ S' (r.val+1) (batch p)} := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ p ∈ (Finset.univ : Finset (Fin P)), (L.B * δ : ℝ) := Finset.sum_le_sum (fun p _ => hq p)
    _ = P * L.B * δ := by simp; ring
