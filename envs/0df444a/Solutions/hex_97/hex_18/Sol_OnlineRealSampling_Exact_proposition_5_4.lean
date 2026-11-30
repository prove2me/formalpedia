-- Prove2me | solution 1 for OnlineRealSampling.Exact.proposition_5_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:21:08.274624+00:00
-- url     : https://prove2.me/submissions/2a21c94d-cca8-4611-af0e-8443ff90c41d

import Mathlib
import Definitions.hex_8c.hex_74.Def_OnlineRealSampling_Exact_Online
import Theorems.hex_df.hex_a5.Thm_OnlineRealSampling_Exact_Aux_sample_local
import Theorems.hex_3e.hex_5e.Thm_OnlineRealSampling_Exact_Aux_coin_stopping_indep
import Theorems.hex_99.hex_3a.Thm_OnlineRealSampling_Exact_Aux_recycle_fibre
import Theorems.hex_89.hex_e5.Thm_OnlineRealSampling_Exact_Aux_sample_law
import Theorems.hex_d4.hex_f5.Thm_OnlineRealSampling_Exact_proposition_5_2
open MeasureTheory
open scoped ENNReal
open OnlineRealSampling.Exact

namespace F10

instance fairBit_isProb : IsProbabilityMeasure fairBit := by
  constructor
  simp only [fairBit, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
  rw [one_add_one_eq_two, one_div, ENNReal.inv_mul_cancel] <;> norm_num

instance coin_isProb : IsProbabilityMeasure coinMeasure := by
  unfold coinMeasure; infer_instance

/-- The stopping time of a `Sample` run. -/
noncomputable def tauS (w : ℕ) (O : OracleAccess) (z M Δ : ℕ) (ω : ℕ → Bool) : Option ℕ :=
  (sampleRun w O z M Δ ω).map (·.T)

/-- Section of a `Sample` event. -/
def secS (w : ℕ) (O : OracleAccess) (z M Δ : ℕ) (P : SampleOut → Prop) : Set (ℕ → Bool) :=
  {ω | ∃ out, sampleRun w O z M Δ ω = some out ∧ P out}

lemma stopS (w : ℕ) (O : OracleAccess) (z M Δ : ℕ) (P : SampleOut → Prop)
    (A : Set (ℕ → Bool)) (hA : MeasurableSet A) :
    MeasurableSet (secS w O z M Δ P) ∧
      coinMeasure {ω | ω ∈ secS w O z M Δ P ∧ ∃ n, tauS w O z M Δ ω = some n ∧
        (fun j => ω (n + j)) ∈ A} = coinMeasure (secS w O z M Δ P) * coinMeasure A := by
  apply Aux.coin_stopping_indep
  · intro ω n h ω' hω'
    unfold tauS at h ⊢
    obtain ⟨out, hout, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [Aux.sample_local w O z M Δ ω ω' out hout hω']
    rfl
  · rintro ω ⟨out, hout, hP⟩
    refine ⟨out.T, by simp [tauS, hout], fun ω' hω' => ⟨out, ?_, hP⟩⟩
    exact Aux.sample_local w O z M Δ ω ω' out hout hω'
  · exact hA

lemma measS (w : ℕ) (O : OracleAccess) (M Δ : ℕ) (P : SampleOut → Prop) :
    MeasurableSet {p : ℕ × (ℕ → Bool) | ∃ out, sampleOn w O M Δ p = some out ∧ P out} := by
  have : {p : ℕ × (ℕ → Bool) | ∃ out, sampleOn w O M Δ p = some out ∧ P out} =
      ⋃ z : ℕ, ({z} : Set ℕ) ×ˢ secS w O z M Δ P := by
    ext ⟨a, ω⟩; simp [secS, sampleOn]
  rw [this]
  exact MeasurableSet.iUnion fun z =>
    (measurableSet_singleton z).prod (stopS w O z M Δ P Set.univ MeasurableSet.univ).1

lemma step_apply (M : ℕ) (S : Set (ℕ × (ℕ → Bool))) (hS : MeasurableSet S) :
    stepMeasure M S = ∑ z ∈ Finset.range M, (M : ℝ≥0∞)⁻¹ * coinMeasure (Prod.mk z ⁻¹' S) := by
  unfold stepMeasure
  rw [Measure.prod_apply hS]
  unfold uniformNat
  rw [lintegral_smul_measure, lintegral_finsetSum_measure]
  simp only [lintegral_dirac, smul_eq_mul]
  rw [Finset.mul_sum]

end F10

open OnlineRealSampling.Exact

theorem solution (w : ℕ) (O : CDFOracle) (hO : O.Valid) (M Δ : ℕ) (hM : 1 ≤ M)
    (hMΔ : M ≤ Δ) :
    (∀ z : ℕ, z < M → ∀ (ω : ℕ → Bool) (out : SampleOut),
        sampleRun w O.toOracleAccess z M Δ ω = some out → out.Z' < out.M' ∧ out.M' ≤ Δ) ∧
      (∀ x m' z' : ℕ, z' < m' →
        stepMeasure M {p | ∃ out, sampleOn w O.toOracleAccess M Δ p = some out ∧ out.X = x ∧
            out.M' = m' ∧ out.Z' = z'} =
          stepMeasure M {p | ∃ out, sampleOn w O.toOracleAccess M Δ p = some out ∧ out.X = x ∧
            out.M' = m'} / (m' : ℝ≥0∞)) := by
  constructor
  · intro z hz ω out hrun
    obtain ⟨h16a, h16b, -, h17b, h18a, -, -, -⟩ :=
      proposition_5_2 w O hO M Δ z hM hMΔ hz ω out hrun
    have hΔ1 : (1 : ℝ) ≤ Δ := by exact_mod_cast le_trans hM hMΔ
    have hpos : 0 < pmf O.F out.X := by
      by_contra hneg
      push Not at hneg
      have : (2 : ℝ) ^ out.sv * M * pmf O.F out.X ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg
      linarith
    obtain ⟨s, Um, Up, hfib, -⟩ := Aux.recycle_fibre w O hO M Δ hM hMΔ out.X hpos
    obtain ⟨-, hUm, hUp, -, -, hcase⟩ := hfib (z, ω) out hrun rfl
    rcases hcase with ⟨h1, h2, h3, h4⟩ | ⟨-, h3, h4⟩
    · refine ⟨by omega, ?_⟩
      have e : (out.M' : ℝ) = (out.Up : ℝ) - out.Um := by
        rw [hUm, hUp]; exact_mod_cast h3
      have key : (2 : ℝ) ^ out.sv * M * pmf O.F out.X =
          2 ^ out.sv * M * O.F out.X - 2 ^ out.sv * M * cdfPrev O.F out.X := by
        unfold pmf; ring
      have : (out.M' : ℝ) ≤ Δ := by rw [e]; linarith
      exact_mod_cast this
    · rw [h3, h4]; exact ⟨Nat.one_pos, le_trans hM hMΔ⟩
  · intro x m' z' hzm
    by_cases hx : 0 < pmf O.F x
    swap
    · have hev : stepMeasure M (sampleEvent w O.toOracleAccess M Δ x) = 0 := by
        rw [(Aux.sample_law w O hO M Δ hM).2 x]
        exact ENNReal.ofReal_eq_zero.2 (not_lt.1 hx)
      have h1 : stepMeasure M {p | ∃ out, sampleOn w O.toOracleAccess M Δ p = some out ∧
          out.X = x ∧ out.M' = m' ∧ out.Z' = z'} = 0 :=
        measure_mono_null (fun p hp => by obtain ⟨out, h, hX, _⟩ := hp; exact ⟨out, h, hX⟩) hev
      have h2 : stepMeasure M {p | ∃ out, sampleOn w O.toOracleAccess M Δ p = some out ∧
          out.X = x ∧ out.M' = m'} = 0 :=
        measure_mono_null (fun p hp => by obtain ⟨out, h, hX, _⟩ := hp; exact ⟨out, h, hX⟩) hev
      rw [h1, h2, ENNReal.zero_div]
    obtain ⟨s, Um, Up, hfib, hunif⟩ := Aux.recycle_fibre w O hO M Δ hM hMΔ x hx
    by_cases hm1 : m' = 1
    · subst hm1
      have hz0 : z' = 0 := by omega
      subst hz0
      have : {p | ∃ out, sampleOn w O.toOracleAccess M Δ p = some out ∧ out.X = x ∧
          out.M' = 1 ∧ out.Z' = 0} = {p | ∃ out, sampleOn w O.toOracleAccess M Δ p = some out ∧
          out.X = x ∧ out.M' = 1} := by
        ext p
        constructor
        · rintro ⟨out, h, hX, hM', -⟩; exact ⟨out, h, hX, hM'⟩
        · rintro ⟨out, h, hX, hM'⟩
          refine ⟨out, h, hX, hM', ?_⟩
          obtain ⟨-, -, -, -, -, hcase⟩ := hfib p out h hX
          rcases hcase with ⟨h1, h2, h3, h4⟩ | ⟨-, h3, h4⟩
          · omega
          · exact h4
      rw [this, Nat.cast_one, div_one]
    have hm2 : 2 ≤ m' := by omega
    by_cases hU : Up - Um = (m' : ℤ)
    · have hAeq : {p | ∃ out, sampleOn w O.toOracleAccess M Δ p = some out ∧ out.X = x ∧
          out.M' = m' ∧ out.Z' = z'} = {p | ∃ out, sampleOn w O.toOracleAccess M Δ p = some out ∧
          out.X = x ∧ out.V = Um + z'} := by
        ext p
        constructor
        · rintro ⟨out, h, hX, hM', hZ'⟩
          refine ⟨out, h, hX, ?_⟩
          obtain ⟨-, -, -, -, -, hcase⟩ := hfib p out h hX
          rcases hcase with ⟨h1, h2, h3, h4⟩ | ⟨-, h3, h4⟩
          · omega
          · omega
        · rintro ⟨out, h, hX, hV⟩
          refine ⟨out, h, hX, ?_⟩
          obtain ⟨-, -, -, -, -, hcase⟩ := hfib p out h hX
          rcases hcase with ⟨h1, h2, h3, h4⟩ | ⟨hn, h3, h4⟩
          · constructor <;> omega
          · exfalso; apply hn; constructor <;> omega
      have hBeq : {p | ∃ out, sampleOn w O.toOracleAccess M Δ p = some out ∧ out.X = x ∧
          out.M' = m'} = ⋃ j ∈ Finset.range m', {p | ∃ out,
            sampleOn w O.toOracleAccess M Δ p = some out ∧ out.X = x ∧ out.V = Um + j} := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range]
        constructor
        · rintro ⟨out, h, hX, hM'⟩
          obtain ⟨-, -, -, -, -, hcase⟩ := hfib p out h hX
          rcases hcase with ⟨h1, h2, h3, h4⟩ | ⟨-, h3, h4⟩
          · exact ⟨out.Z', by omega, out, h, hX, by omega⟩
          · omega
        · rintro ⟨j, hj, out, h, hX, hV⟩
          refine ⟨out, h, hX, ?_⟩
          obtain ⟨-, -, -, -, -, hcase⟩ := hfib p out h hX
          rcases hcase with ⟨h1, h2, h3, h4⟩ | ⟨hn, h3, h4⟩
          · omega
          · exfalso; apply hn; constructor <;> omega
      have hval : ∀ j : ℕ, j < m' → stepMeasure M {p | ∃ out,
          sampleOn w O.toOracleAccess M Δ p = some out ∧ out.X = x ∧ out.V = Um + j} =
            ENNReal.ofReal (1 / (2 ^ s * M)) := fun j hj => hunif _ (by omega) (by omega)
      rw [hAeq, hBeq, measure_biUnion_finset, hval z' hzm]
      · rw [Finset.sum_congr rfl (fun j hj => hval j (Finset.mem_range.1 hj)), Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, mul_comm (m' : ℝ≥0∞), ENNReal.mul_div_cancel_right]
        · exact_mod_cast (by omega : m' ≠ 0)
        · exact ENNReal.natCast_ne_top m'
      · intro i _ j _ hij
        rw [Function.onFun, Set.disjoint_left]
        rintro p ⟨o1, h1, -, hv1⟩ ⟨o2, h2, -, hv2⟩
        rw [h1] at h2
        cases h2
        exact hij (by omega)
      · intro j _
        exact F10.measS w O.toOracleAccess M Δ _
    · have hB : {p | ∃ out, sampleOn w O.toOracleAccess M Δ p = some out ∧ out.X = x ∧
          out.M' = m'} = ∅ := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨out, h, hX, hM'⟩
        obtain ⟨-, -, -, -, -, hcase⟩ := hfib p out h hX
        rcases hcase with ⟨h1, h2, h3, h4⟩ | ⟨-, h3, h4⟩
        · omega
        · omega
      have hA : {p | ∃ out, sampleOn w O.toOracleAccess M Δ p = some out ∧ out.X = x ∧
          out.M' = m' ∧ out.Z' = z'} = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro p ⟨out, h, hX, hM', -⟩
        have : p ∈ (∅ : Set _) := hB ▸ ⟨out, h, hX, hM'⟩
        exact this
      rw [hA, hB, measure_empty, ENNReal.zero_div]
