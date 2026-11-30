-- Prove2me | solution 1 for HypergraphUnreliability.FPRAS.eq_9_8_9_9_params
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T19:01:35.205363+00:00
-- url     : https://prove2.me/submissions/d65b9eda-09f5-4ea6-84b3-9dec4442cad7

import Mathlib
import Definitions.hex_14.hex_bd.Def_HypergraphUnreliability_FPRAS_WeightedAlgorithm
import Definitions.hex_dc.hex_01.Def_HypergraphUnreliability_FPRAS_JumpChain
import Theorems.hex_e7.hex_d2.Thm_HypergraphUnreliability_FPRAS_logLower_bounds
import Theorems.hex_4d.hex_2e.Thm_HypergraphUnreliability_FPRAS_lemma_7_3_one_sample

noncomputable section

open scoped BigOperators Classical

namespace HypergraphUnreliability.FPRAS.L989

open HypergraphUnreliability.FPRAS LabeledHypergraph

lemma eqvGen_empty {α : Type} {r : α → α → Prop} (hr : ∀ u v, ¬ r u v) {u v : α}
    (h : Relation.EqvGen r u v) : u = v := by
  induction h with
  | rel a b hab => exact absurd hab (hr a b)
  | refl => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

lemma m_pos (D : QuotientData) (hD : D.Regular) : 1 ≤ D.m := by
  by_contra hm
  have hn := hD.standing.two_le
  have hc := hD.standing.connected ⟨0, by omega⟩ ⟨1, by omega⟩
  have := eqvGen_empty (r := fun u v => ∃ e, e ∉ (∅ : Finset (Fin D.m)) ∧ u ∈ D.H.inc e ∧ v ∈ D.H.inc e)
    (fun u v ⟨e, _⟩ => by have := e.2; omega) hc
  simp [Fin.ext_iff] at this

/-- Every rounded rate is positive: `r′_e ≥ l_e + τ/4 > 0`. -/
lemma roundedRate_pos (D : QuotientData) (hD : D.Regular) (ε : ℚ) (h0 : 0 < ε) (e : Fin D.m) :
    0 < D.roundedRate ε e := by
  have hm := m_pos D hD
  have hτ : 0 < D.τ ε := by unfold QuotientData.τ; positivity
  have hl := (logLower_bounds (D.fail e).num (D.fail e).den (D.τ ε / 4) (hD.num_pos e) (hD.num_lt e)
    (by positivity)).1
  have hl' : 0 ≤ D.lowerRate ε e := by unfold QuotientData.lowerRate; exact_mod_cast hl
  set d : ℚ := (1 / 2 : ℚ) ^ D.a ε with hd
  have hdpos : 0 < d := by positivity
  show 0 < d * (⌈(D.lowerRate ε e + D.τ ε / 4) / d⌉ : ℤ)
  have := Int.le_ceil ((D.lowerRate ε e + D.τ ε / 4) / d)
  rw [div_le_iff₀ hdpos] at this
  have h2 : 0 < D.lowerRate ε e + D.τ ε / 4 := by linarith
  nlinarith

theorem params_main (D : QuotientData) (hD : D.Regular) (ε δ : ℚ) (h0 : 0 < ε) (h1 : ε < 1) :
    (1 / (D.L' ε : ℚ)) * D.R ε ≤ 1 ∧
    (D.R ε) ^ 2 / (D.L' ε : ℚ) ≤ ε / (1024 * D.N) ∧
    1 ≤ (D.params ε δ).q ∧
    (D.N + (D.L' ε : ℚ) * (2 * D.m + 2)) * (1 / 2 : ℚ) ^ (D.params ε δ).q ≤ ε / (1024 * D.N) ∧
    tvDist (D.params ε δ).sampleLaw (D.params ε δ).exactSampleLaw ≤ ((ε / (1024 * D.N) : ℚ) : ℝ) := by
  have hm := m_pos D hD
  have hmq : (1 : ℚ) ≤ D.m := by exact_mod_cast hm
  have hn := hD.standing.two_le
  have hN : (1 : ℚ) ≤ D.N := by
    unfold QuotientData.N; exact_mod_cast Nat.choose_pos hn
  have hR0 : 0 ≤ D.R ε := Finset.sum_nonneg (fun e _ => (roundedRate_pos D hD ε h0 e).le)
  set M := D.M₀ ε with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hRM : D.R ε ≤ M := le_max_right _ _
  have hLge : 1024 * D.N * M ^ 2 / ε ≤ (D.L' ε : ℚ) := Nat.le_ceil _
  have hMle : M ≤ 1024 * D.N * M ^ 2 / ε := by
    rw [le_div_iff₀ h0]
    nlinarith [mul_le_mul_of_nonneg_left hN (by positivity : (0:ℚ) ≤ M ^ 2),
      mul_le_mul_of_nonneg_left hM1 (by positivity : (0:ℚ) ≤ M)]
  have hLpos : (0 : ℚ) < D.L' ε := by linarith
  -- (i) h′R ≤ 1
  have hi : (1 / (D.L' ε : ℚ)) * D.R ε ≤ 1 := by
    rw [one_div_mul_eq_div, div_le_one hLpos]; linarith
  -- (ii) R²/L′ ≤ ε/(1024N)
  have hii : (D.R ε) ^ 2 / (D.L' ε : ℚ) ≤ ε / (1024 * D.N) := by
    rw [div_le_div_iff₀ hLpos (by positivity)]
    have hR2 : (D.R ε) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hR0 hRM 2
    have := (div_le_iff₀ h0).mp hLge
    nlinarith [mul_le_mul_of_nonneg_left hR2 (by positivity : (0:ℚ) ≤ 1024 * D.N)]
  -- (iii) the bit width
  set v : ℚ := 1024 * D.N * (D.N + (D.L' ε : ℚ) * (2 * D.m + 2)) / ε with hv
  have hvpos : 0 < v := by rw [hv]; positivity
  have hne : {q : ℕ | 1 ≤ q ∧ v ≤ 2 ^ q}.Nonempty := by
    obtain ⟨q, hq⟩ := pow_unbounded_of_one_lt v (by norm_num : (1 : ℚ) < 2)
    refine ⟨q + 1, by omega, ?_⟩
    have : (2 : ℚ) ^ q ≤ 2 ^ (q + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hqmem : (D.params ε δ).q ∈ {q : ℕ | 1 ≤ q ∧ v ≤ 2 ^ q} := by
    show bitWidth _ ∈ _
    exact Nat.sInf_mem hne
  have hq1 : 1 ≤ (D.params ε δ).q := hqmem.1
  have hq2 : v ≤ 2 ^ (D.params ε δ).q := hqmem.2
  have hiii : (D.N + (D.L' ε : ℚ) * (2 * D.m + 2)) * (1 / 2 : ℚ) ^ (D.params ε δ).q ≤
      ε / (1024 * D.N) := by
    rw [one_div_pow, mul_one_div, div_le_iff₀ (by positivity)]
    have : D.N + (D.L' ε : ℚ) * (2 * D.m + 2) = ε / (1024 * D.N) * v := by
      rw [hv]; field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left hq2 (by positivity)
  refine ⟨hi, hii, hq1, hiii, ?_⟩
  -- (iv) Lemma 7.3 for the weighted parameters
  set P := D.params ε δ with hP
  have hH : P.H.Standing := hD.standing
  have hr : ∀ e, 0 < P.r e := roundedRate_pos D hD ε h0
  have hΛ : P.Λ = P.H.minCut P.r := rfl
  have hh : 0 ≤ P.h := by show (0 : ℚ) ≤ 1 / (D.L' ε : ℚ); positivity
  have hsum : P.h * ∑ e, P.r e ≤ 1 := hi
  have h2 := lemma_7_3_one_sample P hH hr hΛ hh hsum hq1
  refine h2.trans ?_
  have hNr : ((D.n.choose 2 : ℕ) : ℝ) = ((D.N : ℚ) : ℝ) := by unfold QuotientData.N; push_cast; rfl
  have hPL : P.L = D.L' ε := rfl
  rw [hNr, hPL]
  have key : (((D.N + (D.L' ε : ℚ) * (2 * D.m + 2)) * (1 / 2 : ℚ) ^ P.q : ℚ) : ℝ) ≤
      ((ε / (1024 * D.N) : ℚ) : ℝ) := by exact_mod_cast hiii
  refine le_of_eq_of_le ?_ key
  push_cast; ring

end HypergraphUnreliability.FPRAS.L989

open HypergraphUnreliability.FPRAS HypergraphUnreliability.FPRAS.L989 in
theorem solution (D : QuotientData) (hD : D.Regular) (ε δ : ℚ) (h0 : 0 < ε) (h1 : ε < 1) :
    (1 / (D.L' ε : ℚ)) * D.R ε ≤ 1 ∧
    (D.R ε) ^ 2 / (D.L' ε : ℚ) ≤ ε / (1024 * D.N) ∧
    1 ≤ (D.params ε δ).q ∧
    (D.N + (D.L' ε : ℚ) * (2 * D.m + 2)) * (1 / 2 : ℚ) ^ (D.params ε δ).q ≤ ε / (1024 * D.N) ∧
    tvDist (D.params ε δ).sampleLaw (D.params ε δ).exactSampleLaw ≤ ((ε / (1024 * D.N) : ℚ) : ℝ) :=
  params_main D hD ε δ h0 h1
