-- Prove2me | solution 1 for FuchsVdGraaf.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T10:26:22.711119+00:00
-- url     : https://prove2.me/submissions/c5116319-90cf-444f-af0a-246719638c40

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_a3.hex_ab.Def_WildeQIT_binaryEntropy
import Definitions.hex_12.hex_22.Def_FuchsVdGraaf_qErrorProb
import Definitions.hex_ad.hex_47.Def_FuchsVdGraaf_qKolmogorov
import Definitions.hex_64.hex_d5.Def_FuchsVdGraaf_qBhattacharyya
import Definitions.hex_0a.hex_5a.Def_FuchsVdGraaf_qShannonDist
import Theorems.hex_db.hex_08.Thm_FuchsVdGraaf_proposition_1
import Theorems.hex_ea.hex_aa.Thm_FuchsVdGraaf_proposition_3
import Theorems.hex_72.hex_03.Thm_FuchsVdGraaf_proposition_5_43
import Theorems.hex_f0.hex_b1.Thm_FuchsVdGraaf_proposition_5_44
import Theorems.hex_e6.hex_24.Thm_FuchsVdGraaf_proposition_5_45
import Theorems.hex_2f.hex_5a.Thm_FuchsVdGraaf_convex_H2_g

open scoped MatrixOrder ComplexOrder
open Matrix FuchsVdGraaf

namespace FvgT1Aux

lemma re_trace_mul_nonneg {n : Type} [Fintype n] [DecidableEq n] (ρ E : Matrix n n ℂ)
    (hρ : ρ.PosSemidef) (hE : E.PosSemidef) : 0 ≤ (ρ * E).trace.re := by
  have h0 : (0 : Matrix n n ℂ) ≤ ρ := nonneg_iff_posSemidef.mpr hρ
  obtain ⟨b, hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h0
  have : (ρ * E).trace = (b * E * bᴴ).trace := by
    rw [hb, star_eq_conjTranspose, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [this]
  exact (Complex.nonneg_iff.mp (hE.mul_mul_conjTranspose_same b).trace_nonneg).1

lemma outcome_prob {n : Type} [Fintype n] [DecidableEq n] {ρ : Matrix n n ℂ}
    (h : WildeQIT.IsDensityOperator ρ) {m : ℕ} {E : Fin m → Matrix n n ℂ} (hE : IsPOVM E) :
    IsProbDist (outcomeDist ρ E) := by
  refine ⟨fun x => re_trace_mul_nonneg ρ (E x) h.1 (hE.1 x), ?_⟩
  simp only [outcomeDist]
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum, hE.2, Matrix.mul_one, h.2]
  simp

lemma povm_one {n : Type} [Fintype n] [DecidableEq n] :
    IsPOVM (![1] : Fin 1 → Matrix n n ℂ) :=
  ⟨fun x => by fin_cases x; exact PosSemidef.one, by simp⟩

lemma errorProb_nonneg {X : Type} [Fintype X] {p0 p1 : X → ℝ} (h0 : IsProbDist p0)
    (h1 : IsProbDist p1) : 0 ≤ errorProb p0 p1 := by
  unfold errorProb
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => le_min (h0.1 x) (h1.1 x))

lemma bhatt_nonneg {X : Type} [Fintype X] (p0 p1 : X → ℝ) : 0 ≤ bhattacharyya p0 p1 :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

lemma bhatt_le_one {X : Type} [Fintype X] {p0 p1 : X → ℝ} (h0 : IsProbDist p0)
    (h1 : IsProbDist p1) : bhattacharyya p0 p1 ≤ 1 := by
  unfold bhattacharyya
  calc ∑ x, Real.sqrt (p0 x * p1 x) ≤ ∑ x, (p0 x + p1 x) / 2 := by
        refine Finset.sum_le_sum fun x _ => ?_
        have a := h0.1 x; have b := h1.1 x
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith [sq_nonneg (p0 x - p1 x)]
    _ = 1 := by rw [← Finset.sum_div, Finset.sum_add_distrib, h0.2, h1.2]; norm_num

lemma kolm_le_one {X : Type} [Fintype X] {p0 p1 : X → ℝ} (h0 : IsProbDist p0)
    (h1 : IsProbDist p1) : kolmogorov p0 p1 ≤ 1 := by
  unfold kolmogorov
  have : ∑ x, |p0 x - p1 x| ≤ ∑ x, (p0 x + p1 x) := by
    refine Finset.sum_le_sum fun x _ => ?_
    have a := h0.1 x; have b := h1.1 x
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  rw [Finset.sum_add_distrib, h0.2, h1.2] at this
  linarith

lemma binaryEntropy_continuous : Continuous WildeQIT.binaryEntropy := by
  have : WildeQIT.binaryEntropy = fun p => -(p * Real.log p) / Real.log 2 -
      ((1 - p) * Real.log (1 - p)) / Real.log 2 := by
    funext p; simp only [WildeQIT.binaryEntropy, Real.logb]; ring
  rw [this]
  exact (Real.continuous_mul_log.neg.div_const _).sub
    ((Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).div_const _)

lemma H2g_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    WildeQIT.binaryEntropy (1 / 2 - 1 / 2 * Real.sqrt (1 - a ^ 2)) ≤
      WildeQIT.binaryEntropy (1 / 2 - 1 / 2 * Real.sqrt (1 - b ^ 2)) := by
  have hseg : a ∈ segment ℝ (-b) b := by
    rw [segment_eq_Icc (by linarith)]; exact ⟨by linarith, hab⟩
  have := convex_H2_g.le_on_segment (x := -b) (y := b) ⟨by linarith, by linarith⟩
    ⟨by linarith, hb⟩ hseg
  simpa [neg_sq] using this

end FvgT1Aux

open FvgT1Aux in
theorem solution {n : Type} [Fintype n] [DecidableEq n] (ρ0 ρ1 : Matrix n n ℂ)
    (h0 : WildeQIT.IsDensityOperator ρ0) (h1 : WildeQIT.IsDensityOperator ρ1) :
    -- (43), quantum operands
    (1 - qBhattacharyya ρ0 ρ1 ≤ qKolmogorov ρ0 ρ1 ∧
      qKolmogorov ρ0 ρ1 ≤ Real.sqrt (1 - qBhattacharyya ρ0 ρ1 ^ 2)) ∧
    -- (44), quantum operands
    (1 - WildeQIT.binaryEntropy (qErrorProb ρ0 ρ1) ≤ qShannonDist ρ0 ρ1 ∧
      qShannonDist ρ0 ρ1 ≤ 1 - 2 * qErrorProb ρ0 ρ1) ∧
    -- (45), quantum operands, = (48) (corrected: `√(1 − B²)`)
    (1 - qBhattacharyya ρ0 ρ1 ≤ qShannonDist ρ0 ρ1 ∧
      qShannonDist ρ0 ρ1 ≤
        1 - WildeQIT.binaryEntropy (1 / 2 - 1 / 2 * Real.sqrt (1 - qBhattacharyya ρ0 ρ1 ^ 2))) ∧
    -- (46)
    (1 - qBhattacharyya ρ0 ρ1 ≤ 1 / 2 * WildeQIT.traceNorm (ρ0 - ρ1) ∧
      1 / 2 * WildeQIT.traceNorm (ρ0 - ρ1) ≤ Real.sqrt (1 - qBhattacharyya ρ0 ρ1 ^ 2)) ∧
    -- (47)
    (1 - WildeQIT.binaryEntropy (1 / 2 - 1 / 4 * WildeQIT.traceNorm (ρ0 - ρ1)) ≤
        qShannonDist ρ0 ρ1 ∧
      qShannonDist ρ0 ρ1 ≤ 1 / 2 * WildeQIT.traceNorm (ρ0 - ρ1)) := by
  -- the four value sets and their basic properties
  set SB := {v : ℝ | ∃ (m : ℕ) (E : Fin m → Matrix n n ℂ),
    IsPOVM E ∧ v = bhattacharyya (outcomeDist ρ0 E) (outcomeDist ρ1 E)} with hSB
  set SK := {v : ℝ | ∃ (m : ℕ) (E : Fin m → Matrix n n ℂ),
    IsPOVM E ∧ v = kolmogorov (outcomeDist ρ0 E) (outcomeDist ρ1 E)} with hSK
  set SP := {v : ℝ | ∃ (m : ℕ) (E : Fin m → Matrix n n ℂ),
    IsPOVM E ∧ v = errorProb (outcomeDist ρ0 E) (outcomeDist ρ1 E)} with hSP
  set SS := {v : ℝ | ∃ (m : ℕ) (E : Fin m → Matrix n n ℂ),
    IsPOVM E ∧ v = shannonDist (outcomeDist ρ0 E) (outcomeDist ρ1 E)} with hSS
  have eB : qBhattacharyya ρ0 ρ1 = sInf SB := rfl
  have eK : qKolmogorov ρ0 ρ1 = sSup SK := rfl
  have eP : qErrorProb ρ0 ρ1 = sInf SP := rfl
  have eS : qShannonDist ρ0 ρ1 = sSup SS := rfl
  have pd : ∀ {m : ℕ} {E : Fin m → Matrix n n ℂ}, IsPOVM E →
      IsProbDist (outcomeDist ρ0 E) ∧ IsProbDist (outcomeDist ρ1 E) :=
    fun hE => ⟨outcome_prob h0 hE, outcome_prob h1 hE⟩
  have neB : SB.Nonempty := ⟨_, 1, ![1], povm_one, rfl⟩
  have neK : SK.Nonempty := ⟨_, 1, ![1], povm_one, rfl⟩
  have neP : SP.Nonempty := ⟨_, 1, ![1], povm_one, rfl⟩
  have neS : SS.Nonempty := ⟨_, 1, ![1], povm_one, rfl⟩
  have bdB : BddBelow SB := ⟨0, by rintro v ⟨m, E, hE, rfl⟩; exact bhatt_nonneg _ _⟩
  have bdK : BddAbove SK := ⟨1, by
    rintro v ⟨m, E, hE, rfl⟩; exact kolm_le_one (pd hE).1 (pd hE).2⟩
  have bdP : BddBelow SP := ⟨0, by
    rintro v ⟨m, E, hE, rfl⟩; exact errorProb_nonneg (pd hE).1 (pd hE).2⟩
  have bdS : BddAbove SS := ⟨1, by
    rintro v ⟨m, E, hE, rfl⟩
    have := (proposition_5_44 _ _ (pd hE).1 (pd hE).2).2
    have := errorProb_nonneg (pd hE).1 (pd hE).2
    linarith⟩
  have Bq_le : ∀ {m : ℕ} {E : Fin m → Matrix n n ℂ}, IsPOVM E →
      qBhattacharyya ρ0 ρ1 ≤ bhattacharyya (outcomeDist ρ0 E) (outcomeDist ρ1 E) :=
    fun hE => csInf_le bdB ⟨_, _, hE, rfl⟩
  have K_le : ∀ {m : ℕ} {E : Fin m → Matrix n n ℂ}, IsPOVM E →
      kolmogorov (outcomeDist ρ0 E) (outcomeDist ρ1 E) ≤ qKolmogorov ρ0 ρ1 :=
    fun hE => le_csSup bdK ⟨_, _, hE, rfl⟩
  have Pq_le : ∀ {m : ℕ} {E : Fin m → Matrix n n ℂ}, IsPOVM E →
      qErrorProb ρ0 ρ1 ≤ errorProb (outcomeDist ρ0 E) (outcomeDist ρ1 E) :=
    fun hE => csInf_le bdP ⟨_, _, hE, rfl⟩
  have S_le : ∀ {m : ℕ} {E : Fin m → Matrix n n ℂ}, IsPOVM E →
      shannonDist (outcomeDist ρ0 E) (outcomeDist ρ1 E) ≤ qShannonDist ρ0 ρ1 :=
    fun hE => le_csSup bdS ⟨_, _, hE, rfl⟩
  have Bq0 : 0 ≤ qBhattacharyya ρ0 ρ1 :=
    le_csInf neB (by rintro v ⟨m, E, hE, rfl⟩; exact bhatt_nonneg _ _)
  -- (43)
  have h43l : 1 - qBhattacharyya ρ0 ρ1 ≤ qKolmogorov ρ0 ρ1 := by
    have : 1 - qKolmogorov ρ0 ρ1 ≤ qBhattacharyya ρ0 ρ1 := by
      refine le_csInf neB ?_
      rintro v ⟨m, E, hE, rfl⟩
      have := (proposition_5_43 _ _ (pd hE).1 (pd hE).2).1
      have := K_le hE
      linarith
    linarith
  have h43r : qKolmogorov ρ0 ρ1 ≤ Real.sqrt (1 - qBhattacharyya ρ0 ρ1 ^ 2) := by
    refine csSup_le neK ?_
    rintro v ⟨m, E, hE, rfl⟩
    refine (proposition_5_43 _ _ (pd hE).1 (pd hE).2).2.trans (Real.sqrt_le_sqrt ?_)
    have := pow_le_pow_left₀ Bq0 (Bq_le hE) 2
    linarith
  -- (44)
  have h44r : qShannonDist ρ0 ρ1 ≤ 1 - 2 * qErrorProb ρ0 ρ1 := by
    refine csSup_le neS ?_
    rintro v ⟨m, E, hE, rfl⟩
    have := (proposition_5_44 _ _ (pd hE).1 (pd hE).2).2
    have := Pq_le hE
    linarith
  have h44l : 1 - WildeQIT.binaryEntropy (qErrorProb ρ0 ρ1) ≤ qShannonDist ρ0 ρ1 := by
    have hcl : IsClosed {x : ℝ | 1 - qShannonDist ρ0 ρ1 ≤ WildeQIT.binaryEntropy x} :=
      isClosed_le continuous_const binaryEntropy_continuous
    have hsub : SP ⊆ {x : ℝ | 1 - qShannonDist ρ0 ρ1 ≤ WildeQIT.binaryEntropy x} := by
      rintro v ⟨m, E, hE, rfl⟩
      have := (proposition_5_44 _ _ (pd hE).1 (pd hE).2).1
      have := S_le hE
      show 1 - qShannonDist ρ0 ρ1 ≤ WildeQIT.binaryEntropy _
      linarith
    have := closure_minimal hsub hcl (csInf_mem_closure neP bdP)
    have : 1 - qShannonDist ρ0 ρ1 ≤ WildeQIT.binaryEntropy (qErrorProb ρ0 ρ1) := this
    linarith
  -- (45)
  have h45l : 1 - qBhattacharyya ρ0 ρ1 ≤ qShannonDist ρ0 ρ1 := by
    have : 1 - qShannonDist ρ0 ρ1 ≤ qBhattacharyya ρ0 ρ1 := by
      refine le_csInf neB ?_
      rintro v ⟨m, E, hE, rfl⟩
      have := (proposition_5_45 _ _ (pd hE).1 (pd hE).2).1
      have := S_le hE
      linarith
    linarith
  have h45r : qShannonDist ρ0 ρ1 ≤
      1 - WildeQIT.binaryEntropy (1 / 2 - 1 / 2 * Real.sqrt (1 - qBhattacharyya ρ0 ρ1 ^ 2)) := by
    refine csSup_le neS ?_
    rintro v ⟨m, E, hE, rfl⟩
    have := (proposition_5_45 _ _ (pd hE).1 (pd hE).2).2
    have := H2g_mono Bq0 (Bq_le hE) (bhatt_le_one (pd hE).1 (pd hE).2)
    linarith
  -- (46), (47) via Propositions 3 and 1
  have hK := (proposition_3 ρ0 ρ1 h0 h1).2
  have hP := (proposition_1 ρ0 ρ1 h0 h1).2
  refine ⟨⟨h43l, h43r⟩, ⟨h44l, h44r⟩, ⟨h45l, h45r⟩, ⟨hK ▸ h43l, hK ▸ h43r⟩, ?_, ?_⟩
  · rw [← hP]; exact h44l
  · linarith
