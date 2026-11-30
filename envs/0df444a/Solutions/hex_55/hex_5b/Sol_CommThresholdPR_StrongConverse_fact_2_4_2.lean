-- Prove2me | solution 2 for CommThresholdPR.StrongConverse.fact_2_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:38:26.233523+00:00
-- url     : https://prove2.me/submissions/b75e6eb9-ff49-4f83-8958-52ffde88b0cd

import Definitions.hex_37.hex_9c.Def_CommThresholdPR_StrongConverse_LibDiv
import Definitions.hex_41.hex_cf.Def_CommThresholdPR_StrongConverse_LibProto

-- ===== inlined module F24 =====

/-! # CT.F24 — milestone `fact_2_4` (local name `ct_fact_2_4`) -/

noncomputable section
open scoped BigOperators
namespace CommThresholdPR.StrongConverse

section F24
variable {Z W : Type} [Fintype Z] [Fintype W]

/-- Sum over `Bool × α` of a fibre indicator. -/
theorem f24_sum_fiber {α : Type} [Fintype α] [DecidableEq α] (v : Bool × α → ℝ) (ω : α) :
    (∑ a : Bool × α, if a.2 = ω then v a else 0) = v (true, ω) + v (false, ω) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp [Finset.sum_ite_eq']

/-- The mixture `(1-t) ρ + t r` as a law with an explicit flag. -/
def f24M (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (ρ r : PMF (Z × W)) : PMF (Bool × (Z × W)) :=
  PMF.ofFintype (fun a => ENNReal.ofReal (if a.1 then t * (r a.2).toReal else (1 - t) * (ρ a.2).toReal))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => by
        split_ifs
        · exact mul_nonneg ht0.le (pmf_toReal_nonneg _ _)
        · exact mul_nonneg (by linarith) (pmf_toReal_nonneg _ _))]
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [if_true, Bool.false_eq_true, if_false, ← Finset.mul_sum, pmf_sum_toReal]
      rw [show t * 1 + (1 - t) * 1 = 1 by ring, ENNReal.ofReal_one])

theorem f24M_apply (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (ρ r : PMF (Z × W)) (a : Bool × (Z × W)) :
    (f24M t ht0 ht1 ρ r a).toReal =
      if a.1 then t * (r a.2).toReal else (1 - t) * (ρ a.2).toReal := by
  unfold f24M
  rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal]
  split_ifs
  · exact mul_nonneg ht0.le (pmf_toReal_nonneg _ _)
  · exact mul_nonneg (by linarith) (pmf_toReal_nonneg _ _)

theorem f24_mix (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (ρ r m : PMF (Z × W))
    (hm : ∀ ω, (m ω).toReal = (1 - t) * (ρ ω).toReal + t * (r ω).toReal) :
    (1 - t) * condEntropy ρ Prod.fst Prod.snd + t * condEntropy r Prod.fst Prod.snd ≤
        condEntropy m Prod.fst Prod.snd ∧
      condEntropy m Prod.fst Prod.snd ≤
        (1 - t) * condEntropy ρ Prod.fst Prod.snd + t * condEntropy r Prod.fst Prod.snd +
          WildeQIT.binaryEntropy t := by
  classical
  set M := f24M t ht0 ht1 ρ r with hMdef
  have hMa : ∀ a, (M a).toReal =
      if a.1 then t * (r a.2).toReal else (1 - t) * (ρ a.2).toReal := f24M_apply t ht0 ht1 ρ r
  -- marginal
  have hmap : M.map Prod.snd = m := by
    apply div_pmf_ext; intro ω
    rw [map_apply_toReal, f24_sum_fiber, hm]
    simp only [hMa]; simp; ring
  have hprobT : prob M (fun a => a.1 = true) = t := by
    rw [prob_def, Fintype.sum_prod_type, Fintype.sum_bool]
    simp [hMa, ← Finset.mul_sum, pmf_sum_toReal]
  have hprobF : prob M (fun a => a.1 = false) = 1 - t := by
    rw [prob_def, Fintype.sum_prod_type, Fintype.sum_bool]
    simp [hMa, ← Finset.mul_sum, pmf_sum_toReal]
  have hcT : (condition M (fun a => a.1 = true)).map Prod.snd = r := by
    apply div_pmf_ext; intro ω
    rw [map_apply_toReal, f24_sum_fiber]
    rw [condition_apply_toReal _ _ (by rw [hprobT]; exact ht0),
      condition_apply_toReal _ _ (by rw [hprobT]; exact ht0), hprobT]
    simp only [hMa]; simp; field_simp
  have hcF : (condition M (fun a => a.1 = false)).map Prod.snd = ρ := by
    apply div_pmf_ext; intro ω
    rw [map_apply_toReal, f24_sum_fiber]
    rw [condition_apply_toReal _ _ (by rw [hprobF]; linarith),
      condition_apply_toReal _ _ (by rw [hprobF]; linarith), hprobF]
    simp only [hMa]; simp
    have : (1 - t) ≠ 0 := by linarith
    field_simp
  -- condEntropy of m in terms of M
  have hm' : condEntropy m Prod.fst Prod.snd =
      condEntropy M (fun a => a.2.1) (fun a => a.2.2) := by
    rw [← hmap, condEntropy_map]
  -- per-slice conditional entropy
  have slice : ∀ (k : Bool) (L : PMF (Z × W)),
      (condition M (fun a => a.1 = k)).map Prod.snd = L →
      entropy (condition M (fun a => a.1 = k)) (fun a => (a.2.1, a.2.2)) -
        entropy (condition M (fun a => a.1 = k)) (fun a => a.2.2) =
        condEntropy L Prod.fst Prod.snd := by
    intro k L hL
    rw [← hL, condEntropy_map]
    rfl
  -- H(Z | W, K)
  have hZWK : condEntropy M (fun a => a.2.1) (fun a => (a.2.2, a.1)) =
      (1 - t) * condEntropy ρ Prod.fst Prod.snd + t * condEntropy r Prod.fst Prod.snd := by
    have e : condEntropy M (fun a => a.2.1) (fun a => (a.2.2, a.1)) =
        condEntropy M (fun a => (a.2.1, a.2.2)) (fun a => a.1) -
          condEntropy M (fun a => a.2.2) (fun a => a.1) := by
      unfold condEntropy
      have : entropy M (fun a => (a.2.1, (a.2.2, a.1))) =
          entropy M (fun a => ((a.2.1, a.2.2), a.1)) :=
        entropy_congr_ae M _ _ (fun x => (x.1.1, (x.1.2, x.2))) (fun x => ((x.1, x.2.1), x.2.2))
          (fun _ _ => rfl) (fun _ _ => rfl)
      rw [this]; ring
    rw [e, condEntropy_eq_sum, condEntropy_eq_sum, ← Finset.sum_sub_distrib, Fintype.sum_bool]
    simp only [← mul_sub]
    rw [slice true r hcT, slice false ρ hcF, hprobT, hprobF]
    ring
  rw [hm']
  constructor
  · rw [← hZWK]; exact condEntropy_anti M _ _ _
  · rw [← hZWK]
    have hK : entropy M (fun a => a.1) = WildeQIT.binaryEntropy t := by
      rw [entropy_bool, hprobT]
    rw [← hK]
    unfold condEntropy
    have h1 : entropy M (fun a => (a.2.1, a.2.2)) ≤ entropy M (fun a => (a.2.1, (a.2.2, a.1))) :=
      entropy_le_of_ae M _ _ (fun x => (x.1, x.2.1)) (fun _ _ => rfl)
    have h2 := entropy_pair_le_add M (fun a => a.2.2) (fun a => a.1)
    linarith

theorem f24_card_nonneg (Z : Type) [Fintype Z] : 0 ≤ Real.logb 2 (Fintype.card Z) := by
  rcases Nat.eq_zero_or_pos (Fintype.card Z) with h | h
  · rw [h]; simp
  · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h)

/-- Fact 2.4 (11) for the canonical coordinates. -/
theorem f24_eleven (q P : PMF (Z × W)) (δ : ℝ) (hδ : tv q P ≤ δ) (hδ2 : δ ≤ 1 / 2) :
    |condEntropy q Prod.fst Prod.snd - condEntropy P Prod.fst Prod.snd| ≤
      δ * Real.logb 2 (Fintype.card Z) + WildeQIT.binaryEntropy δ := by
  have ht0 := tv_nonneg q P
  have hδ0 : 0 ≤ δ := ht0.trans hδ
  have hL := f24_card_nonneg Z
  have hmono : tv q P * Real.logb 2 (Fintype.card Z) + WildeQIT.binaryEntropy (tv q P) ≤
      δ * Real.logb 2 (Fintype.card Z) + WildeQIT.binaryEntropy δ := by
    have := binaryEntropy_monotoneOn ⟨ht0, hδ.trans hδ2⟩ ⟨hδ0, hδ2⟩ hδ
    nlinarith
  refine le_trans ?_ hmono
  rcases ht0.eq_or_lt with h0 | hpos
  · -- q = P
    have hqP : q = P := by
      apply div_pmf_ext; intro ω
      have hs : ∑ z, |(q z).toReal - (P z).toReal| = 0 := by
        have := h0.symm; rw [div_tv_def] at this; linarith
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => abs_nonneg _)).1 hs ω
        (Finset.mem_univ _)
      linarith [abs_eq_zero.1 this]
    rw [← h0, zero_mul, zero_add]
    rw [hqP, sub_self, abs_zero]
    exact binaryEntropy_nonneg le_rfl (by norm_num)
  · have ht1 : tv q P < 1 := by linarith
    obtain ⟨ρ, q', P', hq, hP⟩ := tv_decomposition q P hpos ht1
    obtain ⟨hq1, hq2⟩ := f24_mix (tv q P) hpos ht1 ρ q' q hq
    obtain ⟨hP1, hP2⟩ := f24_mix (tv q P) hpos ht1 ρ P' P hP
    have a1 := condEntropy_nonneg q' Prod.fst Prod.snd
    have a2 := condEntropy_nonneg P' Prod.fst Prod.snd
    have b1 := condEntropy_le_logb_card q' Prod.fst Prod.snd
    have b2 := condEntropy_le_logb_card P' Prod.fst Prod.snd
    rw [abs_sub_le_iff]
    constructor <;> nlinarith

/-- Fact 2.4 (11) for arbitrary variables on a finite law. -/
theorem f24_eleven_gen {Ω : Type} [Fintype Ω] (q P : PMF Ω) (f : Ω → Z) (w : Ω → W) (δ : ℝ)
    (hδ : tv q P ≤ δ) (hδ2 : δ ≤ 1 / 2) :
    |condEntropy q f w - condEntropy P f w| ≤
      δ * Real.logb 2 (Fintype.card Z) + WildeQIT.binaryEntropy δ := by
  have h := f24_eleven (q.map fun a => (f a, w a)) (P.map fun a => (f a, w a)) δ
    ((tv_map_le q P _).trans hδ) hδ2
  rw [condEntropy_map, condEntropy_map] at h
  exact h

end F24

end CommThresholdPR.StrongConverse

open CommThresholdPR.StrongConverse
open scoped BigOperators


theorem solution :
    (∀ {Z W : Type} [Fintype Z] [Fintype W] (q P : PMF (Z × W)) (δ : ℝ),
      tv q P ≤ δ → δ ≤ 1 / 2 →
      |condEntropy q Prod.fst Prod.snd - condEntropy P Prod.fst Prod.snd| ≤
        δ * Real.logb 2 (Fintype.card Z) + WildeQIT.binaryEntropy δ) ∧
    (∀ {X Y H : Type} [Fintype X] [Fintype Y] [Fintype H]
      (q P : PMF (X × Y × H)) (δ : ℝ), tv q P ≤ δ → δ ≤ 1 / 2 →
      |(cmi q Prod.fst (fun z => z.2.2) (fun z => z.2.1) +
          cmi q (fun z => z.2.1) (fun z => z.2.2) Prod.fst) -
        (cmi P Prod.fst (fun z => z.2.2) (fun z => z.2.1) +
          cmi P (fun z => z.2.1) (fun z => z.2.2) Prod.fst)| ≤
        2 * logInput X Y * δ + 4 * WildeQIT.binaryEntropy δ) := by
  refine ⟨fun q P δ h1 h2 => f24_eleven q P δ h1 h2, ?_⟩
  intro X Y H _ _ _ q P δ hδ hδ2
  have t1 := f24_eleven_gen q P Prod.fst (fun z => z.2.1) δ hδ hδ2
  have t2 := f24_eleven_gen q P Prod.fst (fun z => (z.2.1, z.2.2)) δ hδ hδ2
  have t3 := f24_eleven_gen q P (fun z => z.2.1) Prod.fst δ hδ hδ2
  have t4 := f24_eleven_gen q P (fun z => z.2.1) (fun z => (z.1, z.2.2)) δ hδ hδ2
  have hX : 0 < (Fintype.card X : ℝ) := by
    obtain ⟨z, _⟩ := q.support_nonempty
    have : Nonempty X := ⟨z.1⟩
    exact_mod_cast Fintype.card_pos
  have hY : 0 < (Fintype.card Y : ℝ) := by
    obtain ⟨z, _⟩ := q.support_nonempty
    have : Nonempty Y := ⟨z.2.1⟩
    exact_mod_cast Fintype.card_pos
  have hLin : logInput X Y = Real.logb 2 (Fintype.card X) + Real.logb 2 (Fintype.card Y) := by
    unfold logInput; rw [Nat.cast_mul, Real.logb_mul hX.ne' hY.ne']
  rw [hLin]
  unfold cmi
  rw [abs_le] at t1 t2 t3 t4 ⊢
  constructor <;> nlinarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2]

