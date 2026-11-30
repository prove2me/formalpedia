-- Prove2me | solution 1 for IOM.fundamental_lemma
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-27T20:55:10.347829+00:00
-- url     : https://prove2.me/submissions/3b1a4ff3-e54d-4f6d-b9b5-ea2184708aa4

import Definitions.hex_98.hex_24.Def_IOM_GCM

namespace IOM.FL

open OracleAdv

variable {Q R S : Type}

theorem support_bad (bad : S → Bool) (O : S → Q → PMF (R × S))
    (hG : ∀ s x r s', bad s = true → (r, s') ∈ (O s x).support → bad s' = true)
    (A : OracleAdv Q R) :
    ∀ s, bad s = true → ∀ z ∈ (A.runState O s).support, bad z.2 = true := by
  induction A with
  | ret b =>
    intro s hs z hz
    simp only [runState, PMF.support_pure, Set.mem_singleton_iff] at hz
    subst hz; exact hs
  | query x k ih =>
    intro s hs z hz
    simp only [runState, PMF.mem_support_bind_iff] at hz
    obtain ⟨rs, hrs, hz⟩ := hz
    exact ih rs.1 rs.2 (hG s x rs.1 rs.2 hs hrs) z hz
  | sample p k ih =>
    intro s hs z hz
    simp only [runState, PMF.mem_support_bind_iff] at hz
    obtain ⟨i, -, hz⟩ := hz
    exact ih i s hs z hz

theorem apply_eq_zero_of_bad (bad : S → Bool) (O : S → Q → PMF (R × S))
    (hG : ∀ s x r s', bad s = true → (r, s') ∈ (O s x).support → bad s' = true)
    (A : OracleAdv Q R) (s : S) (hs : bad s = true) (z : Bool × S) (hz : bad z.2 = false) :
    A.runState O s z = 0 := by
  rw [PMF.apply_eq_zero_iff]
  intro hmem
  have := support_bad bad O hG A s hs z hmem
  rw [hz] at this; exact Bool.false_ne_true this

theorem agree (bad : S → Bool) (OG OH : S → Q → PMF (R × S))
    (hO : ∀ s x r s', bad s = false → bad s' = false → OG s x (r, s') = OH s x (r, s'))
    (hG : ∀ s x r s', bad s = true → (r, s') ∈ (OG s x).support → bad s' = true)
    (hH : ∀ s x r s', bad s = true → (r, s') ∈ (OH s x).support → bad s' = true)
    (A : OracleAdv Q R) :
    ∀ s, bad s = false → ∀ z, bad z.2 = false → A.runState OG s z = A.runState OH s z := by
  induction A with
  | ret b => intro s _ z _; rfl
  | query x k ih =>
    intro s hs z hz
    simp only [runState, PMF.bind_apply]
    refine tsum_congr fun rs => ?_
    rcases hb : bad rs.2 with _ | _
    · rw [show OG s x rs = OH s x rs from hO s x rs.1 rs.2 hs hb, ih rs.1 rs.2 hb z hz]
    · rw [apply_eq_zero_of_bad bad OG hG _ _ hb z hz, apply_eq_zero_of_bad bad OH hH _ _ hb z hz,
        mul_zero, mul_zero]
  | sample p k ih =>
    intro s hs z hz
    simp only [runState, PMF.bind_apply]
    exact tsum_congr fun i => by rw [ih i s hs z hz]

theorem main (bad : S → Bool) (μG μH : PMF S)
    (OG OH : S → Q → PMF (R × S))
    (hμ : ∀ s, bad s = false → μG s = μH s)
    (hO : ∀ s x r s', bad s = false → bad s' = false → OG s x (r, s') = OH s x (r, s'))
    (hG : ∀ s x r s', bad s = true → (r, s') ∈ (OG s x).support → bad s' = true)
    (hH : ∀ s x r s', bad s = true → (r, s') ∈ (OH s x).support → bad s' = true)
    (A : OracleAdv Q R) :
    prOne ((μG.bind fun s => A.runState OG s).map Prod.fst) -
        prOne ((μH.bind fun s => A.runState OH s).map Prod.fst) ≤
      ((μG.bind fun s => A.runState OG s).toOuterMeasure {z | bad z.2 = true}).toReal ∧
    (μG.bind fun s => A.runState OG s).toOuterMeasure {z | bad z.2 = true} =
      (μH.bind fun s => A.runState OH s).toOuterMeasure {z | bad z.2 = true} := by
  set PG := μG.bind fun s => A.runState OG s
  set PH := μH.bind fun s => A.runState OH s
  -- good outcomes have equal probability
  have hgood : ∀ z : Bool × S, bad z.2 = false → PG z = PH z := by
    intro z hz
    simp only [PG, PH, PMF.bind_apply]
    refine tsum_congr fun s => ?_
    rcases hb : bad s with _ | _
    · rw [hμ s hb, agree bad OG OH hO hG hH A s hb z hz]
    · rw [apply_eq_zero_of_bad bad OG hG A s hb z hz, apply_eq_zero_of_bad bad OH hH A s hb z hz,
        mul_zero, mul_zero]
  have split : ∀ P : PMF (Bool × S),
      P.toOuterMeasure {z | bad z.2 = true} + (∑' z, if bad z.2 = false then P z else 0) = 1 := by
    intro P
    rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_add, ← P.tsum_coe]
    refine tsum_congr fun z => ?_
    rcases hb : bad z.2 with _ | _ <;> simp [Set.indicator, hb]
  have gsum : (∑' z, if bad z.2 = false then PG z else 0) =
      (∑' z, if bad z.2 = false then PH z else 0) :=
    tsum_congr fun z => by split_ifs with h; exacts [hgood z h, rfl]
  have hfin : (∑' z, if bad z.2 = false then PH z else 0) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    rw [← split PH]; exact le_add_self
  have hbadeq : PG.toOuterMeasure {z | bad z.2 = true} = PH.toOuterMeasure {z | bad z.2 = true} := by
    have h1 := split PG
    have h2 := split PH
    rw [gsum] at h1
    rw [← h2] at h1
    exact (ENNReal.add_left_inj hfin).1 h1
  refine ⟨?_, hbadeq⟩
  -- the inequality
  have hle : (PG.map Prod.fst) true ≤
      (PH.map Prod.fst) true + PG.toOuterMeasure {z | bad z.2 = true} := by
    rw [PMF.map_apply, PMF.map_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun z => ?_
    obtain ⟨b, t⟩ := z
    rcases hb : bad t with _ | _ <;> rcases b with _ | _
    · simp [Set.indicator, hb]
    · simp [Set.indicator, hb, hgood (true, t) hb]
    · simp [Set.indicator, hb]
    · simp [Set.indicator, hb]
  have fin1 : (PH.map Prod.fst) true ≠ ⊤ := PMF.apply_ne_top _ _
  have fin2 : PG.toOuterMeasure {z | bad z.2 = true} ≠ ⊤ :=
    by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    rw [← split PG]; exact le_self_add
  unfold prOne
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin1, fin2⟩) hle
  rw [ENNReal.toReal_add fin1 fin2] at this
  linarith

end IOM.FL

open IOM in
theorem solution {Q R S : Type} (bad : S → Bool) (μG μH : PMF S)
    (OG OH : S → Q → PMF (R × S))
    (hμ : ∀ s, bad s = false → μG s = μH s)
    (hO : ∀ s x r s', bad s = false → bad s' = false → OG s x (r, s') = OH s x (r, s'))
    (hG : ∀ s x r s', bad s = true → (r, s') ∈ (OG s x).support → bad s' = true)
    (hH : ∀ s x r s', bad s = true → (r, s') ∈ (OH s x).support → bad s' = true)
    (A : OracleAdv Q R) :
    prOne ((μG.bind fun s => A.runState OG s).map Prod.fst) -
        prOne ((μH.bind fun s => A.runState OH s).map Prod.fst) ≤
      ((μG.bind fun s => A.runState OG s).toOuterMeasure {z | bad z.2 = true}).toReal ∧
    (μG.bind fun s => A.runState OG s).toOuterMeasure {z | bad z.2 = true} =
      (μH.bind fun s => A.runState OH s).toOuterMeasure {z | bad z.2 = true} :=
  IOM.FL.main bad μG μH OG OH hμ hO hG hH A
