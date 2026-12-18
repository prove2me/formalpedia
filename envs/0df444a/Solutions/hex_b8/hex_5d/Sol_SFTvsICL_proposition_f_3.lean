-- Prove2me | solution 1 for SFTvsICL.proposition_f_3
-- status  : ACCEPTED   (disprove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:47:36.743374+00:00
-- url     : https://prove2.me/submissions/00e43efd-782c-4238-9ddc-bb241ff4d977

import Mathlib
import Theorems.hex_11.hex_89.Thm_SFTvsICL_proposition_f_2
import Theorems.hex_17.hex_f7.Thm_SFTvsICL_theorem_d_4

open SFTvsICL Set
open scoped NNReal

private def exampleType : UserType := UserType.mk' 1 0 0 1 1 1 9

private lemma feasibleEx {s : ℝ} (hs : 0 < s) : IsFeasibleType (exampleType.setSigt s) := by
  change (0:ℝ) < 1 ∧ 0 ≤ (0:ℝ) ∧ (0:ℝ) ≤ 1 ∧ 0 ≤ (0:ℝ) ∧ 0 < s ∧
    (0:ℝ) < 1 ∧ (0:ℝ) < 1 ∧ (0:ℝ) < 9
  exact ⟨by norm_num,le_rfl,by norm_num,le_rfl,hs,by norm_num,by norm_num,by norm_num⟩

private lemma sepEx {s H : ℝ} (hs : 0 < s) (hH : 0 < H) :
    IsSepRoot (exampleType.setSigt s) (1/512) (1/256) H ↔ H = 2592 / s^2 := by
  have h := (proposition_f_2 _ (feasibleEx hs) (1/512) (1/256) 1 (by norm_num) (by norm_num)
    (by norm_num)).2.2.2 H hH
  rw [h]
  norm_num [exampleType, UserType.setSigt, UserType.mk', UserType.r, UserType.d, UserType.sigt,
    UserType.tau]
  field_simp
  constructor <;> intro h' <;> linarith

private lemma eqEx {s q : ℝ} (hs : s ∈ Ioo (0:ℝ) 30) (hq : q ∈ Ioo (0:ℝ) 1) :
    ∃ π R, (twoGame (exampleType.setSigt s) (exampleType.setSigt 30) q (1/512) (1/256) 1).IsEquilibrium π R := by
  have hs0 := hs.1
  have hv : (72:ℝ)/25 < 2592 / s^2 := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [hs.2]
  have h1 := (sepEx hs.1 (by positivity : 0 < 2592 / s^2)).mpr rfl
  have h2 := (sepEx (by norm_num : (0:ℝ) < 30) (by norm_num : (0:ℝ) < 72/25)).mpr (by norm_num)
  obtain ⟨a,b,c,d,e⟩ := (theorem_d_4 _ _ (feasibleEx hs0) (feasibleEx (by norm_num : (0:ℝ) < 30))
    q (1/512) (1/256) 1 hq.1 hq.2 (by norm_num) (by norm_num) (by norm_num) _ _ h1 h2).1 hv
  let t := exampleType.setSigt s
  let u := exampleType.setSigt 30
  rcases lt_or_ge (eFun t u q (1/256) (72/25) ^ 2 + 1) (72/25) with ha|ha
  · obtain ⟨_,_,he⟩ := a ha
    exact he.1
  rcases le_or_gt (fFun t u q (1/512) (1/256) (72/25) ^ 2 + 1) (72/25) with hb|hb
  · exact (b ⟨hb,ha⟩).1
  rcases lt_or_ge (fFun t u q (1/512) (1/256) (2592/s^2) ^ 2 + 1) (2592/s^2) with hc|hc
  · obtain ⟨_,_,he⟩ := c ⟨hb,hc⟩
    exact he.1
  rcases le_or_gt (gFun t u q (1/512) (2592/s^2) ^ 2 + 1) (2592/s^2) with hd|hd
  · exact (d ⟨hd,hc⟩).1
  obtain ⟨_,_,he⟩ := e hd
  exact he.1

private lemma policyEx : ∃ Rf : ℝ → ℝ → ℝ,
    ∀ s ∈ Ioo (0:ℝ) 30, ∀ q ∈ Ioo (0:ℝ) 1, ∃ π R,
      (twoGame (exampleType.setSigt s) (exampleType.setSigt 30) q (1/512) (1/256) 1).IsEquilibrium π R ∧
        (R:ℝ) = Rf s q := by
  classical
  have h (s q : ℝ) : ∃ r : ℝ, s ∈ Ioo (0:ℝ) 30 → q ∈ Ioo (0:ℝ) 1 → ∃ π R,
      (twoGame (exampleType.setSigt s) (exampleType.setSigt 30) q (1/512) (1/256) 1).IsEquilibrium π R ∧
        (R:ℝ) = r := by
    by_cases hs : s ∈ Ioo (0:ℝ) 30
    · by_cases hq : q ∈ Ioo (0:ℝ) 1
      · obtain ⟨π,R,he⟩ := eqEx hs hq
        exact ⟨R,fun _ _ => ⟨π,R,he,rfl⟩⟩
      · exact ⟨0,fun _ h' => (hq h').elim⟩
    · exact ⟨0,fun h' => (hs h').elim⟩
  choose Rf hRf using h
  exact ⟨Rf,fun s hs q hq => hRf s q hs hq⟩

theorem solution : ¬ (∀ (t : UserType) (_ : 0 < t.d) (_ : 0 ≤ t.r) (_ : t.r < t.d)
    (_ : 0 ≤ t.sigbar) (_ : 0 < t.m) (_ : 0 < t.piv) (_ : 0 < t.tau) (RI RS p : ℝ)
    (_ : 0 < RI) (_ : RI < RS) (_ : 0 < p) (s1 s2 q : ℝ) (_ : 0 < s2) (_ : 0 < s1)
    (_ : s1 < s2) (_ : 0 < q) (_ : q < 1) (Rf : ℝ → ℝ → ℝ)
    (_ : ∀ s ∈ Ioo 0 s2, ∀ q' ∈ Ioo (0 : ℝ) 1, ∃ (π : ProbabilityTheory.Kernel (Fin 2) Action)
      (R : ℝ≥0), (twoGame (t.setSigt s) (t.setSigt s2) q' RI RS p).IsEquilibrium π R ∧
        (R : ℝ) = Rf s q'),
    let t1 := t.setSigt s1
    let t2 := t.setSigt s2
    let e := eFun t1 t2 q RS
    let f := fFun t1 t2 q RI RS
    ((HasDerivAt (fun s => Rf s q) 0 s1 ∧ HasDerivAt (fun q' => Rf s1 q') 0 q) ↔
      ((∃ Hs, IsSepRoot t2 RI RS Hs ∧ f Hs < Real.sqrt (Hs - p) ∧ Real.sqrt (Hs - p) < e Hs) ∨
        (∃ Hs1, IsSepRoot t1 RI RS Hs1 ∧ max Hs1 (Hbar t1 RI) < p))) ∧
    (((t.d - t.r) * t.tau + t.r * t.zeta) ^ 2 / (24 * t.d * RS * p) ≤ s2 ^ 2 ∧
      s2 ^ 2 ≤ ((t.d - t.r) * t.tau + t.r * t.zeta) ^ 2 / (12 * t.d * RS * p) ∧
      s1 ≤ s2 / 2 ∧
      1 / ((t.d - t.r) * t.tau) * Real.sqrt (4 * t.d * t.r * RS / RI) ≤ 1 / t.zeta ∧
      max (84 * RS ^ ((3 : ℝ) / 2) * p ^ ((3 : ℝ) / 2)) (9 * p ^ ((3 : ℝ) / 2)) ≤
        (t.d - t.r) * t.tau ∧
      q ≤ min (1 / 2) (p / (2 * s1 * Real.sqrt (RS * t.d))) →
      ∃ Hs, IsSepRoot t2 RI RS Hs ∧ f Hs < Real.sqrt (Hs - p) ∧ Real.sqrt (Hs - p) < e Hs)) := by
  intro claim
  obtain ⟨Rf,hRf⟩ := policyEx
  have h := (claim exampleType (by change (0:ℝ) < 1; norm_num) (by exact le_rfl)
    (by change (0:ℝ) < 1; norm_num) (by exact le_rfl) (by change (0:ℝ) < 1; norm_num)
    (by change (0:ℝ) < 1; norm_num) (by change (0:ℝ) < 9; norm_num)
    (1/512) (1/256) 1 (by norm_num) (by norm_num) (by norm_num)
    2 30 (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) Rf hRf).2
  have hpow := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ) < 1/256) (by norm_num)
    (by norm_num : (1:ℝ) ≤ 3/2)
  rw [Real.rpow_one] at hpow
  have hsqrt : Real.sqrt ((1:ℝ)/256) = 1/16 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
  obtain ⟨H,hsep,_,hgt⟩ := h (by
    norm_num [exampleType, UserType.mk', UserType.r, UserType.d, UserType.sigt, UserType.zeta,
      UserType.tau,UserType.m,UserType.sigbar,UserType.piv,hsqrt,le_min_iff,max_le_iff])
  have hh := (sepEx (by norm_num : (0:ℝ) < 30) hsep.1).mp hsep
  norm_num at hh
  rw [hh] at hgt
  have ha : Real.sqrt ((2:ℝ)*2^2*1*(1/256)/(72/25)) = 5/48 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
  have hb : Real.sqrt ((2:ℝ)*30^2*1*(1/256)/(72/25)) = 25/16 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
  change Real.sqrt (72/25-1) < 1/2 * Real.sqrt (2*2^2*1*(1/256)/(72/25)) +
    (1-1/2)*Real.sqrt (2*30^2*1*(1/256)/(72/25)) at hgt
  rw [ha,hb] at hgt
  exact (not_lt.mpr ((Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num))) hgt
