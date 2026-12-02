-- Prove2me | solution 1 for RieszMF.Global.remark_5_10
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:56:12.496663+00:00
-- url     : https://prove2.me/submissions/4cb53bd7-19d3-434d-b9da-e6c730bb4721
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_bb.hex_56.Def_RieszMF_Global_Setting
import Theorems.hex_f6.hex_e1.Thm_RieszMF_Global_remark_5_11

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace R510

open RieszMF.Global

lemma gam_lam {d : ℕ} {s : ℝ} {p : ℝ≥0∞} (hd : 3 ≤ d) (hs0 : 0 ≤ s) (hs : s ≤ (d:ℝ) - 2)
    (hp : ENNReal.ofReal ((d : ℝ) / (s + 2)) < p) :
    0 < lam d s p ∧ (d:ℝ) * gam d s p = lam d s p + s := by
  have hd3 : (3:ℝ) ≤ d := by exact_mod_cast hd
  unfold lam gam
  by_cases htop : p = ⊤
  · simp only [htop, if_true]
    constructor
    · apply div_pos <;> linarith
    · field_simp; ring
  · simp only [htop, if_false]
    have h1 : (d:ℝ) / (s + 2) < p.toReal :=
      (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) htop).1 hp
    have h2 : 1 ≤ (d:ℝ) / (s + 2) := by rw [le_div_iff₀ (by linarith)]; linarith
    set P := p.toReal with hP
    have hP1 : 1 < P := lt_of_le_of_lt h2 h1
    have hDn : 0 < (d:ℝ) * P + 2 * P - d := by nlinarith
    constructor
    · apply div_pos _ hDn
      apply mul_pos (by linarith) (by linarith)
    · rw [mul_div_assoc', div_add' _ _ _ hDn.ne', div_eq_div_iff hDn.ne' hDn.ne']
      ring

lemma supNorm_pos {d : ℕ} {μ : RieszMF.Linear.E d → ℝ} (hμ : IsProbDensity μ) :
    0 < supNorm μ := by
  rcases (ENNReal.toReal_nonneg (a := eLpNorm μ ⊤ volume)).lt_or_eq with h | h
  · exact h
  · exfalso
    have h0 : eLpNorm μ ⊤ volume = 0 := by
      rcases (ENNReal.toReal_eq_zero_iff _).1 h.symm with h' | h'
      · exact h'
      · exact absurd h' hμ.1.eLpNorm_lt_top.ne
    have hae : μ =ᵐ[volume] 0 := (eLpNorm_eq_zero_iff hμ.1.aestronglyMeasurable (by simp)).1 h0
    have : ∫ x, μ x = 0 := by rw [integral_congr_ae hae]; simp
    rw [hμ.2.2.2] at this
    exact one_ne_zero this

lemma etaMax_eq (d : ℕ) (p : ℝ≥0∞) (L : ℝ) : etaMax d p L = etaMax d p 1 * L ^ (-(1 / (d:ℝ))) := by
  unfold etaMax; simp

lemma etaMax_one_pos (d : ℕ) (p : ℝ≥0∞) : 0 < etaMax d p 1 := by
  unfold etaMax; positivity


section Bounds
variable {L N lam gam s c dd : ℝ} (hL : 0 < L) (hN : 1 ≤ N) (hlam : 0 < lam) (hs : 0 ≤ s)
  (hdd : 0 < dd) (hdγ : dd * gam = lam + s) (hc : 0 < c)
include hL hN hlam hs hdd hdγ hc

lemma gam_ratio : gam * s / (lam + s) = s / dd ∧ gam - gam * lam / (lam + s) = s / dd := by
  have h1 : gam = (lam + s) / dd := by field_simp; linarith
  have hls : 0 < lam + s := by linarith
  constructor
  · rw [h1]; field_simp
  · rw [h1]; field_simp; ring

lemma bound_B1 :
    (min ((L ^ gam * N) ^ (-(1 / (lam + s)))) (c * L ^ (-(1 / dd)) / 2)) ^ (-s) / N ≤
      (1 + (c / 2) ^ (-s)) * L ^ (s / dd) * N ^ (-(lam / (lam + s))) := by
  have hN0 : 0 < N := by linarith
  have hls : 0 < lam + s := by linarith
  have hLg : 0 < L ^ gam * N := mul_pos (Real.rpow_pos_of_pos hL _) hN0
  have hX : 0 ≤ L ^ (s / dd) * N ^ (-(lam / (lam + s))) := by positivity
  have hNe : N ^ (-(1:ℝ)) ≤ N ^ (-(lam / (lam + s))) := by
    apply Real.rpow_le_rpow_of_exponent_le hN
    have : lam / (lam + s) ≤ 1 := by rw [div_le_one hls]; linarith
    linarith
  rcases min_cases ((L ^ gam * N) ^ (-(1 / (lam + s)))) (c * L ^ (-(1 / dd)) / 2) with ⟨hm, -⟩ | ⟨hm, -⟩
  · rw [hm, ← Real.rpow_mul hLg.le, Real.mul_rpow (Real.rpow_nonneg hL.le _) hN0.le,
      ← Real.rpow_mul hL.le]
    have e1 : gam * (-(1 / (lam + s)) * -s) = s / dd := by
      rw [← (gam_ratio hL hN hlam hs hdd hdγ hc).1]; ring
    rw [e1, mul_div_assoc]
    have e2 : N ^ (-(1 / (lam + s)) * -s) / N = N ^ (-(lam / (lam + s))) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hN0]; congr 1; field_simp; ring
    rw [e2]
    have : 0 ≤ (c / 2) ^ (-s) * (L ^ (s / dd) * N ^ (-(lam / (lam + s)))) := by positivity
    nlinarith
  · rw [hm]
    have e1 : (c * L ^ (-(1 / dd)) / 2) ^ (-s) = (c / 2) ^ (-s) * L ^ (s / dd) := by
      rw [show c * L ^ (-(1 / dd)) / 2 = (c / 2) * L ^ (-(1 / dd)) by ring,
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hL.le _), ← Real.rpow_mul hL.le]
      congr 2; ring
    rw [e1, div_eq_mul_inv, ← Real.rpow_neg_one]
    have : (c / 2) ^ (-s) * L ^ (s / dd) * N ^ (-(1:ℝ)) ≤
        (c / 2) ^ (-s) * L ^ (s / dd) * N ^ (-(lam / (lam + s))) := by
      apply mul_le_mul_of_nonneg_left hNe; positivity
    nlinarith

lemma bound_B2 :
    L ^ gam * (min ((L ^ gam * N) ^ (-(1 / (lam + s)))) (c * L ^ (-(1 / dd)) / 2)) ^ lam ≤
      L ^ (s / dd) * N ^ (-(lam / (lam + s))) := by
  have hN0 : 0 < N := by linarith
  have hls : 0 < lam + s := by linarith
  have hLg : 0 < L ^ gam * N := mul_pos (Real.rpow_pos_of_pos hL _) hN0
  have hmin_pos : 0 < min ((L ^ gam * N) ^ (-(1 / (lam + s)))) (c * L ^ (-(1 / dd)) / 2) :=
    lt_min (Real.rpow_pos_of_pos hLg _) (by positivity)
  calc L ^ gam * (min ((L ^ gam * N) ^ (-(1 / (lam + s)))) (c * L ^ (-(1 / dd)) / 2)) ^ lam
      ≤ L ^ gam * ((L ^ gam * N) ^ (-(1 / (lam + s)))) ^ lam := by
        gcongr
        exact min_le_left _ _
    _ = L ^ (s / dd) * N ^ (-(lam / (lam + s))) := by
        rw [← Real.rpow_mul hLg.le, Real.mul_rpow (Real.rpow_nonneg hL.le _) hN0.le,
          ← Real.rpow_mul hL.le, ← mul_assoc, ← Real.rpow_add hL]
        congr 2
        · rw [← (gam_ratio hL hN hlam hs hdd hdγ hc).2]; ring
        · ring

lemma bound_B3 :
    |Real.log (min ((L ^ gam * N) ^ (-(1 / (lam + s)))) (c * L ^ (-(1 / dd)) / 2))| ≤
      |Real.log (c / 2)| + (gam / lam + 1 / dd) * |Real.log L| + (1 / lam) * Real.log N := by
  have hN0 : 0 < N := by linarith
  have hls : 0 < lam + s := by linarith
  have hLg : 0 < L ^ gam * N := mul_pos (Real.rpow_pos_of_pos hL _) hN0
  have hgam : 0 ≤ gam := by
    have : gam = (lam + s) / dd := by field_simp; linarith
    rw [this]; positivity
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN
  have hb : |Real.log ((L ^ gam * N) ^ (-(1 / (lam + s))))| ≤
      (gam / lam) * |Real.log L| + (1 / lam) * Real.log N := by
    rw [Real.log_rpow hLg, Real.log_mul (Real.rpow_pos_of_pos hL _).ne' hN0.ne',
      Real.log_rpow hL, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / (lam + s))]
    have h1 : |gam * Real.log L + Real.log N| ≤ gam * |Real.log L| + Real.log N := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hgam, abs_of_nonneg hlogN]
    have h2 : 1 / (lam + s) ≤ 1 / lam := one_div_le_one_div_of_le hlam (by linarith)
    calc 1 / (lam + s) * |gam * Real.log L + Real.log N|
        ≤ 1 / lam * (gam * |Real.log L| + Real.log N) := by
          apply mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
      _ = _ := by field_simp
  have hm : |Real.log (c * L ^ (-(1 / dd)) / 2)| ≤ |Real.log (c / 2)| + (1 / dd) * |Real.log L| := by
    rw [show c * L ^ (-(1 / dd)) / 2 = (c / 2) * L ^ (-(1 / dd)) by ring,
      Real.log_mul (by positivity) (Real.rpow_pos_of_pos hL _).ne', Real.log_rpow hL]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / dd)]
  have hpos : 0 ≤ |Real.log (c / 2)| + (1 / dd) * |Real.log L| := by positivity
  have hpos2 : 0 ≤ (gam / lam) * |Real.log L| + (1 / lam) * Real.log N := by positivity
  rcases min_cases ((L ^ gam * N) ^ (-(1 / (lam + s)))) (c * L ^ (-(1 / dd)) / 2) with ⟨h, -⟩ | ⟨h, -⟩
  · rw [h]; nlinarith
  · rw [h]; nlinarith

end Bounds

end R510

theorem solution :
    ∀ (d : ℕ) (s : ℝ), 3 ≤ d → 0 ≤ s → s ≤ (d : ℝ) - 2 →
    ∀ g : RieszMF.Linear.E d → ℝ, RieszMF.Linear.AssumpI g → RieszMF.Global.GloballySuperharmonic g →
      RieszMF.Linear.AssumpIV d s g → RieszMF.Linear.AssumpVI d s g →
    ∀ p : ℝ≥0∞, ENNReal.ofReal ((d : ℝ) / (s + 2)) < p →
    ∃ Cp : ℝ, 0 < Cp ∧
    ∀ N : ℕ, 0 < N →
    ∀ x : Fin N → RieszMF.Linear.E d, Pairwise (fun i j => x i ≠ x j) →
    ∀ μ : RieszMF.Linear.E d → ℝ, RieszMF.Global.IsProbDensity μ → (s = 0 → RieszMF.Linear.LogMoment μ) →
      -Cp * RieszMF.Global.supNorm μ ^ (s / d) *
          (N : ℝ) ^ (-(RieszMF.Global.lam d s p / (RieszMF.Global.lam d s p + s))) *
          (1 + (|Real.log (RieszMF.Global.supNorm μ)| + Real.log N) * (if s = 0 then 1 else 0)) ≤
        RieszMF.Linear.modEnergy N g x μ := by
  intro d s hd hs0 hs g hI hsh hIV hVI p hp
  obtain ⟨C1, C2, gh, hC1, hC2, hb, hft⟩ := hVI
  have hhat : ∃ hhat : RieszMF.Linear.E d → ℝ, (∀ ξ : RieszMF.Linear.E d, ξ ≠ 0 → 0 ≤ hhat ξ) ∧
      RieszMF.Linear.FTOffZero g hhat :=
    ⟨gh, fun ξ hξ => le_trans (by positivity) (hb ξ hξ).1, hft⟩
  obtain ⟨C, hC, H⟩ := RieszMF.Global.remark_5_11 d s hd hs0 hs g hI hsh hIV hhat
  obtain ⟨Cp, hCp, H2⟩ := H p hp
  obtain ⟨hlam, hdγ⟩ := R510.gam_lam hd hs0 hs hp
  set lam := RieszMF.Global.lam d s p with hlamdef
  set gam := RieszMF.Global.gam d s p with hgamdef
  set c := RieszMF.Global.etaMax d p 1 with hcdef
  have hc : 0 < c := R510.etaMax_one_pos d p
  have hd3 : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0:ℝ) < d := by linarith
  set A0 := |Real.log (c / 2)|
  set A1 := gam / lam + 1 / (d:ℝ)
  set A2 := 1 / lam
  have hgam : 0 ≤ gam := by
    have : gam = (lam + s) / d := by field_simp; linarith
    rw [this]; positivity
  have hA1 : 0 ≤ A1 := by positivity
  have hA2 : 0 ≤ A2 := by positivity
  have hA0 : 0 ≤ A0 := abs_nonneg _
  refine ⟨(C + Cp) * (2 + A0 + A1 + A2) + C * (1 + (c / 2) ^ (-s)) + Cp, by positivity, ?_⟩
  intro N hN x hx μ hμ hlog
  set L := RieszMF.Global.supNorm μ with hLdef
  have hL : 0 < L := R510.supNorm_pos hμ
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0:ℝ) < N := by linarith
  set η := min ((L ^ gam * N) ^ (-(1 / (lam + s)))) (c * L ^ (-(1 / (d:ℝ))) / 2) with hηdef
  have hLg : 0 < L ^ gam * N := mul_pos (Real.rpow_pos_of_pos hL _) hN0
  have hηpos : 0 < η := lt_min (Real.rpow_pos_of_pos hLg _) (by positivity)
  have hηlt : η < RieszMF.Global.etaMax d p L := by
    rw [R510.etaMax_eq, ← hcdef]
    have : 0 < c * L ^ (-(1 / (d:ℝ))) := by positivity
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have key := H2 N hN x hx μ hμ hlog (fun _ => η) (fun _ => ⟨hηpos, hηlt⟩)
  have hgap : 0 ≤ RieszMF.Global.smearGap N g x (fun _ => η) := by
    unfold RieszMF.Global.smearGap
    apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => le_max_right _ _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at key
  set δ : ℝ := if s = 0 then 1 else 0 with hδ
  have e1 : (N:ℝ) * (C * η ^ (-s) * (1 + |Real.log η| * δ) / (N:ℝ) ^ 2) =
      C * (η ^ (-s) / N) * (1 + |Real.log η| * δ) := by field_simp
  have e2 : Cp * L ^ gam / N * (N * (η ^ lam * (1 + (|Real.log η| + |Real.log L|) * δ))) =
      Cp * (L ^ gam * η ^ lam) * (1 + (|Real.log η| + |Real.log L|) * δ) := by field_simp
  rw [e1, e2] at key
  have B1 := R510.bound_B1 hL hN1 hlam hs0 hdpos hdγ hc
  have B2 := R510.bound_B2 hL hN1 hlam hs0 hdpos hdγ hc
  have B3 := R510.bound_B3 hL hN1 hlam hs0 hdpos hdγ hc
  rw [← hηdef] at B1 B2 B3
  set X := L ^ (s / (d:ℝ)) * (N:ℝ) ^ (-(lam / (lam + s))) with hX
  have hX0 : 0 ≤ X := by positivity
  set K := (C + Cp) * (2 + A0 + A1 + A2) + C * (1 + (c / 2) ^ (-s)) + Cp with hK
  have hgap' := hgap.trans key
  by_cases hs00 : s = 0
  · -- logarithmic case
    have hδ1 : δ = 1 := by rw [hδ, if_pos hs00]
    rw [hδ1] at hgap' ⊢
    have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN1
    set Y := 1 + |Real.log L| + Real.log N with hY
    have hη0 : η ^ (-s) / N = X := by
      rw [hX, hs00]
      simp only [neg_zero, Real.rpow_zero, zero_div, add_zero, one_mul]
      rw [div_self hlam.ne', Real.rpow_neg_one, one_div]
    have hlL : 0 ≤ |Real.log L| := abs_nonneg _
    have hY1 : 1 ≤ Y := by rw [hY]; linarith
    have hLY : |Real.log L| ≤ Y := by rw [hY]; linarith
    have hNY : Real.log N ≤ Y := by rw [hY]; linarith
    have hlη : |Real.log η| ≤ (A0 + A1 + A2) * Y := by
      have h1 : A1 * |Real.log L| ≤ A1 * Y := mul_le_mul_of_nonneg_left hLY hA1
      have h2 : A2 * Real.log N ≤ A2 * Y := mul_le_mul_of_nonneg_left hNY hA2
      have h3 : A0 ≤ A0 * Y := le_mul_of_one_le_right hA0 hY1
      linarith [B3]
    have T1 : C * (η ^ (-s) / N) * (1 + |Real.log η| * 1) ≤ C * X * ((1 + A0 + A1 + A2) * Y) := by
      rw [hη0, mul_one]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    have T2 : Cp * (L ^ gam * η ^ lam) * (1 + (|Real.log η| + |Real.log L|) * 1) ≤
        Cp * X * ((2 + A0 + A1 + A2) * Y) := by
      rw [mul_one, mul_assoc, mul_assoc Cp X]
      apply mul_le_mul_of_nonneg_left _ hCp.le
      apply mul_le_mul B2 (by linarith) (by positivity) hX0
    have hgoal : -K * L ^ (s / d) * (N:ℝ) ^ (-(lam / (lam + s))) *
        (1 + (|Real.log L| + Real.log N) * 1) = -(K * X * Y) := by
      rw [hX, hY]; ring
    rw [hgoal]
    have hsplit : K * X * Y = C * X * ((1 + A0 + A1 + A2) * Y) + Cp * X * ((2 + A0 + A1 + A2) * Y)
        + (C * X * Y + (C * (1 + (c / 2) ^ (-s)) + Cp) * X * Y) := by rw [hK]; ring
    have hextra : 0 ≤ C * X * Y + (C * (1 + (c / 2) ^ (-s)) + Cp) * X * Y := by positivity
    linarith
  · -- s > 0
    have hδ0 : δ = 0 := by rw [hδ, if_neg hs00]
    rw [hδ0] at hgap' ⊢
    simp only [mul_zero, add_zero, mul_one] at hgap' ⊢
    have T1 : C * (η ^ (-s) / N) ≤ C * ((1 + (c / 2) ^ (-s)) * X) := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      rw [hX, ← mul_assoc]; exact B1
    have T2 : Cp * (L ^ gam * η ^ lam) ≤ Cp * X := mul_le_mul_of_nonneg_left B2 hCp.le
    have hgoal : -K * L ^ (s / d) * (N:ℝ) ^ (-(lam / (lam + s))) = -(K * X) := by
      rw [hX]; ring
    rw [hgoal]
    have hsplit : K * X = C * ((1 + (c / 2) ^ (-s)) * X) + Cp * X
        + (C + Cp) * (2 + A0 + A1 + A2) * X := by rw [hK]; ring
    have hextra : 0 ≤ (C + Cp) * (2 + A0 + A1 + A2) * X := by positivity
    linarith
