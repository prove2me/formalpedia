-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_17_3_8_b
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T16:25:21.405281+00:00
-- url     : https://prove2.me/submissions/3a642852-afc8-42ab-a5fe-a8113b4c0f57

import Definitions.hex_a2.hex_5e.Def_RamanujanLostNotebook_PartI_ch17_ch17Degree
import Definitions.hex_51.hex_21.Def_RamanujanLostNotebook_PartI_ch17_ch17K
import Mathlib
import Definitions.hex_89.hex_78.Def_RNotes_PartI_Chapter05_ClassInvariantBridge

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_17_3_8_b`

Title: Degree-4 elliptic modular identity, component b.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 17, Entry 17.3.8, p. 386.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

namespace Entry1738bAux

open RNotes.PartI.Chapter05.ClassInvariantDefs
open RNotes.PartI.Chapter05.ThetaConstants
open RNotes.PartI.Chapter05.ClassInvariantBridge

noncomputable section

private lemma K_bridge (a : ℝ) (ha : 0 ≤ a) :
    ch17K a = completeEllipticK (Real.sqrt a) := by
  unfold ch17K completeEllipticK
  rw [Real.sq_sqrt ha]

private def nome (a : ℝ) : ℝ :=
  Real.exp (-Real.pi * (ch17K (1-a) / ch17K a))

private lemma uniform (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    0 < nome a ∧ nome a < 1 ∧
    Real.sqrt a = thetaModulus (nome a) ∧
    Real.sqrt (1-a) = thetaComplement (nome a) ∧
    ch17K a = Real.pi/2 * thetaThree (nome a)^2 := by
  have hk0 : 0 < Real.sqrt a := Real.sqrt_pos.2 ha0
  have hk1 : Real.sqrt a < 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt ha0.le ha1
  have hc : RNotes.PartI.Chapter05.ClassInvariantDefs.compl (Real.sqrt a) =
      Real.sqrt (1-a) := by
    unfold RNotes.PartI.Chapter05.ClassInvariantDefs.compl
    rw [Real.sq_sqrt ha0.le]
  have hn : ellipticNome (Real.sqrt a) = nome a := by
    unfold ellipticNome ratioNome nome
    rw [hc, ← K_bridge (1-a) (sub_nonneg.mpr ha1.le), ← K_bridge a ha0.le]
  have h := elliptic_nome_uniformization (Real.sqrt a) hk0 hk1
  dsimp only at h
  rw [hn] at h
  obtain ⟨hq0, hq1, hk, hkc, hK⟩ := h
  exact ⟨hq0, hq1, hk, hc.symm.trans hkc, (K_bridge a ha0.le).trans hK⟩

private lemma eq_of_sq (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x^2 = y^2) : x = y := by
  calc
    x = Real.sqrt (x^2) := (Real.sqrt_sq hx).symm
    _ = Real.sqrt (y^2) := congrArg Real.sqrt h
    _ = y := Real.sqrt_sq hy

private lemma fourth_root (x t : ℝ) (ht : 0 ≤ t) (h : Real.sqrt x = t^2)
    (hx : 0 ≤ x) : Real.rpow x (1/4:ℝ) = t := by
  have he : x = t^4 := by
    calc
      x = (Real.sqrt x)^2 := (Real.sq_sqrt hx).symm
      _ = (t^2)^2 := congrArg (fun s : ℝ => s^2) h
      _ = _ := by ring
  calc
    Real.rpow x (1/4:ℝ) = Real.rpow (t^4) (1/4:ℝ) :=
      congrArg (fun s : ℝ => Real.rpow s (1/4:ℝ)) he
    _ = t ^ (((4:ℕ):ℝ)*(1/4:ℝ)) :=
      (Real.rpow_natCast_mul ht 4 (1/4:ℝ)).symm
    _ = t ^ (1:ℝ) :=
      congrArg (fun s : ℝ => t^s) (by norm_num)
    _ = t := Real.rpow_one t

private lemma theta_difference (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    thetaThree q - thetaFour q = 2 * thetaTwo (q^4) := by
  have h20 : 0 < q^2 := pow_pos h0 2
  have h21 : q^2 < 1 := pow_lt_one₀ h0.le h1 (by decide)
  have h40 : 0 < q^4 := pow_pos h0 4
  have h41 : q^4 < 1 := pow_lt_one₀ h0.le h1 (by decide)
  obtain ⟨_, h3, h4⟩ := theta_constants_pos q h0 h1
  obtain ⟨_, _, h42⟩ := theta_constants_pos (q^2) h20 h21
  obtain ⟨h24, h34, _⟩ := theta_constants_pos (q^4) h40 h41
  obtain ⟨ha, hb, _⟩ := theta_duplication q h0 h1
  obtain ⟨hc, hd, he⟩ := theta_duplication (q^2) h20 h21
  rw [show (q^2)^2 = q^4 by ring] at hc hd he
  have hlt : thetaTwo (q^4) < thetaThree (q^4) := by
    by_contra! hn
    have hh : 0 ≤ (thetaTwo (q^4)-thetaThree (q^4)) *
        (thetaTwo (q^4)+thetaThree (q^4)) :=
      mul_nonneg (sub_nonneg.mpr hn) (add_pos h24 h34).le
    nlinarith only [hh, hd, pow_pos h42 2]
  have hplus : thetaThree q = thetaThree (q^4) + thetaTwo (q^4) := by
    apply eq_of_sq _ _ h3.le (add_pos h34 h24).le
    rw [ha, hc, he]
    ring
  have hminus : thetaFour q = thetaThree (q^4) - thetaTwo (q^4) := by
    apply eq_of_sq _ _ h4.le (sub_nonneg.mpr hlt.le)
    rw [hb, hc, he]
    ring
  rw [hplus, hminus]
  ring

theorem finish (a b : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) (hdegree : ch17Degree 4 a b) :
    (2 / Real.sqrt (ch17K a / ch17K b)) * Real.rpow b (1/4:ℝ) +
      Real.rpow (1-a) (1/4:ℝ) = 1 := by
  let q := nome a
  let r := nome b
  have hratio : ch17K (1-b) / ch17K b =
      4 * (ch17K (1-a) / ch17K a) := by
    change (4:ℝ) * ch17K (1-a) / ch17K a = ch17K (1-b) / ch17K b at hdegree
    rw [mul_div_assoc] at hdegree
    exact hdegree.symm
  have hn : r = q^4 := by
    dsimp only [r, q, nome]
    rw [hratio, ← Real.exp_nat_mul]
    congr 1
    norm_num <;> ring
  obtain ⟨hq0, hq1, _, hca, hKa⟩ := uniform a ha0 ha1
  obtain ⟨_, _, hsb, _, hKb⟩ := uniform b hb0 hb1
  change 0 < q at hq0
  change q < 1 at hq1
  change Real.sqrt (1-a) = thetaComplement q at hca
  change Real.sqrt b = thetaModulus r at hsb
  change ch17K a = Real.pi/2 * thetaThree q^2 at hKa
  change ch17K b = Real.pi/2 * thetaThree r^2 at hKb
  rw [hn] at hsb hKb
  unfold thetaModulus at hsb
  unfold thetaComplement at hca
  obtain ⟨_, hq3, hq4⟩ := theta_constants_pos q hq0 hq1
  have h40 : 0 < q^4 := pow_pos hq0 4
  have h41 : q^4 < 1 := pow_lt_one₀ hq0.le hq1 (by decide)
  obtain ⟨hr2, hr3, _⟩ := theta_constants_pos (q^4) h40 h41
  have hm : ch17K a / ch17K b =
      (thetaThree q / thetaThree (q^4))^2 := by
    rw [hKa, hKb]
    field_simp [Real.pi_ne_zero, hr3.ne'] <;> ring
  have hs : Real.sqrt (ch17K a / ch17K b) =
      thetaThree q / thetaThree (q^4) := by
    rw [hm, Real.sqrt_sq (div_pos hq3 hr3).le]
  have hbroot : Real.rpow b (1/4:ℝ) = thetaTwo (q^4) / thetaThree (q^4) :=
    fourth_root b _ (div_pos hr2 hr3).le
      (hsb.trans (div_pow _ _ 2).symm) hb0.le
  have haroot : Real.rpow (1-a) (1/4:ℝ) = thetaFour q / thetaThree q :=
    fourth_root (1-a) _ (div_pos hq4 hq3).le
      (hca.trans (div_pow _ _ 2).symm) (sub_nonneg.mpr ha1.le)
  have hdiff := theta_difference q hq0 hq1
  rw [hs, hbroot, haroot]
  -- Clear only the positive theta denominators.
  calc
    (2 / (thetaThree q / thetaThree (q^4))) *
        (thetaTwo (q^4) / thetaThree (q^4)) + thetaFour q / thetaThree q =
        (2 * thetaTwo (q^4) + thetaFour q) / thetaThree q := by
      field_simp [hq3.ne', hr3.ne'] <;> ring
    _ = thetaThree q / thetaThree q := by
      rw [show 2 * thetaTwo (q^4) + thetaFour q = thetaThree q by linarith only [hdiff]]
    _ = 1 := div_self hq3.ne'

end
end Entry1738bAux

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (a b : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1)
    (hdegree : ch17Degree 4 a b) :
    let m : ℝ := ch17K a / ch17K b;
    (((2 / (Real.sqrt m)) * (Real.rpow b (1 / 4 : ℝ))) + (Real.rpow (1 - a) (1 / 4 : ℝ))) = 1 := by
  exact Entry1738bAux.finish a b ha0 ha1 hb0 hb1 hdegree