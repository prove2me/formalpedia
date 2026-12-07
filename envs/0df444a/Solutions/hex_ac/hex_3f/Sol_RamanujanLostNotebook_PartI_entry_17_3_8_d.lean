-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_17_3_8_d
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T17:01:07.469138+00:00
-- url     : https://prove2.me/submissions/6cd7fba7-8525-4dde-90c4-d9ec602cf0ee

import Definitions.hex_a2.hex_5e.Def_RamanujanLostNotebook_PartI_ch17_ch17Degree
import Definitions.hex_51.hex_21.Def_RamanujanLostNotebook_PartI_ch17_ch17K
import Mathlib
import Definitions.hex_89.hex_78.Def_RNotes_PartI_Chapter05_ClassInvariantBridge

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_17_3_8_d`

Title: Degree-4 elliptic modular identity, component d.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 17, Entry 17.3.8, p. 386.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

namespace Entry1738dAux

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

theorem finish (a b : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) (hdegree : ch17Degree 4 a b) :
    (4 / (ch17K a / ch17K b)) * Real.rpow b (1/4 : ℝ) +
      Real.sqrt (1-a) = 1 := by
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
  obtain ⟨hr0, hr1, hsb, _, hKb⟩ := uniform b hb0 hb1
  change 0 < q at hq0
  change q < 1 at hq1
  change 0 < r at hr0
  change r < 1 at hr1
  change Real.sqrt (1-a) = thetaComplement q at hca
  change Real.sqrt b = thetaModulus r at hsb
  change ch17K a = Real.pi/2 * thetaThree q^2 at hKa
  change ch17K b = Real.pi/2 * thetaThree r^2 at hKb
  unfold thetaComplement at hca
  unfold thetaModulus at hsb
  have hq3 := (theta_constants_pos q hq0 hq1).2.1
  have hr2 := (theta_constants_pos r hr0 hr1).1
  have hr3 := (theta_constants_pos r hr0 hr1).2.1
  have hq20 : 0 < q^2 := pow_pos hq0 2
  have hq21 : q^2 < 1 := pow_lt_one₀ hq0.le hq1 (by decide)
  obtain ⟨hd3,hd4,_⟩ := theta_duplication q hq0 hq1
  have hd2 := (theta_duplication (q^2) hq20 hq21).2.2
  rw [show (q^2)^2=q^4 by ring, ← hn] at hd2
  have hdiff : thetaThree q^2 - thetaFour q^2 =
      4 * thetaTwo r * thetaThree r := by
    rw [hd3,hd4]
    linear_combination 2*hd2
  have hm : ch17K a / ch17K b =
      thetaThree q^2 / thetaThree r^2 := by
    rw [hKa,hKb]
    field_simp [Real.pi_ne_zero,hr3.ne'] <;> ring
  have hb4 : b = (thetaTwo r / thetaThree r)^4 := by
    calc
      b = (Real.sqrt b)^2 := (Real.sq_sqrt hb0.le).symm
      _ = (thetaTwo r^2 / thetaThree r^2)^2 := by rw [hsb]
      _ = _ := by field_simp [hr3.ne'] <;> ring
  have hroot : Real.rpow b (1/4 : ℝ) = thetaTwo r / thetaThree r := by
    rw [hb4]
    have hp := (Real.rpow_natCast_mul (div_pos hr2 hr3).le 4 ((1:ℝ)/4)).symm
    rw [show ((4:ℕ):ℝ)*((1:ℝ)/4)=1 by norm_num, Real.rpow_one] at hp
    exact hp
  rw [hm,hroot,hca]
  calc
    _ = (4 * thetaTwo r * thetaThree r + thetaFour q^2) /
        thetaThree q^2 := by
      field_simp [hq3.ne',hr3.ne'] <;> ring
    _ = 1 := by
      rw [← hdiff]
      field_simp [hq3.ne'] <;> ring

end
end Entry1738dAux

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (a b : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1)
    (hdegree : ch17Degree 4 a b) :
    let m : ℝ := ch17K a / ch17K b;
    (((4 / m) * (Real.rpow b (1 / 4 : ℝ))) + (Real.sqrt (1 - a))) = 1 := by
  exact Entry1738dAux.finish a b ha0 ha1 hb0 hb1 hdegree