-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_17_3_7_b
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T16:25:17.425149+00:00
-- url     : https://prove2.me/submissions/fa8b7289-c439-41a8-9699-7e90c3b2548d

import Definitions.hex_a2.hex_5e.Def_RamanujanLostNotebook_PartI_ch17_ch17Degree
import Definitions.hex_51.hex_21.Def_RamanujanLostNotebook_PartI_ch17_ch17K
import Mathlib
import Definitions.hex_89.hex_78.Def_RNotes_PartI_Chapter05_ClassInvariantBridge

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_17_3_7_b`

Title: Degree-2 elliptic modular identity, component b.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 17, Entry 17.3.7, p. 386.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

namespace Entry1737bAux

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
    (hb0 : 0 < b) (hb1 : b < 1) (hdegree : ch17Degree 2 a b) :
    (2 / (ch17K a / ch17K b)) * Real.sqrt b + Real.sqrt (1-a) = 1 := by
  let q := nome a
  let r := nome b
  have hratio : ch17K (1-b) / ch17K b =
      2 * (ch17K (1-a) / ch17K a) := by
    change (2:ℝ) * ch17K (1-a) / ch17K a = ch17K (1-b) / ch17K b at hdegree
    rw [mul_div_assoc] at hdegree
    exact hdegree.symm
  have hn : r = q^2 := by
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
  have hq3 := (theta_constants_pos q hq0 hq1).2.1
  have hq20 : 0 < q^2 := pow_pos hq0 _
  have hq21 : q^2 < 1 := pow_lt_one₀ hq0.le hq1 (by decide)
  have hr3 := (theta_constants_pos (q^2) hq20 hq21).2.1
  obtain ⟨hd3, hd4, _⟩ := theta_duplication q hq0 hq1
  have hm : ch17K a / ch17K b =
      thetaThree q^2 / thetaThree (q^2)^2 := by
    rw [hKa, hKb]
    field_simp [Real.pi_ne_zero, hr3.ne'] <;> ring
  have hsum : 2 * thetaTwo (q^2)^2 + thetaFour q^2 = thetaThree q^2 := by
    linear_combination hd4 - hd3
  rw [hm, hsb, hca]
  calc
    (2 / (thetaThree q^2 / thetaThree (q^2)^2)) *
          (thetaTwo (q^2)^2 / thetaThree (q^2)^2) +
          thetaFour q^2 / thetaThree q^2 =
        (2 * thetaTwo (q^2)^2 + thetaFour q^2) / thetaThree q^2 := by
      field_simp [hq3.ne', hr3.ne'] <;> ring
    _ = thetaThree q^2 / thetaThree q^2 := by rw [hsum]
    _ = 1 := div_self (pow_ne_zero 2 hq3.ne')

end
end Entry1737bAux

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (a b : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1)
    (hdegree : ch17Degree 2 a b) :
    let m : ℝ := ch17K a / ch17K b;
    (((2 / m) * (Real.sqrt b)) + (Real.sqrt (1 - a))) = 1 := by
  exact Entry1737bAux.finish a b ha0 ha1 hb0 hb1 hdegree