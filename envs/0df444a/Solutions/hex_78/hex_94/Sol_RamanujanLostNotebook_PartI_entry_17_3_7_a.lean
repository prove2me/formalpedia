-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_17_3_7_a
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T20:25:09.53417+00:00
-- url     : https://prove2.me/submissions/4af41bc6-f5ca-4d9a-bd52-e9abafe7766a

import Definitions.hex_a2.hex_5e.Def_RamanujanLostNotebook_PartI_ch17_ch17Degree
import Definitions.hex_51.hex_21.Def_RamanujanLostNotebook_PartI_ch17_ch17K
import Mathlib
import Definitions.hex_a3.hex_32.Def_RNotes_PartI_Chapter17_Statements
import Definitions.hex_89.hex_78.Def_RNotes_PartI_Chapter05_ClassInvariantBridge

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_17_3_7_a`

Title: Degree-2 elliptic modular identity, component a.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 17, Entry 17.3.7, p. 386.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
open RNotes.PartI.Chapter17 (K nome)
open RNotes.PartI.Chapter05.ClassInvariantDefs
open RNotes.PartI.Chapter05.ThetaConstants
open RNotes.PartI.Chapter05.ClassInvariantBridge

private theorem entry1737a_K_bridge (a : ℝ) (ha : 0 ≤ a) :
    K a = completeEllipticK (Real.sqrt a) := by
  unfold K completeEllipticK
  rw [Real.sq_sqrt ha]

private theorem entry1737a_uniformization (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    0 < nome a ∧ nome a < 1 ∧
      Real.sqrt a = thetaModulus (nome a) ∧
      Real.sqrt (1-a) = thetaComplement (nome a) ∧
      K a = Real.pi/2 * thetaThree (nome a)^2 := by
  have hk0 : 0 < Real.sqrt a := Real.sqrt_pos.2 ha0
  have hk1 : Real.sqrt a < 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt ha0.le ha1
  have hc : RNotes.PartI.Chapter05.ClassInvariantDefs.compl (Real.sqrt a) = Real.sqrt (1-a) := by
    unfold RNotes.PartI.Chapter05.ClassInvariantDefs.compl
    rw [Real.sq_sqrt ha0.le]
  have hnome : ellipticNome (Real.sqrt a) = nome a := by
    unfold ellipticNome ratioNome nome
    rw [hc, ← entry1737a_K_bridge (1-a) (sub_nonneg.mpr ha1.le),
      ← entry1737a_K_bridge a ha0.le] <;> congr 1 <;> ring
  have h := elliptic_nome_uniformization (Real.sqrt a) hk0 hk1
  dsimp only at h
  rw [hnome] at h
  obtain ⟨hq0,hq1,hk,hkc,hK⟩ := h
  exact ⟨hq0,hq1,hk,hc.symm.trans hkc,
    (entry1737a_K_bridge a ha0.le).trans hK⟩

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes.PartI.Chapter17 (K nome)
open RNotes.PartI.Chapter05.ClassInvariantDefs
open RNotes.PartI.Chapter05.ThetaConstants
open RNotes.PartI.Chapter05.ClassInvariantBridge
theorem solution (a b : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1)
    (hdegree : ch17Degree 2 a b) :
    let m : ℝ := ch17K a / ch17K b;
    ((m * (Real.sqrt (1 - a))) + (Real.sqrt b)) = 1 := by
  have hratio : (2 : ℝ) * (K (1-a)/K a) = K (1-b)/K b := by
    change ((2 : ℕ) : ℝ)*K (1-a)/K a = K (1-b)/K b at hdegree
    simpa only [Nat.cast_ofNat,mul_div_assoc] using hdegree
  have hnome : nome b = nome a ^ (2 : ℕ) := by
    unfold nome
    rw [← Real.exp_nat_mul]
    apply congrArg Real.exp
    simp only [Nat.cast_ofNat,mul_div_assoc]
    rw [← hratio]
    ring
  obtain ⟨hqa0,hqa1,_,hca,hKa⟩ := entry1737a_uniformization a ha0 ha1
  obtain ⟨hqb0,hqb1,hkb,_,hKb⟩ := entry1737a_uniformization b hb0 hb1
  have h3a := (theta_constants_pos (nome a) hqa0 hqa1).2.1
  have h3b := (theta_constants_pos (nome b) hqb0 hqb1).2.1
  have hdup := (theta_duplication (nome a) hqa0 hqa1).2.1
  rw [← hnome] at hdup
  have hsum : thetaFour (nome a)^2 + thetaTwo (nome b)^2 =
      thetaThree (nome b)^2 := by
    linarith only [hdup]
  have hm : K a / K b = thetaThree (nome a)^2 / thetaThree (nome b)^2 := by
    rw [hKa,hKb]
    field_simp [Real.pi_ne_zero,h3b.ne'] <;> ring
  change (K a / K b) * Real.sqrt (1-a) + Real.sqrt b = 1
  rw [hm,hca,hkb]
  unfold thetaComplement thetaModulus
  calc
    _ = (thetaFour (nome a)^2 + thetaTwo (nome b)^2) /
          thetaThree (nome b)^2 := by
      field_simp [h3a.ne',h3b.ne'] <;> ring
    _ = 1 := by
      rw [hsum]
      exact div_self (pow_ne_zero 2 h3b.ne')
