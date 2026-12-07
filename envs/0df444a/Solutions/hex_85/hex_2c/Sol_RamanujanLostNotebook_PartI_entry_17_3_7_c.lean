-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_17_3_7_c
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T16:25:18.6466+00:00
-- url     : https://prove2.me/submissions/680653a0-5316-49fc-8d6b-d004c828889e

import Definitions.hex_a2.hex_5e.Def_RamanujanLostNotebook_PartI_ch17_ch17Degree
import Definitions.hex_51.hex_21.Def_RamanujanLostNotebook_PartI_ch17_ch17K
import Mathlib
import Definitions.hex_a3.hex_32.Def_RNotes_PartI_Chapter17_Statements
import Definitions.hex_89.hex_78.Def_RNotes_PartI_Chapter05_ClassInvariantBridge

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_17_3_7_c`

Title: Degree-2 elliptic modular identity, component c.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 17, Entry 17.3.7, p. 386.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
open RNotes.PartI.Chapter17 (K nome)
open RNotes.PartI.Chapter05.ClassInvariantDefs
open RNotes.PartI.Chapter05.ThetaConstants
open RNotes.PartI.Chapter05.ClassInvariantBridge

private theorem entry1737c_K_bridge (a : ℝ) (ha : 0 ≤ a) :
    K a = completeEllipticK (Real.sqrt a) := by
  unfold K completeEllipticK
  rw [Real.sq_sqrt ha]

private theorem entry1737c_uniformization (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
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
    rw [hc, ← entry1737c_K_bridge (1-a) (sub_nonneg.mpr ha1.le),
      ← entry1737c_K_bridge a ha0.le] <;> congr 1 <;> ring
  have h := elliptic_nome_uniformization (Real.sqrt a) hk0 hk1
  dsimp only at h
  rw [hnome] at h
  obtain ⟨hq0,hq1,hk,hkc,hK⟩ := h
  exact ⟨hq0,hq1,hk,hc.symm.trans hkc,
    (entry1737c_K_bridge a ha0.le).trans hK⟩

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
    (((m ^ 2) * (Real.sqrt (1 - a))) + b) = 1 := by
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
  obtain ⟨hqa0,hqa1,_,hca,hKa⟩ := entry1737c_uniformization a ha0 ha1
  obtain ⟨hqb0,hqb1,hkb,_,hKb⟩ := entry1737c_uniformization b hb0 hb1
  have h3a := (theta_constants_pos (nome a) hqa0 hqa1).2.1
  have h3b := (theta_constants_pos (nome b) hqb0 hqb1).2.1
  obtain ⟨hdup3,hdup4,_⟩ := theta_duplication (nome a) hqa0 hqa1
  rw [← hnome] at hdup3 hdup4
  have hm : K a / K b = thetaThree (nome a)^2 / thetaThree (nome b)^2 := by
    rw [hKa,hKb]
    field_simp [Real.pi_ne_zero,h3b.ne'] <;> ring
  change (K a / K b)^2 * Real.sqrt (1-a) + b = 1
  calc
    _ = (K a / K b)^2 * Real.sqrt (1-a) + (Real.sqrt b)^2 := by
      rw [Real.sq_sqrt hb0.le]
    _ = (thetaThree (nome a)^2 * thetaFour (nome a)^2 +
          thetaTwo (nome b)^4) / thetaThree (nome b)^4 := by
      rw [hm,hca,hkb]
      unfold thetaComplement thetaModulus
      field_simp [h3a.ne',h3b.ne'] <;> ring
    _ = 1 := by
      rw [hdup3,hdup4]
      field_simp [h3b.ne'] <;> ring
