-- Prove2me | solution 1 for ConstTimeSurgeryHGP.Faithfulness.condition3_counterexample
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:00:20.251087+00:00
-- url     : https://prove2.me/submissions/71487a37-0c42-4a25-a993-34cbc72077c1

import Mathlib
import Definitions.hex_b6.hex_85.Def_ConstTimeSurgeryHGP_Gadget

open ConstTimeSurgeryHGP
open BasedComplex

namespace Cond3CE

/-! ### The witness complexes -/

/-- Degrees of `C`: bits `0,1,2,3` in degree `1`, the check `4` in degree `0`. -/
def Cdeg (a : Fin 5) : ℤ := if a.val < 4 then 1 else 0

/-- The boundary of `C`: the single check contains all four bits. -/
def Cbd : Matrix (Fin 5) (Fin 5) (ZMod 2) := fun a b => if a.val = 4 ∧ b.val < 4 then 1 else 0

lemma Cbd_deg : ∀ p : Fin 5 × Fin 5, Cbd p.1 p.2 ≠ 0 → Cdeg p.1 + 1 = Cdeg p.2 := by decide
lemma Cbd_sq : Cbd * Cbd = 0 := by decide

/-- The classical code `C`: four bits, one check. -/
def Cc : BasedComplex where
  Cell := Fin 5
  deg := Cdeg
  bd := Cbd
  bd_deg := fun a b => Cbd_deg (a, b)
  bd_sq := Cbd_sq

/-- Degrees of `D`: bits `0,1` in degree `1`, the check `2` in degree `0`. -/
def Ddeg (a : Fin 3) : ℤ := if a.val < 2 then 1 else 0

/-- The boundary of `D`: the single check contains both bits. -/
def Dbd : Matrix (Fin 3) (Fin 3) (ZMod 2) := fun a b => if a.val = 2 ∧ b.val < 2 then 1 else 0

lemma Dbd_deg : ∀ p : Fin 3 × Fin 3, Dbd p.1 p.2 ≠ 0 → Ddeg p.1 + 1 = Ddeg p.2 := by decide
lemma Dbd_sq : Dbd * Dbd = 0 := by decide

/-- The classical code `D`: two bits, one check. -/
def Dc : BasedComplex where
  Cell := Fin 3
  deg := Ddeg
  bd := Dbd
  bd_deg := fun a b => Dbd_deg (a, b)
  bd_sq := Dbd_sq

/-- Degrees of the `K₄` gadget `G`: vertices `0–3` (degree `1`), edges `4–9` (degree `0`),
triangles `10–12` (degree `-1`). -/
def Gdeg (a : Fin 13) : ℤ := if a.val < 4 then 1 else if a.val < 10 then 0 else -1

/-- Incidences of `K₄`: edge `4 = {0,1}`, `5 = {0,2}`, `6 = {0,3}`, `7 = {1,2}`, `8 = {1,3}`,
`9 = {2,3}`; triangle `10 = {4,5,7}`, `11 = {4,6,8}`, `12 = {5,6,9}`. -/
def Ginc : List (ℕ × ℕ) :=
  [(4, 0), (4, 1), (5, 0), (5, 2), (6, 0), (6, 3), (7, 1), (7, 2), (8, 1), (8, 3), (9, 2), (9, 3),
   (10, 4), (10, 5), (10, 7), (11, 4), (11, 6), (11, 8), (12, 5), (12, 6), (12, 9)]

def Gbd : Matrix (Fin 13) (Fin 13) (ZMod 2) := fun a b => if (a.val, b.val) ∈ Ginc then 1 else 0

set_option maxRecDepth 100000 in
lemma Gbd_deg : ∀ p : Fin 13 × Fin 13, Gbd p.1 p.2 ≠ 0 → Gdeg p.1 + 1 = Gdeg p.2 := by decide
lemma Gbd_sq : Gbd * Gbd = 0 := by decide

/-- The `K₄` gadget. -/
def Gc : BasedComplex where
  Cell := Fin 13
  deg := Gdeg
  bd := Gbd
  bd_deg := fun a b => Gbd_deg (a, b)
  bd_sq := Gbd_sq

/-- The gadget map: vertex `i ↦` bit `i`, the matching edges `4 = {0,1}` and `9 = {2,3}` map to
the check. -/
def gmat : Matrix (Fin 5) (Fin 13) (ZMod 2) := fun c v =>
  if (c.val < 4 ∧ v.val = c.val) ∨ (c.val = 4 ∧ (v.val = 4 ∨ v.val = 9)) then 1 else 0

lemma gmat_deg : ∀ p : Fin 5 × Fin 13, gmat p.1 p.2 ≠ 0 → Cdeg p.1 = Gdeg p.2 := by decide
lemma gmat_comm : Cbd * gmat = gmat * Gbd := by decide

def gc : ChainMap Gc Cc where
  mat := gmat
  mat_deg := fun c a => gmat_deg (c, a)
  comm := gmat_comm

/-- The measured logical: all four bits. -/
def cvec : Fin 5 → ZMod 2 := fun a => if a.val < 4 then 1 else 0

/-! ### Reduction of statements about chains to finitely many coordinates -/

/-- A vector supported on the vertices, from its four vertex values. -/
def vext (w : Fin 4 → ZMod 2) : Fin 13 → ZMod 2 :=
  fun a => if h : a.val < 4 then w ⟨a.val, h⟩ else 0

/-- A vector supported on the edges, from its six edge values. -/
def eext (x : Fin 6 → ZMod 2) : Fin 13 → ZMod 2 :=
  fun a => if h : 4 ≤ a.val ∧ a.val < 10 then x ⟨a.val - 4, by omega⟩ else 0

/-- A vector supported on the faces, from its three face values. -/
def fext (x : Fin 3 → ZMod 2) : Fin 13 → ZMod 2 :=
  fun a => if h : 10 ≤ a.val then x ⟨a.val - 10, by omega⟩ else 0

/-- The all-ones vector on the vertices. -/
def Gones1 : Fin 13 → ZMod 2 := fun a => if Gdeg a = 1 then 1 else 0

lemma chain1_eq (v : Fin 13 → ZMod 2) (hv : ∀ a, v a ≠ 0 → Gdeg a = 1) :
    v = vext (fun i => v ⟨i.val, by omega⟩) := by
  funext a
  unfold vext
  by_cases h : a.val < 4
  · rw [dif_pos h]
  · rw [dif_neg h]
    by_contra hne
    have := hv a hne
    simp only [Gdeg] at this
    split_ifs at this <;> omega

lemma chain0_eq (v : Fin 13 → ZMod 2) (hv : ∀ a, v a ≠ 0 → Gdeg a = 0) :
    v = eext (fun i => v ⟨i.val + 4, by omega⟩) := by
  funext a
  unfold eext
  by_cases h : 4 ≤ a.val ∧ a.val < 10
  · rw [dif_pos h]
    congr 1
    ext
    simp only
    omega
  · rw [dif_neg h]
    by_contra hne
    have := hv a hne
    simp only [Gdeg] at this
    split_ifs at this <;> omega

lemma chainm1_eq (v : Fin 13 → ZMod 2) (hv : ∀ a, v a ≠ 0 → Gdeg a = -1) :
    v = fext (fun i => v ⟨i.val + 10, by omega⟩) := by
  funext a
  unfold fext
  by_cases h : 10 ≤ a.val
  · rw [dif_pos h]
    congr 1
    ext
    simp only
    omega
  · rw [dif_neg h]
    by_contra hne
    have := hv a hne
    simp only [Gdeg] at this
    split_ifs at this <;> omega

/-! ### The finite checks -/

lemma cheeger_fin : ∀ w : Fin 4 → ZMod 2,
    min (wt (vext w)) (4 - wt (vext w)) ≤ wt (Gbd.mulVec (vext w)) := by
  decide

lemma ker1_fin : ∀ w : Fin 4 → ZMod 2,
    (Gbd.mulVec (vext w) = 0 ↔ vext w = 0 ∨ vext w = Gones1) := by
  decide

/-- `H₀(G) = 0`: a spanning-tree preimage. -/
lemma h0_fin : ∀ x : Fin 6 → ZMod 2,
    Gbd.mulVec (eext x) = 0 → eext x = Gbd.mulVec (vext ![0, x 0, x 1, x 2]) := by
  decide

/-- `H₋₁(G) = 0`: each triangle has a private edge. -/
lemma hm1_fin : ∀ x : Fin 3 → ZMod 2,
    fext x = Gbd.mulVec (eext ![0, 0, 0, x 0, x 1, x 2]) := by
  decide

lemma vext_chain (w : Fin 4 → ZMod 2) : ∀ a, vext w a ≠ 0 → Gdeg a = 1 := by
  intro a ha
  unfold vext at ha
  simp only [Gdeg]
  split_ifs at ha with h
  · rw [if_pos h]
  · exact absurd rfl ha

lemma eext_chain (w : Fin 6 → ZMod 2) : ∀ a, eext w a ≠ 0 → Gdeg a = 0 := by
  intro a ha
  unfold eext at ha
  simp only [Gdeg]
  split_ifs at ha with h
  · rw [if_neg (by omega), if_pos (by omega)]
  · exact absurd rfl ha

lemma Gdim1 : Gc.dimAt 1 = 4 := by decide

end Cond3CE

open Cond3CE in
/-- The condition-3 inference in Proposition 6 and Theorem 1
(arXiv:2603.02157v1, p. 13) is false without the additional row-weight premise used by the
published corrected theorem.  There are two-term complexes `C` and `D`, a nonzero cycle `c`,
and a three-term measurement gadget satisfying conditions 1--4 with `w = 3`, for which the
lifted map `g ⊗ id_D` does not have disjoint images on distinct degree-one basis cells.

The displayed dimensions pin the finite witness described in the source audit: `C` has four
bits and one check, `D` has two bits and one check, and `G` is the `K₄` gadget with four
vertices, six edges, and three triangle faces. -/
theorem solution :
    ∃ (C D G : BasedComplex) (c : C.Cell → ZMod 2) (g : ChainMap G C),
      IsTwoTerm C ∧ IsTwoTerm D ∧
      C.dimAt 1 = 4 ∧ C.dimAt 0 = 1 ∧
      D.dimAt 1 = 2 ∧ D.dimAt 0 = 1 ∧
      G.dimAt 1 = 4 ∧ G.dimAt 0 = 6 ∧ G.dimAt (-1) = 3 ∧
      C.IsCycle 1 c ∧ c ≠ 0 ∧ wt c = 4 ∧
      IsMeasurementGadget g c 3 ∧
      ¬ FastSurgeryCond3 (g.tensorId D) := by
  refine ⟨Cc, Dc, Gc, cvec, gc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    show Cdeg a ∈ ({1, 0} : Set ℤ)
    unfold Cdeg
    split_ifs <;> simp
  · intro a
    show Ddeg a ∈ ({1, 0} : Set ℤ)
    unfold Ddeg
    split_ifs <;> simp
  · decide
  · decide
  · decide
  · decide
  · exact Gdim1
  · decide
  · decide
  · refine ⟨?_, ?_⟩
    · show ∀ a : Fin 5, cvec a ≠ 0 → Cdeg a = 1
      decide
    · show Cbd.mulVec cvec = 0
      decide
  · show (cvec : Fin 5 → ZMod 2) ≠ 0
    decide
  · show wt (cvec : Fin 5 → ZMod 2) = 4
    decide
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- three-term
      intro a
      show Gdeg a ∈ ({1, 0, -1} : Set ℤ)
      unfold Gdeg
      split_ifs <;> simp
    · -- Cheeger constant at least one
      intro v hv
      have hv' : ∀ a : Fin 13, v a ≠ 0 → Gdeg a = 1 := hv
      rw [Gdim1]
      have h := cheeger_fin (fun i => v ⟨i.val, by omega⟩)
      rw [← chain1_eq v hv'] at h
      exact h
    · -- gadget condition 2
      refine ⟨?_, ?_⟩
      · intro x hx
        have hx1 : ∀ a : Fin 13, x a ≠ 0 → Gdeg a = 0 := hx.1
        have hx2 : Gbd.mulVec x = 0 := hx.2
        set x' : Fin 6 → ZMod 2 := fun i => x ⟨i.val + 4, by omega⟩ with hx'def
        refine ⟨vext ![0, x' 0, x' 1, x' 2], vext_chain _, ?_⟩
        have hxe := chain0_eq x hx1
        rw [← hx'def] at hxe
        rw [hxe] at hx2
        have := h0_fin x' hx2
        rw [← hxe] at this
        exact this
      · intro x hx
        have hx1 : ∀ a : Fin 13, x a ≠ 0 → Gdeg a = -1 := hx.1
        set x' : Fin 3 → ZMod 2 := fun i => x ⟨i.val + 10, by omega⟩ with hx'def
        refine ⟨eext ![0, 0, 0, x' 0, x' 1, x' 2], eext_chain _, ?_⟩
        have hxe := chainm1_eq x hx1
        rw [← hx'def] at hxe
        have := hm1_fin x'
        rw [← hxe] at this
        exact this
    · -- gadget condition 3
      refine ⟨⟨(⟨0, by omega⟩ : Fin 13), by decide⟩, ?_, ?_⟩
      · intro v hv
        have hv' : ∀ a : Fin 13, v a ≠ 0 → Gdeg a = 1 := hv
        have h := ker1_fin (fun i => v ⟨i.val, by omega⟩)
        rw [← chain1_eq v hv'] at h
        exact h
      · show gmat.mulVec Gones1 = cvec
        decide
    · -- gadget condition 4
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · show ∀ c : Fin 13, Gdeg c = 0 →
          (Finset.univ.filter fun a : Fin 13 => Gdeg a = 1 ∧ Gbd c a ≠ 0).card ≤ 3
        decide
      · show ∀ a : Fin 13, Gdeg a = 1 →
          (Finset.univ.filter fun c : Fin 13 => Gdeg c = 0 ∧ Gbd c a ≠ 0).card ≤ 3
        decide
      · show ∀ c : Fin 13, Gdeg c = -1 →
          (Finset.univ.filter fun a : Fin 13 => Gdeg a = 0 ∧ Gbd c a ≠ 0).card ≤ 3
        decide
      · show ∀ a : Fin 13, Gdeg a = 0 →
          (Finset.univ.filter fun c : Fin 13 => Gdeg c = -1 ∧ Gbd c a ≠ 0).card ≤ 3
        decide
      · show ∀ c : Fin 5, Cdeg c = 0 →
          (Finset.univ.filter fun a : Fin 13 => Gdeg a = 0 ∧ gmat c a ≠ 0).card ≤ 3
        decide
      · show ∀ a : Fin 13, Gdeg a = 0 →
          (Finset.univ.filter fun c : Fin 5 => Cdeg c = 0 ∧ gmat c a ≠ 0).card ≤ 3
        decide
      · show ∀ c : Fin 5, Cdeg c = 1 →
          (Finset.univ.filter fun a : Fin 13 => Gdeg a = 1 ∧ gmat c a ≠ 0).card ≤ 1
        decide
      · show ∀ a : Fin 13, Gdeg a = 1 →
          (Finset.univ.filter fun c : Fin 5 => Cdeg c = 1 ∧ gmat c a ≠ 0).card ≤ 1
        decide
  · -- the lifted map is not disjoint: edges `4` and `9` both hit the check
    intro h
    have := h ((⟨4, by omega⟩ : Fin 13), (⟨0, by omega⟩ : Fin 3))
      ((⟨9, by omega⟩ : Fin 13), (⟨0, by omega⟩ : Fin 3)) (by decide) (by decide)
      (by
        intro h
        exact absurd (congrArg (fun p : Fin 13 × Fin 3 => p.1.val) h) (by decide))
      ((⟨4, by omega⟩ : Fin 5), (⟨0, by omega⟩ : Fin 3))
    revert this
    decide
