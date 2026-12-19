-- Prove2me | solution 1 for P06_GeneralWalkUnitCertificate
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T18:36:39.178923+00:00
-- url     : https://prove2.me/submissions/634a87d2-daa9-4b69-b2b9-1a662e0ec20d

import Definitions.hex_59.hex_7a.Def_P06_GeneralWalkUnitModel
import Theorems.hex_cd.hex_03.Thm_P06_ClauseWalkUnitCertificate
import Mathlib.Data.Nat.Find

noncomputable section
open BalancedImplicationsLinearMass P06IndependentWalkUnitCertificate

universe u

namespace DirectedWalk

/-- Delete the section between equal vertices of a directed indexed walk. -/
theorem splice {α : Type u} {R : α → α → Prop} {k : ℕ}
    (w : Fin (k + 1) → α) (a b : Fin (k + 1))
    (hlt : a.val < b.val) (heq : w a = w b)
    (hedges : ∀ i : Fin k, R (w (Fin.castSucc i)) (w i.succ)) :
    ∃ j : ℕ, j < k ∧ ∃ v : Fin (j + 1) → α,
      v 0 = w 0 ∧ v (Fin.last j) = w (Fin.last k) ∧
      ∀ i : Fin j, R (v (Fin.castSucc i)) (v i.succ) := by
  let d := b.val - a.val
  let j := k - d
  have hd : 0 < d := by dsimp [d]; omega
  have hdif : a.val + d = b.val := by dsimp [d]; omega
  have hb : b.val ≤ k := by have := b.isLt; omega
  have hj : j + d = k := by dsimp [j]; omega
  have hja : a.val ≤ j := by omega
  let v : Fin (j + 1) → α := fun i =>
    if h : i.val < a.val then w ⟨i.val, by omega⟩
    else w ⟨i.val + d, by omega⟩
  refine ⟨j, by omega, v, ?_, ?_, ?_⟩
  · by_cases ha0 : a.val = 0
    · have ha : a = 0 := Fin.ext ha0
      have hdb : (⟨d, by omega⟩ : Fin (k + 1)) = b := by
        apply Fin.ext
        simp only [Fin.val_mk]
        omega
      simp only [v, Fin.val_zero, ha0, Nat.lt_irrefl, ↓reduceDIte, Nat.zero_add]
      rw [hdb, ← ha]
      exact heq.symm
    · have ha : 0 < a.val := by omega
      simp [v, ha]
  · have hlast : ¬ j < a.val := by omega
    simp only [v, Fin.val_last, hlast, ↓reduceDIte]
    congr 1
    apply Fin.ext
    simp only [Fin.val_mk, Fin.val_last]
    omega
  · intro i
    by_cases hbefore : i.val + 1 < a.val
    · have hbefore' : i.val < a.val := by omega
      have e := hedges ⟨i.val, by omega⟩
      simpa [v, hbefore, hbefore', Fin.val_castSucc, Fin.val_succ] using e
    · by_cases hcross : i.val < a.val
      · have hc : i.val + 1 = a.val := by omega
        have hidx : (⟨i.val + 1 + d, by omega⟩ : Fin (k + 1)) = b := by
          apply Fin.ext
          simp only [Fin.val_mk]
          omega
        have hia : (⟨i.val + 1, by omega⟩ : Fin (k + 1)) = a := by
          apply Fin.ext
          simp only [Fin.val_mk]
          omega
        have e := hedges ⟨i.val, by omega⟩
        have e' : R (w ⟨i.val, by omega⟩) (w ⟨i.val + 1, by omega⟩) := e
        have hvalue : w (⟨i.val + 1, by omega⟩ : Fin (k + 1)) = w a := congrArg w hia
        rw [hvalue] at e'
        simp only [v, Fin.val_castSucc, Fin.val_succ, hcross, hbefore, ↓reduceDIte]
        rw [hidx, ← heq]
        exact e'
      · have e := hedges ⟨i.val + d, by omega⟩
        simpa [v, hcross, hbefore, Fin.val_castSucc, Fin.val_succ, Nat.add_assoc,
          Nat.add_comm, Nat.add_left_comm] using e

/-- Every finite directed walk has an endpoint-preserving simple subwalk no
longer than the original, even when the endpoints are equal. -/
theorem loopErase {α : Type u} (R : α → α → Prop) {n : ℕ}
    (v : Fin (n + 1) → α)
    (hwalk : ∀ i : Fin n, R (v (Fin.castSucc i)) (v i.succ)) :
    ∃ k : ℕ, ∃ w : Fin (k + 1) → α,
      k ≤ n ∧ w 0 = v 0 ∧ w (Fin.last k) = v (Fin.last n) ∧
      (∀ i : Fin k, R (w (Fin.castSucc i)) (w i.succ)) ∧ Function.Injective w := by
  classical
  let ExistsWalk : ℕ → Prop := fun k =>
    ∃ w : Fin (k + 1) → α,
      w 0 = v 0 ∧ w (Fin.last k) = v (Fin.last n) ∧
      (∀ i : Fin k, R (w (Fin.castSucc i)) (w i.succ))
  have hex : ∃ k, ExistsWalk k := ⟨n, v, rfl, rfl, hwalk⟩
  let k := Nat.find hex
  have hk : ExistsWalk k := Nat.find_spec hex
  have hleast : ∀ m, ExistsWalk m → k ≤ m := fun m hm => Nat.find_min' hex hm
  obtain ⟨w, hstart, hend, hedges⟩ := hk
  refine ⟨k, w, hleast n ⟨v, rfl, rfl, hwalk⟩, hstart, hend, hedges, ?_⟩
  have hnoShorter (a b : Fin (k + 1)) (hlt : a.val < b.val)
      (heq : w a = w b) : False := by
    obtain ⟨j, hj, u, hu0, huend, huedges⟩ := splice w a b hlt heq hedges
    have hm := hleast j ⟨u, hu0.trans hstart, huend.trans hend, huedges⟩
    omega
  intro a b heq
  apply Fin.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact (hnoShorter a b hlt heq).elim
  · exact (hnoShorter b a hlt heq.symm).elim


end DirectedWalk

private theorem log2_mono {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · simp [ha]
  · have hb : b ≠ 0 := by omega
    exact (Nat.le_log2 hb).2 ((Nat.log2_self_le ha).trans h)

private theorem ceilLog2_mono {a b : ℕ} (h : a ≤ b) :
    ceilLog2 a ≤ ceilLog2 b := by
  by_cases ha : a ≤ 1
  · simp [ceilLog2, ha]
  · have hb : ¬ b ≤ 1 := by omega
    simp only [ceilLog2, ha, hb, ↓reduceIte]
    exact Nat.add_le_add_left (log2_mono (Nat.sub_le_sub_right h 1)) 1

theorem solution : P06GeneralWalkUnitCertificate.CertificateStatement := by
  obtain ⟨C, hcert⟩ := P06_ClauseWalkUnitCertificate
  refine ⟨C, ?_⟩
  intro n m L f l vertex j hwalk hstart hend hunit hwidth
  obtain ⟨k, w, hkle, hwstart, hwend, hwedges, hwinj⟩ :=
    DirectedWalk.loopErase (ClauseImplication f) vertex hwalk
  have hs : w 0 = l := hwstart.trans hstart
  have he : w (Fin.last k) = oppositeLiteral l := hwend.trans hend
  have hne : l ≠ oppositeLiteral l := by
    rcases l with ⟨i, b⟩
    cases b <;> simp [oppositeLiteral]
  have hpos : 0 < k := by
    by_contra hn
    have hk0 : k = 0 := by omega
    subst k
    have hbad : l = oppositeLiteral l := by simpa using hs.symm.trans he
    exact hne hbad
  obtain ⟨c, hc, hg⟩ := hcert f l w j hwedges hs he hpos hwinj hunit hwidth
  obtain ⟨hlinear, hzero, hsub, hdegree⟩ := hc
  have hbound : sourceDegreeBound (max k 1) ≤ sourceDegreeBound (max L 1) := by
    unfold sourceDegreeBound
    exact Nat.add_le_add_left (ceilLog2_mono (max_le_max_right 1 hkle)) 2
  refine ⟨c, ⟨hlinear, hzero, hsub, hdegree.trans hbound⟩, ?_⟩
  exact hg.trans (Nat.mul_le_mul_left C (by omega))

#print axioms solution
