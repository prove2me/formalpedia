-- Prove2me | solution 1 for NetBilinear.condition_C2
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:13:29.626973+00:00
-- url     : https://prove2.me/submissions/79762e2d-aefa-4466-b938-167e56729ee8

import Mathlib
import Definitions.hex_ea.hex_95.Def_NetBilinear_Network
import Definitions.hex_ad.hex_d2.Def_NetBilinear_IsECRAssignmentOne
import Definitions.hex_42.hex_ef.Def_NetBilinear_Network_IsECRAssignment

open NetBilinear

private lemma flip_real (s : Sign) : s.flip.toReal = -s.toReal := by
  cases s <;> simp [Sign.flip, Sign.toReal]

private lemma sign_real_ne_zero (s : Sign) : s.toReal ≠ 0 := by
  cases s <;> simp [Sign.toReal]

section

variable {V A : Type*} [DecidableEq V] (G : Network V A)

-- After reversing the sign of the second block, both sums use the same incidence row.
private lemma unit_aggregate [DecidableEq A] {Itil I1 I2 : Finset V}
    (hdisj : Disjoint I1 I2) (hunion : I1 ∪ I2 = Itil) (s σ : Sign) (l k : A) :
    aggCoef G.incRow l σ (rowsWith s I1) (rowsWith s.flip I2)
      (fun _ => 1) (fun _ => 1) k =
    baseContrib l σ k + s.toReal *
      ((if G.tail k ∈ Itil then 1 else 0) - (if G.head k ∈ Itil then 1 else 0)) := by
  have rows (r : Sign) (X : Finset V) :
      ∑ t ∈ rowsWith r X, G.incRow t k = ∑ i ∈ X, G.incRow (i, r) k := by
    unfold rowsWith
    rw [Finset.sum_image]
    exact fun _ _ _ _ he => congrArg Prod.fst he
  have rev (i : V) : G.incRow (i, s.flip) k = -G.incRow (i, s) k := by
    simp [Network.incRow, flip_real]
  simp only [aggCoef, one_mul, rows, rev, Finset.sum_neg_distrib, sub_neg_eq_add]
  rw [add_assoc, ← Finset.sum_union hdisj, hunion]
  simp only [Network.incRow, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq]

private lemma incident_nonzero (t : V × Sign) (k : A)
    (hi : G.tail k = t.1 ∨ G.head k = t.1) : (1 : ℝ) * G.incRow t k ≠ 0 := by
  rcases hi with ht | hh
  · simp [Network.incRow, ← ht, (G.loopless k).symm, sign_real_ne_zero]
  · simp [Network.incRow, ← hh, G.loopless k, sign_real_ne_zero]

-- Use the base arc at its tree endpoint, and the first edge toward that endpoint elsewhere.
private lemma vertex_arc {Itil : Finset V} {T : G.underlying.Subgraph}
    (hT : T.verts = (Itil : Set V)) (hTree : T.coe.IsTree) (l : A)
    (hl : Xor (G.tail l ∈ Itil) (G.head l ∈ Itil)) (i : V) (hi : i ∈ Itil) :
    ∃ k, (G.tail k = i ∨ G.head k = i) ∧
      (k = l ∨ (G.tail k ∈ Itil ∧ G.head k ∈ Itil)) := by
  by_cases hil : G.tail l = i ∨ G.head l = i
  · exact ⟨l, hil, Or.inl rfl⟩
  obtain ⟨r, hr, hne⟩ : ∃ r ∈ Itil, i ≠ r := by
    rcases hl.or with ht | hh
    · exact ⟨G.tail l, ht, fun e => hil (.inl e.symm)⟩
    · exact ⟨G.head l, hh, fun e => hil (.inr e.symm)⟩
  let u : T.verts := ⟨i, by rw [hT]; exact hi⟩
  let v : T.verts := ⟨r, by rw [hT]; exact hr⟩
  have huv : u ≠ v := fun e => hne (congrArg Subtype.val e)
  obtain ⟨w, hw⟩ := (hTree.connected u v).nonempty_neighborSet_left huv
  have hwI : w.val ∈ Itil := by
    change w.val ∈ (Itil : Set V)
    rw [← hT]
    exact w.property
  have adj : G.underlying.Adj i w.val := T.coe_adj_sub u w hw
  change i ≠ w.val ∧ ((∃ k, G.tail k = i ∧ G.head k = w.val) ∨
    (∃ k, G.tail k = w.val ∧ G.head k = i)) at adj
  rcases adj.2 with ⟨k, ht, hh⟩ | ⟨k, ht, hh⟩
  · exact ⟨k, .inl ht, .inr ⟨ht.symm ▸ hi, hh.symm ▸ hwI⟩⟩
  · exact ⟨k, .inr hh, .inr ⟨ht.symm ▸ hwI, hh.symm ▸ hi⟩⟩

end

theorem solution {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (G : Network V A) (Itil : Finset V) (T : G.underlying.Subgraph)
    (hT : T.verts = (Itil : Set V)) (hTree : T.coe.IsTree) (l : A)
    (hl : Xor (G.tail l ∈ Itil) (G.head l ∈ Itil))
    (I1 I2 : Finset V) (hdisj : Disjoint I1 I2) (hunion : I1 ∪ I2 = Itil) (s : Sign) :
    (G.head l ∈ Itil →
        CondC2 G.incRow l s (rowsWith s I1) (rowsWith s.flip I2)
          (fun _ => 1) (fun _ => 1)) ∧
    (G.tail l ∈ Itil →
        CondC2 G.incRow l s.flip (rowsWith s I1) (rowsWith s.flip I2)
          (fun _ => 1) (fun _ => 1)) := by
  have exclusive := ((xor_iff_or_and_not_and _ _).mp hl).2
  have suffice_base (σ : Sign)
      (hb : aggCoef G.incRow l σ (rowsWith s I1) (rowsWith s.flip I2)
        (fun _ => 1) (fun _ => 1) l = 0) :
      CondC2 G.incRow l σ (rowsWith s I1) (rowsWith s.flip I2)
        (fun _ => 1) (fun _ => 1) := by
    intro _
    have hbc : baseContrib l σ l ≠ 0 := by simp [baseContrib, sign_real_ne_zero]
    have row (t : V × Sign) (ht : t ∈ rowsWith s I1 ∨ t ∈ rowsWith s.flip I2) :
        ∃ k, (1 : ℝ) * G.incRow t k ≠ 0 ∧
          IsCancelled G.incRow l σ (rowsWith s I1) (rowsWith s.flip I2)
            (fun _ => 1) (fun _ => 1) k := by
      have hi : t.1 ∈ Itil := by
        rw [← hunion, Finset.mem_union]
        rcases ht with h | h
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
          exact .inl hi
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
          exact .inr hi
      obtain ⟨k, hk, hkind⟩ := vertex_arc G hT hTree l hl t.1 hi
      have hn := incident_nonzero G t k hk
      refine ⟨k, hn, ?_, ?_⟩
      · rcases ht with h | h
        · exact Or.inr (.inl ⟨t, h, hn⟩)
        · exact Or.inr (.inr ⟨t, h, hn⟩)
      · rcases hkind with rfl | ⟨htail, hhead⟩
        · exact hb
        · have hkl : k ≠ l := by
            rintro rfl
            exact exclusive ⟨htail, hhead⟩
          rw [unit_aggregate G hdisj hunion]
          simp [baseContrib, hkl, htail, hhead]
    exact ⟨⟨l, hbc, Or.inl hbc, hb⟩, fun t h => row t (.inl h), fun t h => row t (.inr h)⟩
  constructor
  · intro hh
    have ht : G.tail l ∉ Itil := fun h => exclusive ⟨h, hh⟩
    apply suffice_base s
    rw [unit_aggregate G hdisj hunion]
    simp [baseContrib, ht, hh]
  · intro ht
    have hh : G.head l ∉ Itil := fun h => exclusive ⟨ht, h⟩
    apply suffice_base s.flip
    rw [unit_aggregate G hdisj hunion]
    simp [baseContrib, ht, hh, flip_real]
