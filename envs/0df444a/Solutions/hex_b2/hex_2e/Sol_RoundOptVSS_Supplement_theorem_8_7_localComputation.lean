-- Prove2me | solution 1 for RoundOptVSS.Supplement.theorem_8_7_localComputation
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T12:29:14.092754+00:00
-- url     : https://prove2.me/submissions/9569dd41-4e19-43df-8d07-076bbecd5ace

import Definitions.hex_2b.hex_09.Def_RoundOptVSS_LCAssembly

section
/-! The tables, and the machine from the relocated input to the flag `41`. -/

namespace RoundOptVSS.Supplement.DevLC

open RoundOptVSS RoundOptVSS.Supplement

variable {𝔽 𝔼 : Type} [Field 𝔽] [Field 𝔼] [Algebra 𝔽 𝔼]

variable {D : Data 𝔼} {W hh : ℕ} {O : Orc D hh}

theorem recNav_run {HI FHI : ℕ} {c : Rc 𝔼} {q : A 𝔼} (hc : Cst q) (hW : lz (Rc.val c) ≤ W)
    (P : PtB HI FHI q (.cons (.int 1) (Rc.val c))) :
    RunA 𝔽 recNav q (48 * W + 49) (fun q' => Cst q' ∧ Keep 8 q q' ∧
      PtB HI FHI q' (flV c.mask)) := by
  have e : Rc.val c = .cons (MVal.ofList c.msgs) (.cons (flV c.dep)
      (.cons (MVal.ofList c.opens) (.cons (flV c.mask) .nil))) := rfl
  have b : lz (MVal.ofList c.msgs) ≤ W ∧ lz (flV c.dep) ≤ W ∧ lz (MVal.ofList c.opens) ≤ W := by
    rw [e] at hW
    simp only [lz_cons] at hW
    omega
  have h1 : lz (MVal.int 1 : MVal 𝔼) = 2 := rfl
  unfold recNav
  refine seqA' (k1 := 36) (k2 := 48 * W + 13)
    ((cdrB hc P).mono (by rw [h1]) fun _ h => h) ?_ (by omega)
  rintro q1 ⟨c1, k1, P1⟩
  rw [e] at P1
  refine seqA' (k1 := 16 * W + 4) (k2 := 32 * W + 9)
    ((cdrB c1 P1).mono (by omega) fun _ h => h) ?_ (by omega)
  rintro q2 ⟨c2, k2, P2⟩
  refine seqA' (k1 := 16 * W + 4) (k2 := 16 * W + 5)
    ((cdrB c2 P2).mono (by omega) fun _ h => h) ?_ (by omega)
  rintro q3 ⟨c3, k3, P3⟩
  refine seqA' (k1 := 16 * W + 4) (k2 := 1)
    ((cdrB c3 P3).mono (by omega) fun _ h => h) ?_ (by omega)
  rintro q4 ⟨c4, k4, P4⟩
  refine (carB c4 P4).mono le_rfl ?_
  rintro q5 ⟨c5, k5, P5⟩
  exact ⟨c5, k1.trans (k2.trans (k3.trans (k4.trans k5))), P5⟩

/-- The `KR` loop. -/
structure KrL (HI FHI n N : ℕ) (a a' : A 𝔼) : Prop where
  v : ∀ i, i < 3 ∨ 100 ≤ i → a'.v i = a.v i
  h : ∀ z, ¬ (HI + 4 * n ≤ z ∧ z < HI + 4 * n + n) → a'.h z = a.h z
  fh : ∀ y, ¬ (FHI + N ≤ y ∧ y < FHI + 2 * N) → a'.fh y = a.fh y
  s : a'.s = a.s
  fs : a'.fs = a.fs
  j : a'.j = a.j

theorem krLoop_run {HI FHI : ℕ} (S : Sz D W) {a : A 𝔼} (hc : Cst a) (b : Bs HI FHI D a)
    (n107 : a.v 107 = (D.n : ℤ)) (lam : ∃ y < FHI, a.v 104 = hA y ∧ a.fh y = D.lam)
    (C R : Fin D.n → Option (Fin D.m → 𝔼))
    (hC : ∀ j : Fin D.n, PVec FHI a (HI + 0 * D.n + j) (HI + 1 * D.n + j) (C j))
    (hR : ∀ j : Fin D.n, PVec FHI a (HI + 2 * D.n + j) (HI + 3 * D.n + j) (R j))
    (h0 : ∀ j < D.n, a.h (HI + 4 * D.n + j) = 0) :
    RunA 𝔽 (mov 61 133 ;; forUp 45 107 krStep) a (W * (D.m * 11 + 40) + 10) (fun a' => Cst a' ∧
      KrL HI FHI D.n (D.n * D.m) a a' ∧
      ∀ j : Fin D.n, OVec a' (HI + 4 * D.n + j) (FHI + D.n * D.m + j * D.m)
        (keyOf D.lam (C j) (R j))) := by
  obtain ⟨ylam, hylam, e104, elam⟩ := lam
  set N := D.n * D.m with hN
  have hn := S.n
  refine seqA' (k1 := 1) (k2 := W * (D.m * 11 + 40) + 9) (mov_run hc 61 133) ?_ (by omega)
  rintro a1 rfl
  set a1 := a.setv 61 (a.v 133) with ha1
  have c1 : Cst a1 := hc.setv (by omega) _
  set J : ℕ → A 𝔼 → Prop := fun t q => Cst q ∧ q.v 45 = (t : ℤ) ∧
    q.v 61 = hA (FHI + N + t * D.m) ∧ KrL HI FHI D.n N a q ∧
    (∀ j : Fin D.n, (j : ℕ) < t → OVec q (HI + 4 * D.n + j) (FHI + N + j * D.m)
      (keyOf D.lam (C j) (R j))) ∧
    (∀ j < D.n, t ≤ j → q.h (HI + 4 * D.n + j) = 0) with hJ
  refine forUp_run (k := D.m * 11 + 37) D.n J (by omega) ?_ ?_ ?_ ?_
    (K := W * (D.m * 11 + 40) + 9)
    (by have := Nat.mul_le_mul_right (D.m * 11 + 40) hn
        have e : D.n * (D.m * 11 + 37 + 3) = D.n * (D.m * 11 + 40) := by ring
        omega)
  · refine ⟨c1.setv (by omega) _, by simp, ?_, ⟨fun i hi => ?_, fun _ _ => rfl,
      fun _ _ => rfl, rfl, rfl, rfl⟩, fun j hj => by omega, fun j hj _ => h0 j hj⟩
    · rw [setv_ne (by omega)]
      have : a1.v 61 = a.v 133 := by simp [ha1]
      rw [this, b.kr, Nat.zero_mul, Nat.add_zero]
    · rw [setv_ne (by omega), setv_ne (by omega)]
  · rintro t _ q ⟨cq, h45, _, k, _⟩
    exact ⟨cq, h45, (k.v 107 (by omega)).trans n107⟩
  rotate_left
  · rintro q ⟨cq, _, _, k, hdone, _⟩
    exact ⟨cq, k, fun j => hdone j j.isLt⟩
  intro t ht q ⟨cq, h45, h61, k, hdone, hzero⟩
  set j : Fin D.n := ⟨t, ht⟩ with hj
  have rowle : t * D.m + D.m ≤ N := by
    have h2 := Nat.mul_le_mul_right D.m (show t + 1 ≤ D.n by omega)
    rw [Nat.succ_mul] at h2; exact h2
  -- what every branch has to establish before the row pointer is advanced
  have finish : ∀ r : A 𝔼, Cst r → (∀ i, i < 3 ∨ i = 45 ∨ i = 61 ∨ 100 ≤ i → r.v i = q.v i) →
      (∀ z, z ≠ HI + 4 * D.n + t → r.h z = q.h z) →
      (∀ y, ¬ (FHI + N + t * D.m ≤ y ∧ y < FHI + N + t * D.m + D.m) → r.fh y = q.fh y) →
      r.s = q.s → r.fs = q.fs → r.j = q.j →
      OVec r (HI + 4 * D.n + t) (FHI + N + t * D.m) (keyOf D.lam (C j) (R j)) →
      RunA 𝔽 (vadd 61 61 136) r 1 (fun a' => Cst a' ∧ a'.v 45 = (t : ℤ) ∧
        J (t + 1) (a'.setv 45 ((t : ℤ) + 1))) := by
    intro r cr rv rh rfh rs rfs rj ov
    have r61 : r.v 61 = hA (FHI + N + t * D.m) := (rv 61 (by omega)).trans h61
    have r136 : r.v 136 = 4 * (D.m : ℤ) := by
      rw [rv 136 (by omega), k.v 136 (by omega)]; exact b.m4
    refine lastA (a' := r.setv 61 (hA (FHI + N + (t + 1) * D.m))) rfl
      (by rw [e_vadd, r61, r136, ← hA_add]
          congr 3
          rw [show FHI + N + t * D.m + D.m = FHI + N + (t + 1) * D.m by ring]) ?_
    set r' := r.setv 61 (hA (FHI + N + (t + 1) * D.m)) with hr'
    have cr' : Cst r' := cr.setv (by omega) _
    have e45 : r'.v 45 = (t : ℤ) := (setv_ne (by omega)).trans ((rv 45 (by omega)).trans h45)
    refine ⟨cr', e45, cr'.setv (by omega) _, by simp, ?_,
      ⟨fun i hi => ?_, fun z hz => ?_, fun y hy => ?_, rs.trans k.s, rfs.trans k.fs,
        rj.trans k.j⟩, fun i hi => ?_, fun i hi hti => ?_⟩
    · rw [setv_ne (by omega)]; simp [hr']
    · rw [setv_ne (by omega), setv_ne (by omega), rv i (by omega)]; exact k.v i hi
    · show r.h z = a.h z
      rw [rh z (by omega)]; exact k.h z hz
    · show r.fh y = a.fh y
      rw [rfh y (by omega)]; exact k.fh y hy
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
      · have eh : r.h (HI + 4 * D.n + i) = q.h (HI + 4 * D.n + i) := rh _ (by omega)
        rcases hdone i h with ⟨e, z⟩ | ⟨x, e, z, v⟩
        · exact Or.inl ⟨e, eh.trans z⟩
        · refine Or.inr ⟨x, e, eh.trans z, fun s => ?_⟩
          have h2 := Nat.mul_le_mul_right D.m (show (i : ℕ) + 1 ≤ t by omega)
          rw [Nat.succ_mul] at h2
          have := s.isLt
          show r.fh _ = _
          rw [rfh _ (by omega)]; exact v s
      · obtain rfl : i = j := Fin.ext h
        exact ov
    · show r.h _ = 0
      rw [rh _ (by omega)]; exact hzero i hi (by omega)
  unfold krStep
  have h123 : q.v 123 = hA (HI + 0 * D.n) := (k.v 123 (by omega)).trans b.cdf
  have cell : q.h (HI + 4 * D.n + t) = 0 := hzero t ht le_rfl
  have lowh : ∀ z, z < HI + 4 * D.n → q.h z = a.h z := fun z hz => k.h z (by omega)
  have lowf : ∀ y, y < FHI → q.fh y = a.fh y := fun y hy => k.fh y (by omega)
  refine seqA' (k1 := D.m * 11 + 36) (k2 := 1)
    (Q1 := fun r => Cst r ∧ (∀ i, i < 3 ∨ i = 45 ∨ i = 61 ∨ 100 ≤ i → r.v i = q.v i) ∧
      (∀ z, z ≠ HI + 4 * D.n + t → r.h z = q.h z) ∧
      (∀ y, ¬ (FHI + N + t * D.m ≤ y ∧ y < FHI + N + t * D.m + D.m) → r.fh y = q.fh y) ∧
      r.s = q.s ∧ r.fs = q.fs ∧ r.j = q.j ∧
      OVec r (HI + 4 * D.n + t) (FHI + N + t * D.m) (keyOf D.lam (C j) (R j))) ?_
    (fun r ⟨x1, x2, x3, x4, x5, x6, x7, x8⟩ => finish r x1 x2 x3 x4 x5 x6 x7 x8) le_rfl
  refine seqA' (k1 := 4) (k2 := D.m * 11 + 32)
    (aget_run (𝔽 := 𝔽) cq (d := 55) (base := 123) (j := 45) (by omega) (by omega) h123 h45)
    ?_ (by omega)
  rintro q1 hq1
  have f1 : BodyF q q1 := by
    subst hq1
    exact ((BodyF.rfl' q).setv (by omega) (by omega) _).setv (by omega) (by omega) _
  have e55 : q1.v 55 = a.h (HI + 0 * D.n + j) := by
    subst hq1
    show _ = a.h (HI + 0 * D.n + t)
    rw [← lowh _ (by omega)]; simp
  have d1 := f1.cst cq
  have v1 : ∀ i, i < 3 ∨ i = 45 ∨ i = 61 ∨ 100 ≤ i → q1.v i = q.v i := fun i hi =>
    f1.v i (by omega)
  have nothing : ∀ r : A 𝔼, Cst r → (∀ i, i < 3 ∨ i = 45 ∨ i = 61 ∨ 100 ≤ i → r.v i = q.v i) →
      r.h = q.h → r.fh = q.fh → r.s = q.s → r.fs = q.fs → r.j = q.j →
      keyOf D.lam (C j) (R j) = none →
      Cst r ∧ (∀ i, i < 3 ∨ i = 45 ∨ i = 61 ∨ 100 ≤ i → r.v i = q.v i) ∧
      (∀ z, z ≠ HI + 4 * D.n + t → r.h z = q.h z) ∧
      (∀ y, ¬ (FHI + N + t * D.m ≤ y ∧ y < FHI + N + t * D.m + D.m) → r.fh y = q.fh y) ∧
      r.s = q.s ∧ r.fs = q.fs ∧ r.j = q.j ∧
      OVec r (HI + 4 * D.n + t) (FHI + N + t * D.m) (keyOf D.lam (C j) (R j)) := by
    intro r cr rv rh rfh rs rfs rj e
    exact ⟨cr, rv, fun _ _ => by rw [rh], fun _ _ => by rw [rfh], rs, rfs, rj,
      Or.inl ⟨e, by rw [rh]; exact cell⟩⟩
  rcases hC j with ⟨eC, hC0⟩ | ⟨xC, yC, eC, hC1, hCp, hCy, hCv⟩
  · refine (ifA (k := D.m * 11 + 30) (fun h => ?_) (fun _ => ?_)).mono (by omega) fun _ h => h
    · rw [d1.z, e55, hC0] at h; omega
    refine skipA ⟨d1, nothing q1 d1 v1 f1.h f1.fh f1.s f1.fs f1.j ?_⟩
    rw [eC]; rfl
  refine (ifA (k := D.m * 11 + 30) (fun _ => ?_) (fun h => ?_)).mono (by omega) fun _ h => h
  swap
  · rw [d1.z, e55, hC1] at h; omega
  have h125 : q1.v 125 = hA (HI + 2 * D.n) := by
    rw [v1 125 (by omega), k.v 125 (by omega)]; exact b.rhf
  have h45_1 : q1.v 45 = (t : ℤ) := (v1 45 (by omega)).trans h45
  refine seqA' (k1 := 4) (k2 := D.m * 11 + 26)
    (aget_run (𝔽 := 𝔽) d1 (d := 55) (base := 125) (j := 45) (by omega) (by omega) h125 h45_1)
    ?_ (by omega)
  rintro q2 hq2
  have f2 : BodyF q1 q2 := by
    subst hq2
    exact ((BodyF.rfl' q1).setv (by omega) (by omega) _).setv (by omega) (by omega) _
  have e55' : q2.v 55 = a.h (HI + 2 * D.n + j) := by
    subst hq2
    show _ = a.h (HI + 2 * D.n + t)
    rw [← lowh _ (by omega), ← f1.h]; simp
  have d2 := f2.cst d1
  have v2 : ∀ i, i < 3 ∨ i = 45 ∨ i = 61 ∨ 100 ≤ i → q2.v i = q.v i := fun i hi =>
    (f2.v i (by omega)).trans (v1 i hi)
  have h2h : q2.h = q.h := f2.h.trans f1.h
  have h2f : q2.fh = q.fh := f2.fh.trans f1.fh
  rcases hR j with ⟨eR, hR0⟩ | ⟨xR, yR, eR, hR1, hRp, hRy, hRv⟩
  · refine (ifA (k := D.m * 11 + 24) (fun h => ?_) (fun _ => ?_)).mono (by omega) fun _ h => h
    · rw [d2.z, e55', hR0] at h; omega
    refine skipA ⟨d2, nothing q2 d2 v2 h2h h2f (f2.s.trans f1.s) (f2.fs.trans f1.fs)
      (f2.j.trans f1.j) ?_⟩
    rw [eC, eR]; rfl
  refine (ifA (k := D.m * 11 + 24) (fun _ => ?_) (fun h => ?_)).mono (by omega) fun _ h => h
  swap
  · rw [d2.z, e55', hR1] at h; omega
  have h127 : q2.v 127 = hA (HI + 4 * D.n) := by
    rw [v2 127 (by omega), k.v 127 (by omega)]; exact b.krf
  have h45_2 : q2.v 45 = (t : ℤ) := (v2 45 (by omega)).trans h45
  refine seqA' (k1 := 4) (k2 := D.m * 11 + 20)
    (aset_run (𝔽 := 𝔽) d2 (base := 127) (j := 45) (src := 1) (k := t) (by omega) (by omega)
      h127 h45_2) ?_ (by omega)
  rintro q3 rfl
  set q3 : A 𝔼 := { q2.setv 57 (hA (HI + 4 * D.n + t)) with
    h := Function.update q2.h (HI + 4 * D.n + t) (q2.v 1) } with hq3
  have v3 : ∀ i, i ≠ 57 → q3.v i = q2.v i := fun i h => Function.update_of_ne h _ _
  have d3 : Cst q3 := ⟨(v3 0 (by omega)).trans d2.z, (v3 1 (by omega)).trans d2.o,
    (v3 2 (by omega)).trans d2.f⟩
  have h3h : q3.h = Function.update q.h (HI + 4 * D.n + t) 1 := by
    show Function.update q2.h _ (q2.v 1) = _
    rw [d2.o, h2h]
  have h124 : q3.v 124 = hA (HI + 1 * D.n) := by
    rw [v3 124 (by omega), v2 124 (by omega), k.v 124 (by omega)]; exact b.cdp
  have h45_3 : q3.v 45 = (t : ℤ) := (v3 45 (by omega)).trans h45_2
  have eCp : q3.h (HI + 1 * D.n + t) = hA yC := by
    rw [h3h, Function.update_of_ne (by omega), lowh _ (by omega)]; exact hCp
  refine seqA' (k1 := 4) (k2 := D.m * 11 + 16)
    (aget_run (𝔽 := 𝔽) d3 (d := 56) (base := 124) (j := 45) (by omega) (by omega) h124 h45_3)
    ?_ (by omega)
  rintro q4 rfl
  rw [eCp]
  set q4 := (q3.setv 57 (hA (HI + 1 * D.n + t))).setv 56 (hA yC) with hq4
  have d4 : Cst q4 := (d3.setv (by omega) _).setv (by omega) _
  have v4 : ∀ i, i ≠ 56 → i ≠ 57 → q4.v i = q3.v i := fun i p r =>
    (setv_ne p).trans (setv_ne r)
  have h126 : q4.v 126 = hA (HI + 3 * D.n) := by
    rw [v4 126 (by omega) (by omega), v3 126 (by omega), v2 126 (by omega),
      k.v 126 (by omega)]; exact b.rhp
  have h45_4 : q4.v 45 = (t : ℤ) := (v4 45 (by omega) (by omega)).trans h45_3
  have eRp : q4.h (HI + 3 * D.n + t) = hA yR := by
    show q3.h _ = _
    rw [h3h, Function.update_of_ne (by omega), lowh _ (by omega)]; exact hRp
  refine seqA' (k1 := 4) (k2 := D.m * 11 + 12)
    (aget_run (𝔽 := 𝔽) d4 (d := 58) (base := 126) (j := 45) (by omega) (by omega) h126 h45_4)
    ?_ (by omega)
  rintro q5 rfl
  rw [eRp]
  set q5 := (q4.setv 57 (hA (HI + 3 * D.n + t))).setv 58 (hA yR) with hq5
  have d5 : Cst q5 := (d4.setv (by omega) _).setv (by omega) _
  have v5 : ∀ i, i ≠ 57 → i ≠ 58 → q5.v i = q4.v i := fun i p r =>
    (setv_ne r).trans (setv_ne p)
  refine seqA' (k1 := 1) (k2 := D.m * 11 + 11) (mov_run d5 60 61) ?_ (by omega)
  rintro q6 rfl
  set q6 := q5.setv 60 (q5.v 61) with hq6
  have d6 : Cst q6 := d5.setv (by omega) _
  have e61 : q5.v 61 = hA (FHI + N + t * D.m) := by
    rw [v5 61 (by omega) (by omega), v4 61 (by omega) (by omega), v3 61 (by omega),
      v2 61 (by omega)]; exact h61
  have e136 : q6.v 136 = 4 * (D.m : ℤ) := by
    rw [setv_ne (by omega), v5 136 (by omega) (by omega), v4 136 (by omega) (by omega),
      v3 136 (by omega), v2 136 (by omega), k.v 136 (by omega)]
    exact b.m4
  set q7 := q6.setv 62 (hA (FHI + N + t * D.m + D.m)) with hq7
  refine stepA (k := D.m * 11 + 10) (a' := q7) rfl
    (by have : q6.v 60 = hA (FHI + N + t * D.m) := by simp [hq6, e61]
        rw [e_vadd, this, e136, ← hA_add]) ?_ |>.mono (by omega) fun _ h => h
  have d7 : Cst q7 := d6.setv (by omega) _
  have v7 : ∀ i, i ≠ 56 → i ≠ 57 → i ≠ 58 → i ≠ 60 → i ≠ 62 → q7.v i = q2.v i := by
    intro i p1 p2 p3 p4 p5
    rw [setv_ne p5, setv_ne p4, v5 i p2 p3, v4 i p1 p2, v3 i p2]
  have h7h : q7.h = Function.update q.h (HI + 4 * D.n + t) 1 := h3h
  have h7f : q7.fh = q.fh := h2f
  refine (krRow_run (𝔽 := 𝔽) ylam D.lam D.m q7 yC yR (FHI + N + t * D.m) d7 ?_ ?_ ?_
    (by simp [hq7]) ?_ ?_ (by omega) (by omega) (by omega)).mono (by omega) ?_
  · rw [setv_ne (by omega), setv_ne (by omega), v5 56 (by omega) (by omega)]
    simp [hq4]
  · rw [setv_ne (by omega), setv_ne (by omega)]
    simp [hq5]
  · rw [setv_ne (by omega)]
    simp [hq6, e61]
  · rw [v7 104 (by omega) (by omega) (by omega) (by omega) (by omega), v2 104 (by omega),
      k.v 104 (by omega)]
    exact e104
  · rw [h7f, lowf _ hylam]; exact elam
  rintro r ⟨dr, kf, hvals⟩
  refine ⟨dr, fun i hi => ?_, fun z hz => ?_, fun y hy => ?_,
    kf.s.trans (show q2.s = q.s from f2.s.trans f1.s),
    kf.fs.trans (show q2.fs = q.fs from f2.fs.trans f1.fs),
    kf.j.trans (show q2.j = q.j from f2.j.trans f1.j),
    Or.inr ⟨xC - D.lam • xR, by rw [eC, eR]; rfl, ?_, fun i => ?_⟩⟩
  · rw [kf.v i (by omega) (by omega) (by omega),
      v7 i (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact v2 i hi
  · rw [kf.h, h7h, Function.update_of_ne hz]
  · rw [kf.fh y hy, h7f]
  · rw [kf.h, h7h, Function.update_self]
  · have := i.isLt
    rw [hvals i this, h7f, lowf _ (by omega), lowf _ (by omega), hCv i, hRv i]
    rfl

theorem tables_run (S : Sz D W) (hO : O.Cdep = orcC D) (hR : O.Rhat = orcR D) {a0 a : A 𝔼}
    (I : Init D a0) (P : Parsed D a) (Sm : Same4 a0 a) (B : A 𝔼) (hB : Based D a B)
    (e107 : a.v 107 = (D.n : ℤ)) (e109 : a.v 109 = ((D.n + 1 : ℕ) : ℤ)) :
    RunA 𝔽 tablesBlk B (80 * W ^ 3) (fun a' =>
      Inv (setupHI D) (setupFHI D) D O (∅, fun _ => none) a') := by
  set HI := setupHI D with hHI
  set FHI := setupFHI D with hFHI
  have hw := S.w
  have hn := S.n
  have hsz := S.inp
  have hc := hB.c
  have b := hB.b
  have hv := hB.v
  have Bh : B.h = a0.h := hB.same.h.trans Sm.h
  have zero : ∀ x, HI ≤ x → B.h x = 0 := fun x hx => by rw [Bh]; exact I.zero x hx
  have Bs0 : B.s = fun _ => 0 := (hB.same.s.trans Sm.s).trans I.z.1
  have Bfs0 : B.fs = fun _ => 0 := (hB.same.fs.trans Sm.fs).trans I.z.2
  have B107 : B.v 107 = (D.n : ℤ) := (hv 107 (by omega)).trans e107
  -- the globals at `B`
  have mv : ∀ {g : ℕ} {u : MVal 𝔼}, 100 ≤ g → g + 1 < 108 ∨ (109 ≤ g ∧ g + 1 < 120) →
      GPb HI FHI a g u → GPb HI FHI B g u := fun h1 h2 G =>
    G.move (hv _ (by omega)) (hv _ (by omega)) hB.same.h hB.same.fh
  have Gdep : GPb HI FHI B 112 (MVal.ofList D.depL) := mv (by omega) (by omega) P.dep
  have Grec : GPb HI FHI B 114 (MVal.ofList D.recL) := mv (by omega) (by omega) P.rec_
  have hdep : lz (MVal.ofList D.depL) ≤ W ∧ lz (MVal.ofList D.recL) ≤ W := by
    have e : D.inpV = .cons D.parV (.cons (.int D.i) (.cons (.cons D.inV (.cons D.Rv
        (.cons (MVal.ofList D.inst) (.cons (MVal.ofList D.depL)
          (.cons (MVal.ofList D.recL) .nil))))) .nil)) := rfl
    rw [e] at hsz
    simp only [lz_cons] at hsz
    omega
  have hm2 : D.m ≤ 2 * W ^ 2 := by
    have := m_le S
    have h1 : (W + 1) * W = W ^ 2 + W := by ring
    have h2 : W ≤ W ^ 2 := Nat.le_self_pow (by omega) W
    omega
  unfold tablesBlk
  have e3 : W ^ 3 = W * W ^ 2 := by ring
  have x1 : 20 * W ≤ W ^ 2 := by
    rw [pow_two]; exact Nat.mul_le_mul_right _ hw
  have x2 : 20 * W ^ 2 ≤ W ^ 3 := by rw [e3]; exact Nat.mul_le_mul_right _ hw
  have costTab : ∀ kn, kn ≤ 48 * W + 49 →
      W * (W * (16 * W + 10) + 16 * W + kn + 60) + 10 ≤ 21 * W ^ 3 := by
    intro kn hkn
    have h1 : W * (16 * W + 10) + 16 * W + kn + 60 ≤ 20 * W ^ 2 := by
      have e : W * (16 * W + 10) = 16 * W ^ 2 + 10 * W := by ring
      omega
    have h2 := Nat.mul_le_mul_left W h1
    have e : W * (20 * W ^ 2) = 20 * W ^ 3 := by ring
    omega
  refine seqA' (k1 := 21 * W ^ 3) (k2 := 59 * W ^ 3)
    ((tabLoop_run (𝔽 := 𝔽) (HI := HI) (FHI := FHI) (W := W) (m := D.m) (n := D.n)
      (β := List 𝔼) (val := flV) (fl := id) hc D.dep (g := 112) (bf := 123) (bp := 124)
      (xf := HI + 0 * D.n) (xp := HI + 1 * D.n) (kn := 36) (nav := cdr) hw hn (by omega)
      Gdep hdep.1 ?_ ?_ b.cdf b.cdp (by omega) (by omega) B107 hB.m (by omega) (by omega)
      (fun k _ => zero _ (by omega))).mono (costTab 36 (by omega)) fun _ h => h) ?_ (by omega)
  · intro l hl
    have h1 := lz_mem _ _ (List.mem_map_of_mem (f := fun o => optV (o.map flV)) hl)
    have h2 : lz (optV (some (flV l)) : MVal 𝔼) = 1 + 2 + lz (flV l) := by
      show lz (MVal.cons (.int 1) (flV l)) = _
      rw [lz_cons]; rfl
    have h3 : lz (MVal.ofList (D.dep.map fun o => optV (o.map flV))) ≤ W := hdep.1
    simp only [Option.map_some] at h1
    show lz (flV l) ≤ W
    omega
  · intro l _ q cq Pq
    refine (cdrB (𝔽 := 𝔽) cq Pq).mono ?_ fun _ h => h
    show 16 * 2 + 4 ≤ 36
    omega
  rintro q1 ⟨c1, t1, cd1⟩
  have Grec1 : GPb HI FHI q1 114 (MVal.ofList D.recL) :=
    Grec.above (t1.v 114 (by omega)) (t1.v 115 (by omega))
      (fun x hx => t1.h x (by omega) (by omega)) t1.fh
  have recsz : ∀ c, some c ∈ D.recs → lz (Rc.val c) ≤ W := by
    intro c hc'
    have h1 := lz_mem _ _ (List.mem_map_of_mem (f := fun o => optV (o.map Rc.val)) hc')
    have h2 : lz (optV (some (Rc.val c)) : MVal 𝔼) = 1 + 2 + lz (Rc.val c) := by
      show lz (MVal.cons (.int 1) (Rc.val c)) = _
      rw [lz_cons]; rfl
    have h3 : lz (MVal.ofList (D.recs.map fun o => optV (o.map Rc.val))) ≤ W := hdep.2
    simp only [Option.map_some] at h1
    omega
  refine seqA' (k1 := 21 * W ^ 3) (k2 := 38 * W ^ 3)
    ((tabLoop_run (𝔽 := 𝔽) (HI := HI) (FHI := FHI) (W := W) (m := D.m) (n := D.n)
      (β := Rc 𝔼) (val := Rc.val) (fl := Rc.mask) c1 D.recs (g := 114) (bf := 125) (bp := 126)
      (xf := HI + 2 * D.n) (xp := HI + 3 * D.n) (kn := 48 * W + 49) (nav := recNav) hw hn
      (by omega) Grec1 hdep.2 ?_ ?_ ((t1.v 125 (by omega)).trans b.rhf)
      ((t1.v 126 (by omega)).trans b.rhp) (by omega) (by omega)
      ((t1.v 107 (by omega)).trans B107) ((t1.v 108 (by omega)).trans hB.m) (by omega)
      (by omega)
      (fun k hk => by
        rw [t1.h _ (by omega) (by omega)]; exact zero _ (by omega))).mono
      (costTab _ le_rfl) fun _ h => h) ?_ (by omega)
  · intro c hc'
    have h1 := recsz c hc'
    have e : Rc.val c = .cons (MVal.ofList c.msgs) (.cons (flV c.dep)
        (.cons (MVal.ofList c.opens) (.cons (flV c.mask) .nil))) := rfl
    rw [e] at h1
    simp only [lz_cons] at h1
    omega
  · intro c hc' q cq Pq
    exact recNav_run cq (recsz c hc') Pq
  rintro q2 ⟨c2, t2, rh2⟩
  have v2 : ∀ i, i < 3 ∨ (39 ≤ i ∧ i ≠ 45 ∧ i ≠ 57) → q2.v i = B.v i := fun i hi =>
    (t2.v i hi).trans (t1.v i hi)
  have h2 : ∀ z, z < HI ∨ HI + 4 * D.n ≤ z → q2.h z = B.h z := fun z hz => by
    rw [t2.h z (by omega) (by omega), t1.h z (by omega) (by omega)]
  have fh2 : q2.fh = B.fh := t2.fh.trans t1.fh
  have b2 : Bs HI FHI D q2 := by
    have p : ∀ i, 100 ≤ i → q2.v i = B.v i := fun i hi => v2 i (by omega)
    exact ⟨(p _ (by omega)).trans b.kf, (p _ (by omega)).trans b.kp,
      (p _ (by omega)).trans b.zb, (p _ (by omega)).trans b.cdf,
      (p _ (by omega)).trans b.cdp, (p _ (by omega)).trans b.rhf,
      (p _ (by omega)).trans b.rhp, (p _ (by omega)).trans b.krf,
      (p _ (by omega)).trans b.u, (p _ (by omega)).trans b.z,
      (p _ (by omega)).trans b.cf, (p _ (by omega)).trans b.ktf,
      (p _ (by omega)).trans b.c, (p _ (by omega)).trans b.kr,
      (p _ (by omega)).trans b.kt, (p _ (by omega)).trans b.out,
      (p _ (by omega)).trans b.m4, (p _ (by omega)).trans b.l4⟩
  -- the globals at `q2`
  have G2 : ∀ {g : ℕ} {u : MVal 𝔼}, 100 ≤ g → g + 1 < 108 ∨ (109 ≤ g ∧ g + 1 < 120) →
      GPb HI FHI a g u → GPb HI FHI q2 g u := fun h1 hg G =>
    (mv h1 hg G).above (v2 _ (by omega)) (v2 _ (by omega)) (fun x hx => h2 x (Or.inl hx)) fh2
  have gl : Gl HI FHI D q2 := by
    refine ⟨G2 (by omega) (by omega) P.par, G2 (by omega) (by omega) P.mks, ?_, ?_, ?_, ?_, ?_,
      ?_, G2 (by omega) (by omega) P.inst, G2 (by omega) (by omega) P.dep,
      G2 (by omega) (by omega) P.rec_⟩
    · obtain ⟨y, hy, p, e⟩ := P.lam
      refine ⟨y, hy, ?_, ?_⟩
      · rw [v2 104 (by omega), hv 104 (by omega)]; exact p
      · rw [fh2, hB.same.fh]; exact e
    · rw [v2 105 (by omega), hv 105 (by omega)]; exact P.ell
    · rw [v2 106 (by omega), hv 106 (by omega)]; exact P.i
    · exact (v2 107 (by omega)).trans B107
    · exact (v2 108 (by omega)).trans hB.m
    · rw [v2 109 (by omega), hv 109 (by omega)]; exact e109
  have cd2 : ∀ j : Fin D.n, PVec FHI q2 (HI + 0 * D.n + j) (HI + 1 * D.n + j) (orcC D j) := by
    intro j
    have hj := j.isLt
    have := cd1 j hj
    simp only [Option.map_id, id_eq] at this
    have e1 : q2.h (HI + 0 * D.n + j) = q1.h (HI + 0 * D.n + j) := t2.h _ (by omega) (by omega)
    have e2 : q2.h (HI + 1 * D.n + j) = q1.h (HI + 1 * D.n + j) := t2.h _ (by omega) (by omega)
    rcases this with ⟨e, z⟩ | ⟨x, y, e, z, p, bnd, r⟩
    · exact Or.inl ⟨e, e1.trans z⟩
    · exact Or.inr ⟨x, y, e, e1.trans z, e2.trans p, bnd, fun i => by rw [t2.fh]; exact r i⟩
  have rh2' : ∀ j : Fin D.n, PVec FHI q2 (HI + 2 * D.n + j) (HI + 3 * D.n + j) (orcR D j) :=
    fun j => rh2 j j.isLt
  have costKr : W * (D.m * 11 + 40) + 10 ≤ 38 * W ^ 3 := by
    have h1 : D.m * 11 + 40 ≤ 23 * W ^ 2 := by omega
    have h3 := Nat.mul_le_mul_left W h1
    have e : W * (23 * W ^ 2) = 23 * W ^ 3 := by ring
    omega
  refine (krLoop_run (𝔽 := 𝔽) S c2 b2 gl.n gl.lam (orcC D) (orcR D) cd2 rh2'
    (fun j hj => by rw [h2 _ (by omega)]; exact zero _ (by omega))).mono costKr ?_
  rintro q3 ⟨c3, k3, kr3⟩
  have gl3 : Gl HI FHI D q3 := gl.agr ⟨fun x hx => k3.h x (by omega),
    fun y hy => k3.fh y (by omega), fun g hg _ => k3.v g (Or.inr hg)⟩
  have b3 : Bs HI FHI D q3 := by
    have p : ∀ i, 100 ≤ i → q3.v i = q2.v i := fun i hi => k3.v i (Or.inr hi)
    exact ⟨(p _ (by omega)).trans b2.kf, (p _ (by omega)).trans b2.kp,
      (p _ (by omega)).trans b2.zb, (p _ (by omega)).trans b2.cdf,
      (p _ (by omega)).trans b2.cdp, (p _ (by omega)).trans b2.rhf,
      (p _ (by omega)).trans b2.rhp, (p _ (by omega)).trans b2.krf,
      (p _ (by omega)).trans b2.u, (p _ (by omega)).trans b2.z,
      (p _ (by omega)).trans b2.cf, (p _ (by omega)).trans b2.ktf,
      (p _ (by omega)).trans b2.c, (p _ (by omega)).trans b2.kr,
      (p _ (by omega)).trans b2.kt, (p _ (by omega)).trans b2.out,
      (p _ (by omega)).trans b2.m4, (p _ (by omega)).trans b2.l4⟩
  have z3 : ∀ x, HI + 5 * D.n ≤ x → q3.h x = 0 := fun x hx => by
    rw [k3.h x (by omega), h2 x (Or.inr (by omega))]; exact zero x (by omega)
  refine ⟨c3, ⟨?_, ?_⟩, ⟨⟨c3, gl3⟩, b3, fun j => ?_, fun j => ?_⟩, ⟨fun j => ?_, fun j => ?_⟩⟩
  · exact (k3.s.trans (t2.s.trans t1.s)).trans Bs0
  · exact (k3.fs.trans (t2.fs.trans t1.fs)).trans Bfs0
  · have hj := j.isLt
    have e1 : q3.h (HI + 0 * D.n + j) = q2.h (HI + 0 * D.n + j) := k3.h _ (by omega)
    have e2 : q3.h (HI + 1 * D.n + j) = q2.h (HI + 1 * D.n + j) := k3.h _ (by omega)
    rw [hO]
    rcases cd2 j with ⟨e, z⟩ | ⟨x, y, e, z, p, bnd, r⟩
    · exact Or.inl ⟨e, e1.trans z⟩
    · refine Or.inr ⟨x, y, e, e1.trans z, e2.trans p, bnd, fun i => ?_⟩
      have := i.isLt
      rw [k3.fh _ (by omega)]; exact r i
  · unfold Orc.kraw
    rw [hO, hR]
    exact kr3 j
  · have := j.isLt
    rw [z3 _ (by omega), if_neg (Finset.notMem_empty _)]
  · have := j.isLt
    exact Or.inl ⟨rfl, z3 _ (by omega)⟩

end RoundOptVSS.Supplement.DevLC
end

section
/-! The machine from the relocated input to the flag `41`. -/

namespace RoundOptVSS.Supplement.DevLC

open RoundOptVSS RoundOptVSS.Supplement

variable {𝔽 𝔼 : Type} [Field 𝔽] [Field 𝔼] [Algebra 𝔽 𝔼]

def countsBlk : Blk :=
  load 102 ;; count ;; mov 107 22 ;; vadd 109 107 1 ;; load 110 ;; count

def mainBlk (cOut cS : Program) : Blk :=
  parseBlk ;; countsBlk ;;
    Blk.ifLt 22 109 (vconst 41 0)
      (Blk.ifLt 109 22 (vconst 41 0) (basesBlk ;; tablesBlk ;; protoBlk cOut cS))

abbrev mainK (W B : ℕ) : ℕ := 300 * W ^ 3 + protoK W B

/-- What the machine computes. -/
structure Done (D : Data 𝔼) (hh : ℕ) (res : Option (Fin hh → 𝔼)) (a : A 𝔼) : Prop where
  c : Cst a
  flag : a.v 41 = otag res
  some : ∀ r, res = Option.some r → a.v 81 = (hh : ℤ) ∧
    a.v 135 = hA (setupFHI D + 3 * (D.n * D.m)) ∧
    ∀ i : Fin hh, a.fh (setupFHI D + 3 * (D.n * D.m) + i) = r i

variable {D : Data 𝔼} {W B hh : ℕ} {cOut cS : Program}

theorem mainBlk_run {a : A 𝔼} (I : Init D a) (hW : 20 ≤ W) (hinp : lz D.inpV ≤ W)
    (hn : D.n ≤ W) (hell : D.ℓ ≤ W) (hmp : D.mpar.length = D.n) (hhW : hh ≤ W)
    (O : Orc D hh) (hC : O.Cdep = orcC D) (hR : O.Rhat = orcR D)
    (h0 : D.inst.length = D.n + 1 → ∀ K : KeyT 𝔼 D.n D.ℓ,
      RunsWithin 𝔽 cOut (D.outInV 0 K) (layOpt layVec (O.out0 K)) B)
    (hM : D.inst.length = D.n + 1 → ∀ (b : Fin D.n) (K : KeyT 𝔼 D.n D.ℓ),
      RunsWithin 𝔽 cOut (D.outInV ((b : ℕ) + 1) K) (layOpt layVec (O.outM b K)) B)
    (hS : D.inst.length = D.n + 1 →
      ∀ (b : Fin D.n) (Z : Finset (Fin D.n)) (K : KeyT 𝔼 D.n D.ℓ) (mode : Bool),
        RunsWithin 𝔽 cS (D.searchInV ((b : ℕ) + 1) Z K (if mode then 1 else 0))
          (layOpt (layFin (layOpt layVec)) (O.srchM b Z K mode)) B) :
    RunA 𝔽 (mainBlk cOut cS) a (mainK W B)
      (Done D hh (if D.inst.length = D.n + 1 then O.result else none)) := by
  unfold mainBlk mainK
  have e3 : W ^ 3 = W * W ^ 2 := by ring
  have x1 : 20 * W ≤ W ^ 2 := by
    rw [pow_two]; exact Nat.mul_le_mul_right _ hW
  have x2 : 20 * W ^ 2 ≤ W ^ 3 := by rw [e3]; exact Nat.mul_le_mul_right _ hW
  have hinstsz : lz (MVal.ofList D.inst) ≤ W ∧ lz (MVal.ofList D.mpar) ≤ W := by
    have e : D.inpV = .cons (.cons D.parP (.cons (MVal.ofList D.mpar) (.cons (.fld D.lam)
        (.cons (.int D.ℓ) .nil)))) (.cons (.int D.i) (.cons (.cons D.inV (.cons D.Rv
        (.cons (MVal.ofList D.inst) (.cons (MVal.ofList D.depL)
          (.cons (MVal.ofList D.recL) .nil))))) .nil)) := rfl
    rw [e] at hinp
    simp only [lz_cons] at hinp
    omega
  have hcnt : ∀ vs : List (MVal 𝔼), lz (MVal.ofList vs) ≤ W →
      vs.length * (16 * lz (MVal.ofList vs) + 10) + 5 ≤ W * (16 * W + 10) + 5 := by
    intro vs h
    have h1 := (length_le_lz vs).trans h
    have := Nat.mul_le_mul h1 (show 16 * lz (MVal.ofList vs) + 10 ≤ 16 * W + 10 by omega)
    omega
  have ecnt : W * (16 * W + 10) = 16 * W ^ 2 + 10 * W := by ring
  refine seqA' (k1 := 400 * W + 200) (k2 := 298 * W ^ 3 + protoK W B)
    (parse_run (𝔽 := 𝔽) I hinp) ?_ (by omega)
  rintro a1 ⟨c1, P1, S1⟩
  unfold countsBlk
  -- the two counts
  have key : RunA 𝔽 (load 102 ;; count ;; mov 107 22 ;; vadd 109 107 1 ;; load 110 ;; count) a1
      (40 * W ^ 2) (fun a' => Cst a' ∧ Parsed D a' ∧ Same4 a1 a' ∧ a'.v 107 = (D.n : ℤ) ∧
        a'.v 109 = ((D.n + 1 : ℕ) : ℤ) ∧ a'.v 22 = (D.inst.length : ℤ)) := by
    refine seqA' (k1 := 2) (k2 := 40 * W ^ 2 - 2) (loadB c1 (by omega) P1.mks) ?_ (by omega)
    rintro b1 ⟨d1, k1, Q1⟩
    refine seqA' (k1 := W * (16 * W + 10) + 5) (k2 := 40 * W ^ 2 - 2 - (W * (16 * W + 10) + 5))
      ((count_run d1 Q1.pt).mono (hcnt _ hinstsz.2) fun _ h => h) ?_ (by omega)
    rintro b2 ⟨d2, k2, _, e22⟩
    refine seqA' (k1 := 1) (k2 := 40 * W ^ 2 - 2 - (W * (16 * W + 10) + 5) - 1)
      (mov_run d2 107 22) ?_ (by omega)
    rintro b3 rfl
    set b3 := b2.setv 107 (b2.v 22) with hb3
    have d3 : Cst b3 := d2.setv (by omega) _
    have e107 : b3.v 107 = (D.n : ℤ) := by
      have : b3.v 107 = b2.v 22 := by simp [hb3]
      rw [this, e22, hmp]
    set b4 := b3.setv 109 ((D.n + 1 : ℕ) : ℤ) with hb4
    refine stepA (k := 40 * W ^ 2 - 2 - (W * (16 * W + 10) + 5) - 2) (a' := b4) rfl
      (by rw [e_vadd, e107, d3.o]; push_cast; rfl) ?_ |>.mono (by omega) fun _ h => h
    have d4 : Cst b4 := d3.setv (by omega) _
    have v4 : ∀ i, 23 ≤ i → i ≠ 107 → i ≠ 109 → b4.v i = a1.v i := by
      intro i h p q
      rw [setv_ne q, setv_ne p, k2.v i (Or.inr h), k1.v i (by omega)]
    have h4 : b4.h = a1.h := (show b4.h = b2.h from rfl).trans (k2.h.trans k1.h)
    have fh4 : b4.fh = a1.fh := (show b4.fh = b2.fh from rfl).trans (k2.fh.trans k1.fh)
    have mv : ∀ {g : ℕ} {u : MVal 𝔼}, 23 ≤ g → g + 1 ≠ 107 → g ≠ 107 → g ≠ 109 → g + 1 ≠ 109 →
        GPb (setupHI D) (setupFHI D) a1 g u → GPb (setupHI D) (setupFHI D) b4 g u :=
      fun h1 h2 h3 h5 h6 G => G.move (v4 _ h1 h3 h5) (v4 _ (by omega) h2 h6) h4 fh4
    have G110 := mv (g := 110) (by omega) (by omega) (by omega) (by omega) (by omega) P1.inst
    refine seqA' (k1 := 2) (k2 := W * (16 * W + 10) + 5) (loadB d4 (by omega) G110) ?_ (by omega)
    rintro b5 ⟨d5, k5, Q5⟩
    refine ((count_run d5 Q5.pt).mono (hcnt _ hinstsz.1) fun _ h => h).mono le_rfl ?_
    rintro b6 ⟨d6, k6, _, f22⟩
    have v6 : ∀ i, 23 ≤ i → i ≠ 107 → i ≠ 109 → b6.v i = a1.v i := fun i h p q => by
      rw [k6.v i (Or.inr h), k5.v i (by omega), v4 i h p q]
    have h6 : b6.h = a1.h := (k6.h.trans k5.h).trans h4
    have fh6 : b6.fh = a1.fh := (k6.fh.trans k5.fh).trans fh4
    have mv6 : ∀ {g : ℕ} {u : MVal 𝔼}, 23 ≤ g → g + 1 ≠ 107 → g ≠ 107 → g ≠ 109 → g + 1 ≠ 109 →
        GPb (setupHI D) (setupFHI D) a1 g u → GPb (setupHI D) (setupFHI D) b6 g u :=
      fun h1 h2 h3 h5 h7 G => G.move (v6 _ h1 h3 h5) (v6 _ (by omega) h2 h7) h6 fh6
    have S6 : Same4 a1 b6 := by
      refine ⟨h6, fh6, ?_, ?_, ?_⟩
      · exact (k6.s.trans k5.s).trans ((show b4.s = b2.s from rfl).trans (k2.s.trans k1.s))
      · exact (k6.fs.trans k5.fs).trans ((show b4.fs = b2.fs from rfl).trans (k2.fs.trans k1.fs))
      · exact (k6.j.trans k5.j).trans ((show b4.j = b2.j from rfl).trans (k2.j.trans k1.j))
    refine ⟨d6, ⟨mv6 (by omega) (by omega) (by omega) (by omega) (by omega) P1.par,
      mv6 (by omega) (by omega) (by omega) (by omega) (by omega) P1.mks, ?_, ?_, ?_,
      mv6 (by omega) (by omega) (by omega) (by omega) (by omega) P1.inst,
      mv6 (by omega) (by omega) (by omega) (by omega) (by omega) P1.dep,
      mv6 (by omega) (by omega) (by omega) (by omega) (by omega) P1.rec_, ?_, ?_⟩, S6, ?_, ?_,
      f22⟩
    · obtain ⟨y, hy, p, e⟩ := P1.lam
      exact ⟨y, hy, (v6 104 (by omega) (by omega) (by omega)).trans p, by rw [fh6]; exact e⟩
    · exact (v6 105 (by omega) (by omega) (by omega)).trans P1.ell
    · exact (v6 106 (by omega) (by omega) (by omega)).trans P1.i
    · exact (v6 138 (by omega) (by omega) (by omega)).trans P1.hi
    · exact (v6 139 (by omega) (by omega) (by omega)).trans P1.fhi
    · rw [k6.v 107 (by omega), k5.v 107 (by omega), setv_ne (by omega)]; exact e107
    · rw [k6.v 109 (by omega), k5.v 109 (by omega)]; simp [hb4]
  have assoc : ∀ (b c d e f g h : Blk) (a' : A 𝔼) (k : ℕ) (Q : A 𝔼 → Prop)
      (Q1 : A 𝔼 → Prop) (k1 k2 : ℕ), RunA 𝔽 (b ;; c ;; d ;; e ;; f ;; g) a' k1 Q1 →
      (∀ x, Q1 x → RunA 𝔽 h x k2 Q) → k1 + k2 ≤ k →
      RunA 𝔽 ((b ;; c ;; d ;; e ;; f ;; g) ;; h) a' k Q :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 hk => seqA' h1 h2 hk
  refine assoc _ _ _ _ _ _ _ _ _ _ _ (40 * W ^ 2) (260 * W ^ 3 + protoK W B) key ?_ (by omega)
  rintro a2 ⟨c2, P2, S2, e107, e109, e22⟩
  have bad : D.inst.length ≠ D.n + 1 → ∀ (r : A 𝔼) (k : ℕ), Cst r → 1 ≤ k →
      RunA 𝔽 (vconst 41 0) r k (Done D hh (if D.inst.length = D.n + 1 then O.result else none)) := by
    intro hne r k cr hk
    refine (lastA (a' := r.setv 41 0) rfl (e_vconst r 41 0)
      (Q := Done D hh (if D.inst.length = D.n + 1 then O.result else none)) ?_).mono hk
      fun _ h => h
    rw [if_neg hne]
    exact ⟨cr.setv (by omega) _, by simp [otag], fun _ h => by simp at h⟩
  refine (ifA (k := 259 * W ^ 3 + protoK W B) (fun h => ?_) (fun h => ?_)).mono (by omega)
    fun _ h => h
  · rw [e22, e109] at h
    exact bad (by omega) a2 _ c2 (by omega)
  rw [e22, e109] at h
  refine (ifA (k := 258 * W ^ 3 + protoK W B) (fun h' => ?_) (fun h' => ?_)).mono (by omega)
    fun _ h => h
  · rw [e109, e22] at h'
    have hb : D.inst.length ≠ D.n + 1 := by omega
    refine (bad hb a2 _ c2 (by omega)).mono le_rfl fun x hx => ?_
    exact ⟨hx.c, hx⟩
  rw [e109, e22] at h'
  have hlen : D.inst.length = D.n + 1 := by omega
  have S : Sz D W := ⟨hinp, hn, hell, hmp, hlen, hW⟩
  rw [if_pos hlen]
  have S12 : Same4 a a2 := S1.trans S2
  refine seqA' (k1 := 20 * W + 60) (k2 := 200 * W ^ 3 + protoK W B)
    (bases_run (𝔽 := 𝔽) S c2 P2.ell e107 e109 P2.hi P2.fhi) ?_ (by omega)
  intro B3 hB
  refine seqA' (k1 := 80 * W ^ 3) (k2 := protoK W B)
    (tables_run (𝔽 := 𝔽) S hC hR I P2 S12 B3 hB e107 e109) ?_ (by omega)
  intro a4 I4
  refine (protoBlk_run (𝔽 := 𝔽) S (hM hlen) (hS hlen) I4 hhW (h0 hlen)).mono le_rfl ?_
  rintro a5 ⟨c5, v5, e41, hr⟩
  have done : Done D hh O.result a5 := by
    refine ⟨c5, e41, fun r hr' => ?_⟩
    obtain ⟨p, q⟩ := hr r hr'
    exact ⟨p, (v5 135 (by omega)).trans I4.f.b.out, q⟩
  exact ⟨c5, c5, done⟩

end RoundOptVSS.Supplement.DevLC
end

section
/-! The pure side: what the machine computes is `protocol9Output`. -/

namespace RoundOptVSS.Supplement.DevLC

open RoundOptVSS RoundOptVSS.Supplement

variable {𝔼 : Type} [Field 𝔼]

/-! ## Facts about `Orc` -/

section OrcFacts

variable {D : Data 𝔼} {hh : ℕ} (O : Orc D hh)

theorem rstep_cases (Z : Finset (Fin D.n)) (s : Orc.PSt D) (a : Fin D.n) :
    O.rstep Z s a = s ∨ (a ∈ s.1 ∧ (O.rstep Z s a).1 = s.1.erase a) := by
  unfold Orc.rstep
  by_cases ha : a ∈ s.1
  · rw [if_pos ha]
    rcases h : O.srchM a (Z \ O.bad) (O.sKeys a s.2) false with _ | kt
    · exact Or.inl rfl
    · rcases h' : O.outM a (O.rKeys a Z s.2 kt) with _ | r
      · exact Or.inl (by simp [Orc.upd, h'])
      · exact Or.inr ⟨ha, by simp [Orc.upd, h']⟩
  · rw [if_neg ha]
    exact Or.inl rfl

theorem fold_rstep (Z : Finset (Fin D.n)) (l : List (Fin D.n)) (s : Orc.PSt D) :
    (l.foldl (O.rstep Z) s).1 ⊆ s.1 ∧
      ((l.foldl (O.rstep Z) s).1 = s.1 → l.foldl (O.rstep Z) s = s) := by
  induction l generalizing s with
  | nil => exact ⟨subset_rfl, fun _ => rfl⟩
  | cons a l ih =>
    rw [List.foldl_cons]
    rcases rstep_cases O Z s a with h | ⟨ha, h⟩
    · rw [h]; exact ih s
    · have h1 := (ih (O.rstep Z s a)).1
      rw [h] at h1
      refine ⟨h1.trans (Finset.erase_subset _ _), fun e => ?_⟩
      rw [e] at h1
      exact absurd (h1 ha) (Finset.notMem_erase _ _)

theorem fold_rstep_filter (Z : Finset (Fin D.n)) (U : Finset (Fin D.n)) (l : List (Fin D.n))
    (hl : l.Nodup) (s : Orc.PSt D) (h : ∀ a ∈ l, (a ∈ s.1 ↔ a ∈ U)) :
    l.foldl (O.rstep Z) s = (l.filter fun a => decide (a ∈ U)).foldl (O.rstep Z) s := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨hal, hl'⟩ := List.nodup_cons.1 hl
    have ha := h a List.mem_cons_self
    have next : ∀ b ∈ l, (b ∈ (O.rstep Z s a).1 ↔ b ∈ U) := by
      intro b hb
      have hba : b ≠ a := fun e => hal (e ▸ hb)
      rcases rstep_cases O Z s a with e | ⟨_, e⟩
      · rw [e]; exact h b (List.mem_cons_of_mem _ hb)
      · rw [e, Finset.mem_erase]
        simp only [hba, ne_eq, not_false_eq_true, true_and]
        exact h b (List.mem_cons_of_mem _ hb)
    by_cases hU : a ∈ U
    · rw [List.filter_cons_of_pos (by simpa using hU), List.foldl_cons, List.foldl_cons]
      exact ih hl' _ next
    · have hs : O.rstep Z s a = s := by
        unfold Orc.rstep
        rw [if_neg (fun x => hU (ha.1 x))]
      rw [List.filter_cons_of_neg (by simpa using hU), List.foldl_cons, hs]
      exact ih hl' _ (fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- What step 1 finds for instance `a`. -/
noncomputable def res0 (a : Fin D.n) : Option (Fin D.m → 𝔼) :=
  O.outM a (fun j => (O.kraw j).map (blk D (a + 1)))

noncomputable def key0 (a : Fin D.n) : Option (Fin D.m → 𝔼) :=
  match res0 O a with
  | some r => keyOf D.lam (O.Cdep a) (some r)
  | none => none

theorem fold_init (l : List (Fin D.n)) (hl : l.Nodup) (s : Orc.PSt D) (h : ∀ a ∈ l, a ∉ s.1) :
    l.foldl O.init1 s = (s.1 ∪ l.toFinset.filter (fun a => res0 O a = none),
      fun j => if j ∈ l then key0 O j else s.2 j) := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih =>
    obtain ⟨hal, hl'⟩ := List.nodup_cons.1 hl
    have ha := h a List.mem_cons_self
    have e1 : (O.init1 s a).1 = if res0 O a = none then insert a s.1 else s.1 := by
      unfold Orc.init1 Orc.upd res0
      rcases O.outM a (fun j => (O.kraw j).map (blk D (a + 1))) with _ | r
      · simp
      · simp [Finset.erase_insert ha]
    have e2 : (O.init1 s a).2 = Function.update s.2 a (key0 O a) := by
      unfold Orc.init1 Orc.upd key0 res0
      rcases O.outM a (fun j => (O.kraw j).map (blk D (a + 1))) with _ | r
      · simp
      · simp [Function.update_idem]
    have next : ∀ b ∈ l, b ∉ (O.init1 s a).1 := by
      intro b hb
      have hba : b ≠ a := fun e => hal (e ▸ hb)
      have hbs := h b (List.mem_cons_of_mem _ hb)
      rw [e1]
      split
      · simp [hba, hbs]
      · exact hbs
    rw [List.foldl_cons, ih hl' _ next]
    refine Prod.ext ?_ ?_
    · show (O.init1 s a).1 ∪ _ = _
      rw [e1, List.toFinset_cons, Finset.filter_insert]
      split
      · rw [Finset.insert_union, Finset.union_insert]
      · rfl
    · funext j
      show (if j ∈ l then key0 O j else (O.init1 s a).2 j)
        = if j ∈ a :: l then key0 O j else s.2 j
      rw [e2]
      by_cases hj : j = a
      · subst hj
        simp [hal]
      · simp [hj]

end OrcFacts

/-! ## The compiled protocol -/

section Compiled

variable {Msg St Op : Type} (S : BTD 𝔼 Msg St Op) (L : BTDLayout 𝔼 Msg St Op)
  (Search : SearchFn S) (lam : Params → 𝔼) (P : Params) (i : Fin P.n) (st : CSt St Msg Op 𝔼)

def toRc (cm : CMsg Msg Op 𝔼) : Rc 𝔼 :=
  ⟨cm.inst.map L.msg, cm.dep, cm.opens.map L.op, cm.mask⟩

abbrev theData : Data 𝔼 :=
  { n := P.n
    ℓ := S.ℓ P
    i := i
    parP := L.par P
    mpar := List.ofFn fun b : Fin P.n => L.par (maskParams P (S.mlen P) b)
    lam := lam P
    inV := layOpt layFlE st.input
    Rv := layFlE st.R
    inst := st.inst.map L.st
    dep := st.dep
    recs := st.recon.map (Option.map (toRc L)) }

def theTau (a : Option (Fin P.n)) (j : Fin P.n) : Option Op :=
  (st.recon.getD j none).bind fun cm => cm.opens[instPos a]?

noncomputable abbrev theOrc : Orc (theData S L lam P i st) P.h :=
  { Cdep := orcC _
    Rhat := orcR _
    out0 := fun K => S.Out P i (S.instSt st (none : Option (Fin P.n))) K (theTau P st none)
    outM := fun b K => S.Out (maskParams P (S.mlen P) b) i
      (S.instSt st (some b : Option (Fin P.n))) K (theTau P st (some b))
    srchM := fun b Z K mode => Search (maskParams P (S.mlen P) b) i
      (S.instSt st (some b : Option (Fin P.n))) (theTau P st (some b)) Z K
      (if mode then .rej else .acc) }

theorem optV_flV (o : Option (List 𝔼)) : layOpt layFlE o = optV (o.map flV) := by
  rw [layOpt_eq]; rfl

theorem inp_eq : outputIn (compLayout S L lam) P i st = (theData S L lam P i st).inpV := by
  have e1 : (theData S L lam P i st).depL = st.dep.map (layOpt layFlE) := by
    show st.dep.map (fun o => optV (o.map flV)) = _
    exact List.map_congr_left fun o _ => (optV_flV o).symm
  have e2 : (theData S L lam P i st).recL = st.recon.map (layOpt (layCMsg L)) := by
    show (st.recon.map (Option.map (toRc L))).map (fun o => optV (o.map Rc.val)) = _
    rw [List.map_map]
    refine List.map_congr_left fun o _ => ?_
    cases o <;> rfl
  unfold outputIn Data.inpV Data.stV
  rw [e1, e2]
  rfl

variable (hlen : st.inst.length = P.n + 1)

include hlen in
theorem instOf_eq (a : Option (Fin P.n)) :
    (theData S L lam P i st).instOf (instPos a) = L.st (S.instSt st a) := by
  have h : instPos a < st.inst.length := by
    rw [hlen]
    cases a with
    | none => simp [instPos]
    | some b => have := b.isLt; simp [instPos]
  show (st.inst.map L.st).getD (instPos a) .nil = L.st (st.inst.getD (instPos a) S.defaultSt)
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem h]
  rfl

theorem tauV_eq (a : Option (Fin P.n)) :
    (theData S L lam P i st).tauV (instPos a) = layFin (layOpt L.op) (theTau P st a) := by
  unfold Data.tauV layFin
  congr 1
  refine congrArg List.ofFn (funext fun j => ?_)
  rw [layOpt_eq]
  congr 1
  show ((st.recon.map (Option.map (toRc L)))[(j : ℕ)]?.join).bind
      (fun c => c.opens[instPos a]?) = (theTau P st a j).map L.op
  unfold theTau
  rw [List.getElem?_map, List.getD_eq_getElem?_getD]
  rcases st.recon[(j : ℕ)]? with _ | (_ | cm)
  · rfl
  · rfl
  · show (cm.opens.map L.op)[instPos a]? = (cm.opens[instPos a]?).map L.op
    rw [List.getElem?_map]

include hlen in
theorem outInV_eq (a : Option (Fin P.n)) (P' : Params)
    (hpar : (theData S L lam P i st).parOf (instPos a) = L.par P')
    (K : KeyT 𝔼 P.n (S.ℓ P)) :
    (theData S L lam P i st).outInV (instPos a) K
      = MVal.ofList [L.par P', layNat (i : ℕ), L.st (S.instSt st a), layFin (layOpt layVec) K,
          layFin (layOpt L.op) (theTau P st a)] := by
  unfold Data.outInV
  rw [hpar, instOf_eq S L lam P i st hlen, tauV_eq]
  have e : (theData S L lam P i st).keyV K = layFin (layOpt layVec) K :=
    (layKt_eq (theData S L lam P i st) K).symm
  rw [e]
  rfl

theorem parOf_some (b : Fin P.n) :
    (theData S L lam P i st).parOf (instPos (some b))
      = L.par (maskParams P (S.mlen P) b) := by
  have := b.isLt
  show (if (b : ℕ) + 1 = 0 then L.par P else
    (List.ofFn fun b : Fin P.n => L.par (maskParams P (S.mlen P) b)).getD ((b : ℕ) + 1 - 1) .nil)
    = _
  rw [if_neg (by omega), Nat.add_sub_cancel, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp)]
  simp

include hlen in
theorem out0_in (K : KeyT 𝔼 P.n (S.ℓ P)) :
    (theData S L lam P i st).outInV 0 K
      = outIn S L P i (S.instSt st (none : Option (Fin P.n))) K (theTau P st none) :=
  outInV_eq S L lam P i st hlen none P rfl K

include hlen in
theorem outM_in (b : Fin P.n) (K : KeyT 𝔼 P.n (S.ℓ P)) :
    (theData S L lam P i st).outInV ((b : ℕ) + 1) K
      = outIn S L (maskParams P (S.mlen P) b) i (S.instSt st (some b : Option (Fin P.n))) K
          (theTau P st (some b)) :=
  outInV_eq S L lam P i st hlen (some b) (maskParams P (S.mlen P) b)
    (parOf_some S L lam P i st b) K

include hlen in
theorem search_in (b : Fin P.n) (Z : Finset (Fin P.n)) (K : KeyT 𝔼 P.n (S.ℓ P)) (mode : Bool) :
    (theData S L lam P i st).searchInV ((b : ℕ) + 1) Z K (if mode then 1 else 0)
      = searchIn S L (maskParams P (S.mlen P) b) i (S.instSt st (some b : Option (Fin P.n)))
          (theTau P st (some b)) Z K (if mode then .rej else .acc) := by
  have e1 := parOf_some S L lam P i st b
  have e2 := instOf_eq S L lam P i st hlen (some b)
  have e3 := tauV_eq S L lam P i st (some b)
  have e4 : (theData S L lam P i st).keyV K = layFin (layOpt layVec) K :=
    (layKt_eq (theData S L lam P i st) K).symm
  have e5 : (theData S L lam P i st).zV Z
      = layFin (𝔼 := 𝔼) (fun j : Fin P.n => layBool (decide (j ∈ Z))) id := by
    unfold Data.zV layFin
    congr 1
    refine congrArg List.ofFn (funext fun j => ?_)
    show MVal.int _ = MVal.int _
    simp only [decide_eq_true_eq]
    rfl
  have e6 : (MVal.int (if mode then 1 else 0) : MVal 𝔼)
      = layBool (modeBit (if mode then SearchMode.rej else .acc)) := by
    cases mode <;> rfl
  have hp : instPos (some b) = (b : ℕ) + 1 := rfl
  rw [hp] at e1 e2 e3
  unfold Data.searchInV searchIn
  rw [e1, e2, e3, e4, e5, e6]
  rfl

end Compiled

/-! ## Protocol 9 -/

section P9

variable {D : Data 𝔼} {hh : ℕ} (O : Orc D hh)

theorem block_embed (b : Fin D.n) (x : Fin D.ℓ → 𝔼) :
    blk D ((b : ℕ) + 1)
      (embedBlock (ℓ := D.ℓ) (m := D.m) (some b) x) = x := by
  funext r
  have hr := r.isLt
  have hb := b.isLt
  have hpos : instPos (some b) = (b : ℕ) + 1 := rfl
  have hlt : ((b : ℕ) + 1) * D.ℓ + (r : ℕ) < D.m := by
    unfold Data.m
    have h2 := Nat.mul_le_mul_right D.ℓ (show (b : ℕ) + 1 + 1 ≤ D.n + 1 by omega)
    rw [Nat.succ_mul] at h2
    omega
  have hd : (((b : ℕ) + 1) * D.ℓ + (r : ℕ)) / D.ℓ = (b : ℕ) + 1 := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.add_zero]
  have hm : (((b : ℕ) + 1) * D.ℓ + (r : ℕ)) % D.ℓ = r := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  unfold blk embedBlock
  rw [dif_pos hlt]
  show (if h : _ then _ else _) = _
  rw [dif_pos (⟨hd.trans hpos.symm, by rw [hm]; exact hr⟩)]
  congr 1
  exact Fin.ext hm

open Classical in
noncomputable def liftK (Z : Finset (Fin D.n)) (c : KeyAssign 𝔼 D.n D.m) (b : Fin D.n)
    (kt : KeyT 𝔼 D.n D.ℓ) : KeyAssign 𝔼 D.n D.m :=
  fun j => if j ∉ Z then c j else if j ∈ O.bad then none
    else (kt j).map (embedBlock (ℓ := D.ℓ) (m := D.m) (some b))

open Classical in
theorem p9_eq (Dm : Fin D.n → KeyAssign 𝔼 D.n D.m → Option (Fin D.m → 𝔼))
    (Srch : Fin D.n → Finset (Fin D.n) → KeyAssign 𝔼 D.n D.m → SearchMode →
      Option (KeyAssign 𝔼 D.n D.m))
    (hDm : ∀ b k, Dm b k = O.outM b (fun j => (k j).map (blk D (b + 1))))
    (hrej : ∀ b Z c, Srch b Z c .rej
      = (O.srchM b (Z \ O.bad) (O.sKeys b c) true).map (liftK O Z c b))
    (hacc : ∀ b Z c, Srch b Z c .acc
      = (O.srchM b (Z \ O.bad) (O.sKeys b c) false).map (liftK O Z c b)) :
    (fun j => (protocol9Assign D.lam O.Cdep Dm Srch O.Rhat j).map (blk D 0))
      = O.starK (O.T^[D.n + 1] O.s0) := by
  -- the closure
  have hclose : ∀ (c : KeyAssign 𝔼 D.n D.m) (f : ℕ) (Z : Finset (Fin D.n)),
      closeLoop Srch c f Z = (O.zstep c)^[f] Z := by
    intro c f
    have pred : ∀ Z : Finset (Fin D.n),
        (fun a => decide (a ∉ Z ∧ (Srch a Z c .rej).isSome)) = O.found c Z := by
      intro Z
      funext a
      rw [hrej, Option.isSome_map]
      unfold Orc.found
      rw [Bool.decide_and, Bool.decide_eq_true]
    have step : ∀ Z : Finset (Fin D.n), O.zstep c Z
        = match (List.finRange D.n).find? (fun a => decide (a ∉ Z ∧ (Srch a Z c .rej).isSome)) with
          | some a => insert a Z
          | none => Z := by
      intro Z
      rw [pred]
      unfold Orc.zstep
      split <;> rename_i h <;> first | rfl | rw [h]
    induction f with
    | zero => intro Z; rfl
    | succ f ih =>
      intro Z
      have e0 : closeLoop Srch c (f + 1) Z
          = match (List.finRange D.n).find?
              (fun a => decide (a ∉ Z ∧ (Srch a Z c .rej).isSome)) with
            | some a => closeLoop Srch c f (insert a Z)
            | none => Z := by
        rw [closeLoop]
        split <;> rename_i h <;> first | rfl | rw [h]
      rw [e0, Function.iterate_succ_apply]
      rcases h : (List.finRange D.n).find? (fun a => decide (a ∉ Z ∧ (Srch a Z c .rej).isSome))
        with _ | a
      · have e : O.zstep c Z = Z := by rw [step, h]
        rw [e]
        exact (Function.iterate_fixed e f).symm
      · have e : O.zstep c Z = insert a Z := by rw [step, h]
        rw [e]
        exact ih _
  -- one recovery step
  have hstep : ∀ (Z : Finset (Fin D.n)) (s : Finset (Fin D.n) × KeyAssign 𝔼 D.n D.m)
      (a : Fin D.n), a ∈ s.1 → recoverStep D.lam O.Cdep Dm Srch Z s a = O.rstep Z s a := by
    intro Z s a ha
    unfold recoverStep Orc.rstep
    rw [if_pos ha, hacc]
    rcases h : O.srchM a (Z \ O.bad) (O.sKeys a s.2) false with _ | kt
    · rfl
    have ek : (fun j => (liftK O Z s.2 a kt j).map (blk D (a + 1))) = O.rKeys a Z s.2 kt := by
      funext j
      unfold Orc.rKeys liftK
      by_cases h1 : j ∉ Z
      · simp only [if_pos h1]
      · simp only [if_neg h1]
        by_cases h2 : j ∈ O.bad
        · simp only [if_pos h2, Option.map_none]
        · simp only [if_neg h2, Option.map_map]
          rcases kt j with _ | x
          · rfl
          · exact congrArg some (block_embed a x)
    simp only [Option.map_some, hDm]
    rw [ek]
    unfold Orc.upd
    rcases O.outM a (O.rKeys a Z s.2 kt) with _ | r <;> rfl
  have hrec : ∀ (Z : Finset (Fin D.n)) (s : Finset (Fin D.n) × KeyAssign 𝔼 D.n D.m),
      recoverAll D.lam O.Cdep Dm Srch Z s = O.rall Z s := by
    intro Z s
    have key : ∀ (l : List (Fin D.n)), l.Nodup → ∀ s' : Finset (Fin D.n) ×
        KeyAssign 𝔼 D.n D.m, (∀ a ∈ l, a ∈ s'.1) →
        l.foldl (recoverStep D.lam O.Cdep Dm Srch Z) s' = l.foldl (O.rstep Z) s' := by
      intro l
      induction l with
      | nil => intro _ s' _; rfl
      | cons a l ih =>
        intro hl s' h
        obtain ⟨hal, hl'⟩ := List.nodup_cons.1 hl
        rw [List.foldl_cons, List.foldl_cons, hstep Z s' a (h a List.mem_cons_self)]
        refine ih hl' _ fun b hb => ?_
        have hba : b ≠ a := fun e => hal (e ▸ hb)
        rcases rstep_cases O Z s' a with e | ⟨_, e⟩
        · rw [e]; exact h b (List.mem_cons_of_mem _ hb)
        · rw [e]
          exact Finset.mem_erase.2 ⟨hba, h b (List.mem_cons_of_mem _ hb)⟩
    unfold Orc.rall
    rw [fold_rstep_filter O Z s.1 (List.finRange D.n) (List.nodup_finRange _) s
        (fun a _ => Iff.rfl)]
    unfold recoverAll
    exact key _ ((List.nodup_finRange _).filter _) s fun a ha => by
      simpa using (List.mem_filter.1 ha).2
  -- the passes
  have hloop : ∀ (f : ℕ) (s : Finset (Fin D.n) × KeyAssign 𝔼 D.n D.m),
      p9Loop D.lam O.Cdep Dm Srch f s
        = starOf (O.close (O.T^[f] s).2 (O.T^[f] s).1) (O.T^[f] s).2 := by
    intro f
    induction f with
    | zero =>
      intro s
      rw [p9Loop, hclose]
      rfl
    | succ f ih =>
      intro s
      have eZ : closeLoop Srch s.2 (D.n + 1) s.1 = O.close s.2 s.1 := hclose _ _ _
      have eT : recoverAll D.lam O.Cdep Dm Srch (O.close s.2 s.1) s = O.T s := hrec _ _
      rw [p9Loop]
      simp only [eZ, eT]
      split
      · next h =>
        have hfix : O.T s = s :=
          (fold_rstep O (O.close s.2 s.1) (List.finRange D.n) s).2 h
        rw [Function.iterate_fixed hfix]
      · rw [Function.iterate_succ_apply]
        exact ih _
  -- initialisation
  have hinit : p9Init D.lam O.Cdep Dm O.Rhat = O.s0 := by
    unfold Orc.s0
    rw [fold_init O _ (List.nodup_finRange _) _ (fun a _ => Finset.notMem_empty a)]
    have er : ∀ j, Dm j (fun l => keyOf D.lam (O.Cdep l) (O.Rhat l)) = res0 O j := by
      intro j
      rw [hDm]
      rfl
    unfold p9Init
    refine Prod.ext ?_ ?_
    · show Finset.univ.filter
          (fun j => Dm j (fun l => keyOf D.lam (O.Cdep l) (O.Rhat l)) = none)
        = ∅ ∪ (List.finRange D.n).toFinset.filter (fun a => res0 O a = none)
      rw [Finset.empty_union, List.toFinset_finRange]
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, er]
    · funext j
      dsimp only
      rw [if_pos (List.mem_finRange j), er]
      unfold key0
      rcases res0 O j with _ | r <;> rfl
  have hstar : protocol9Assign D.lam O.Cdep Dm Srch O.Rhat
      = starOf (O.close (O.T^[D.n + 1] O.s0).2 (O.T^[D.n + 1] O.s0).1)
          (O.T^[D.n + 1] O.s0).2 := by
    unfold protocol9Assign
    rw [hinit]
    exact hloop _ _
  funext j
  rw [hstar]
  unfold starOf Orc.starK
  split
  · rfl
  · rfl

end P9

/-! ## Assembly -/

section Final

variable {Msg St Op : Type} (S : BTD 𝔼 Msg St Op) (L : BTDLayout 𝔼 Msg St Op)
  (Search : SearchFn S) (lam : Params → 𝔼) (P : Params) (i : Fin P.n) (st : CSt St Msg Op 𝔼)

theorem rhat_eq (j : Fin P.n) :
    (st.recon.getD j none).bind (fun cm => vecOfListE (S.mlen P) cm.mask)
      = (theOrc S L Search lam P i st).Rhat j := by
  show _ = vecL _ (((st.recon.map (Option.map (toRc L))).getD (j : ℕ) none).map Rc.mask)
  have e : ((st.recon.map (Option.map (toRc L))).getD (j : ℕ) none)
      = (st.recon.getD (j : ℕ) none).map (toRc L) := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases st.recon[(j : ℕ)]? <;> rfl
  rw [e]
  cases st.recon.getD (j : ℕ) none <;> rfl

theorem result_eq (hlen : st.inst.length = P.n + 1) :
    (theOrc S L Search lam P i st).result = protocol9Output S Search lam P i st := by
  unfold protocol9Output
  extract_lets m ℓ σ Cdep Rhat τ bk Dm Bbad Srch kstar
  rw [if_pos hlen]
  have hC : Cdep = (theOrc S L Search lam P i st).Cdep := rfl
  have hR : Rhat = (theOrc S L Search lam P i st).Rhat :=
    funext fun j => rhat_eq S L Search lam P i st j
  have hB : Bbad = (theOrc S L Search lam P i st).bad := by
    unfold Orc.bad
    ext j
    simp only [Bbad, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Iff.rfl
  have hsK : ∀ (b : Fin P.n) (c : KeyAssign 𝔼 P.n (S.mlen P)),
      (fun j => if j ∈ Bbad then none else (c j).map (block (ℓ := ℓ) (some b)))
        = (theOrc S L Search lam P i st).sKeys b c := by
    intro b c
    funext j
    unfold Orc.sKeys
    rw [hB]
    split <;> rfl
  have hSr : ∀ (b : Fin P.n) (Z : Finset (Fin P.n)) (c : KeyAssign 𝔼 P.n (S.mlen P))
      (mode : Bool), Srch b Z c (if mode then .rej else .acc)
        = ((theOrc S L Search lam P i st).srchM b (Z \ (theOrc S L Search lam P i st).bad)
            ((theOrc S L Search lam P i st).sKeys b c) mode).map
          (liftK (theOrc S L Search lam P i st) Z c b) := by
    intro b Z c mode
    have e1 : Z \ (theOrc S L Search lam P i st).bad = Z \ Bbad := by
      rw [hB]
    rw [e1, ← hsK]
    unfold liftK
    rw [← hB]
    unfold Srch
    refine congrArg _ ?_
    unfold theOrc
    dsimp only
    congr 1
    funext j
    split <;> split <;> first | rfl | contradiction
  have h9 := p9_eq (theOrc S L Search lam P i st) Dm Srch (fun b k => rfl)
    (fun b Z c => hSr b Z c true) (fun b Z c => hSr b Z c false)
  have hbk : bk none kstar
      = (theOrc S L Search lam P i st).starK
          ((theOrc S L Search lam P i st).T^[P.n + 1] (theOrc S L Search lam P i st).s0) := by
    refine Eq.trans ?_ h9
    funext j
    show (kstar j).map (block (ℓ := ℓ) none) = _
    unfold kstar
    rw [hC, hR]
    rfl
  rw [hbk]
  rfl

end Final

end RoundOptVSS.Supplement.DevLC
end

section
/-! Raw code: moving the input to the heap (integer stream). -/

namespace RoundOptVSS.Supplement.DevLC

open RoundOptVSS RoundOptVSS.Supplement

variable {𝔽 𝔼 : Type} [Field 𝔽] [Field 𝔼] [Algebra 𝔽 𝔼]

/-! ## Straight lists -/

noncomputable def effs (cd : List Instr) (m : Mem 𝔼) : Mem 𝔼 := cd.foldl (fun m i => eff i m) m

theorem reach_list {prog : Program} : ∀ (cd : List Instr) (base : ℕ), Has prog base cd →
    cd.all straight = true → ∀ m : Mem 𝔼,
    Reach 𝔽 prog (m.st base) ((effs cd m).st (base + cd.length)) cd.length := by
  intro cd
  induction cd with
  | nil => intro base _ _ m; exact Reach.refl _ _ _
  | cons i cd ih =>
    intro base h hs m
    rw [List.all_cons, Bool.and_eq_true] at hs
    have h1 := reach_straight (𝔽 := 𝔽) (m := m) h.head hs.1
    have h2 := ih (base + 1) h.tail hs.2 (eff i m)
    have e : base + (i :: cd).length = base + 1 + cd.length := by simp; omega
    rw [e]
    exact (h1.trans h2).mono (by simp; omega)

theorem has_drop {prog : Program} {base : ℕ} {c d : List Instr} (h : Has prog base (c ++ d))
    {n : ℕ} (hn : c.length = n) : Has prog (base + n) d := hn ▸ (Has.append h).2

theorem has_take {prog : Program} {base : ℕ} {c d : List Instr} (h : Has prog base (c ++ d)) :
    Has prog base c := (Has.append h).1

/-! ## Parsing for the length -/

def parseCode (C h : ℕ) : List Instr :=
  [.iload 2 0, .iconst C 1, .iblt 2 C (h + 10), .iconst C 3, .iblt 2 C (h + 12),
   .iconst C 1, .iadd 0 0 C, .iadd 1 1 C, .iconst C 0, .iblt C 1 h,
   .iconst C 1, .iadd 0 0 C,
   .iconst C 1, .iadd 0 0 C, .isub 1 1 C, .iconst C 0, .iblt C 1 h]

/-- Registers outside the scratch set hold the data `l`. -/
def Data0 (C : ℕ) (l : List ℤ) (m : Mem 𝔼) : Prop :=
  ∀ r, r ≠ 0 → r ≠ 1 → r ≠ 2 → r ≠ C → m.ir r = l.getD r 0

/-- Only the scratch registers differ. -/
def Scr (C : ℕ) (m m' : Mem 𝔼) : Prop :=
  m'.fr = m.fr ∧ ∀ r, r ≠ 0 → r ≠ 1 → r ≠ 2 → r ≠ C → m'.ir r = m.ir r

theorem Scr.trans {C : ℕ} {a b c : Mem 𝔼} (h : Scr C a b) (h' : Scr C b c) : Scr C a c :=
  ⟨h'.1.trans h.1, fun r h0 h1 h2 h3 => (h'.2 r h0 h1 h2 h3).trans (h.2 r h0 h1 h2 h3)⟩

theorem Scr.data {C : ℕ} {l : List ℤ} {m m' : Mem 𝔼} (h : Scr C m m') (d : Data0 C l m) :
    Data0 C l m' := fun r h0 h1 h2 h3 => (h.2 r h0 h1 h2 h3).trans (d r h0 h1 h2 h3)

/-- Remaining values to be parsed from position `p`. -/
structure Pend (C : ℕ) (l : List ℤ) (vs : List (MVal 𝔼)) (p : ℕ) (m : Mem 𝔼) : Prop where
  d : Data0 C l m
  P : m.ir 0 = p
  N : m.ir 1 = vs.length
  rest : l.drop p = intsL vs
  p4 : C < p

theorem getD_of_drop {l : List ℤ} {p : ℕ} {x : ℤ} {t : List ℤ} (h : l.drop p = x :: t) :
    l.getD p 0 = x ∧ l.drop (p + 1) = t ∧ p < l.length := by
  have hp : p < l.length := by
    by_contra hc
    rw [List.drop_eq_nil_of_le (by omega)] at h
    simp at h
  rw [List.drop_eq_getElem_cons hp] at h
  obtain ⟨h1, h2⟩ := List.cons.inj h
  refine ⟨?_, h2, hp⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, h1]
  rfl

theorem parse_loop {prog : Program} {C h : ℕ} (hC : C = 3 ∨ C = 4) (hh : Has prog h (parseCode C h))
    (l : List ℤ) : ∀ (n : ℕ) (vs : List (MVal 𝔼)) (p : ℕ) (m : Mem 𝔼),
    (intsL vs).length = n → vs ≠ [] → Pend C l vs p m →
    ∃ m', Reach 𝔽 prog (m.st h) (m'.st (h + 17)) (12 * n) ∧ Scr C m m' ∧
      m'.ir 0 = l.length ∧ p < l.length := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro vs p m hn hne I
    obtain ⟨v, ws, rfl⟩ := List.exists_cons_of_ne_nil hne
    have hC0 : C ≠ 0 := by omega
    have hC1 : C ≠ 1 := by omega
    have hC2 : C ≠ 2 := by omega
    have hpC : p ≠ C := by have := I.p4; omega
    have hp0 : p ≠ 0 := by have := I.p4; omega
    have hp1 : p ≠ 1 := by have := I.p4; omega
    have hp2 : p ≠ 2 := by have := I.p4; omega
    have at_ : ∀ k (i : Instr), (parseCode C h)[k]? = some i → prog[h + k]? = some i := by
      intro k i hk
      rw [hh k (by
        by_contra hc
        rw [List.getElem?_eq_none (by omega)] at hk
        simp at hk), hk]
    have a0 := at_ 0 _ rfl
    have a1 := at_ 1 _ rfl
    have a2 := at_ 2 _ rfl
    have a3 := at_ 3 _ rfl
    have a4 := at_ 4 _ rfl
    have a5 := at_ 5 _ rfl
    have a6 := at_ 6 _ rfl
    have a7 := at_ 7 _ rfl
    have a8 := at_ 8 _ rfl
    have a9 := at_ 9 _ rfl
    have a10 := at_ 10 _ rfl
    have a11 := at_ 11 _ rfl
    have a12 := at_ 12 _ rfl
    have a13 := at_ 13 _ rfl
    have a14 := at_ 14 _ rfl
    have a15 := at_ 15 _ rfl
    have a16 := at_ 16 _ rfl
    rw [Nat.add_zero] at a0
    have st : ∀ (m : Mem 𝔼) (k : ℕ) (i : Instr), prog[h + k]? = some i → straight i = true →
        Reach 𝔽 prog (m.st (h + k)) ((eff i m).st (h + (k + 1))) 1 :=
      fun m k i hi hs => reach_straight hi hs
    -- the tag
    have hrest := I.rest
    have hlist : intsL (v :: ws) = v.ints ++ intsL ws := rfl
    rw [hlist] at hrest
    set t : ℤ := l.getD p 0 with ht
    have tag : (t = 0 ∧ ∃ z, v = .int z) ∨ ((t = 1 ∨ t = 2) ∧ v.ints = [t]) ∨
        (t = 3 ∧ ∃ a b, v = .cons a b) := by
      cases v with
      | int z =>
        refine Or.inl ⟨?_, z, rfl⟩
        exact (getD_of_drop (by simpa [MVal.ints] using hrest)).1
      | fld x =>
        have e : t = 1 := (getD_of_drop (by simpa [MVal.ints] using hrest)).1
        exact Or.inr (Or.inl ⟨Or.inl e, by simp [MVal.ints, e]⟩)
      | nil =>
        have e : t = 2 := (getD_of_drop (by simpa [MVal.ints] using hrest)).1
        exact Or.inr (Or.inl ⟨Or.inr e, by simp [MVal.ints, e]⟩)
      | cons a b =>
        refine Or.inr (Or.inr ⟨?_, a, b, rfl⟩)
        exact (getD_of_drop (by simpa [MVal.ints] using hrest)).1
    have hplt : p < l.length := by
      by_contra hc
      rw [List.drop_eq_nil_of_le (by omega)] at hrest
      cases v <;> simp [MVal.ints] at hrest
    set m1 := eff (.iload 2 0) m with hm1
    have r0 : Reach 𝔽 prog (m.st h) (m1.st (h + 1)) 1 := reach_straight a0 rfl
    have m1T : m1.ir 2 = t := by
      simp only [hm1, eff, I.P, Int.toNat_natCast, Function.update_self]
      rw [I.d p hp0 hp1 hp2 hpC]
    set m2 := eff (.iconst C 1) m1 with hm2
    have r1 : Reach 𝔽 prog (m1.st (h + 1)) (m2.st (h + 2)) 1 := st m1 1 _ a1 rfl
    have m2T : m2.ir 2 = t := by simp [hm2, eff, Function.update_apply, m1T, Ne.symm hC2]
    have m2C : m2.ir C = 1 := by simp [hm2, eff]
    have s2 : Scr C m m2 := by
      refine ⟨rfl, fun r h0 h1 h2 h3 => ?_⟩
      simp [hm2, hm1, eff, Function.update_apply, h2, h3]
    have m2P : m2.ir 0 = p := by simp [hm2, hm1, eff, Function.update_apply, I.P, Ne.symm hC0, hC0, hC1, hC2]
    have m2N : m2.ir 1 = (v :: ws).length := by
      simp [hm2, hm1, eff, Function.update_apply, I.N, Ne.symm hC1]
    -- the continuation after one value
    have finish : ∀ (vs' : List (MVal 𝔼)) (p' : ℕ) (m3 : Mem 𝔼), Scr C m m3 → m3.ir 0 = p' →
        m3.ir 1 = vs'.length → l.drop p' = intsL vs' → C < p' → p < p' →
        (intsL vs').length < n → vs' ≠ [] →
        ∃ m', Reach 𝔽 prog (m3.st h) (m'.st (h + 17)) (12 * (intsL vs').length) ∧ Scr C m m' ∧
          m'.ir 0 = l.length := by
      intro vs' p' m3 s3 e0 e1 er ec _ hlt hne'
      obtain ⟨m', r, s, e, _⟩ := ih _ hlt vs' p' m3 rfl hne'
        ⟨s3.data I.d, e0, e1, er, ec⟩
      exact ⟨m', r, s3.trans s, e⟩
    have hlenl : ∀ q, (l.drop q).length = l.length - q := fun q => List.length_drop
    -- leaving the loop or going round, from position `h + 12`
    have leaf : ∀ (m3 : Mem 𝔼) (q : ℕ), Scr C m m3 → m3.ir 0 = q →
        m3.ir 1 = (v :: ws).length → l.drop (q + 1) = intsL ws → C < q + 1 → p < q + 1 →
        (intsL ws).length < n → q < l.length →
        ∃ m', Reach 𝔽 prog (m3.st (h + 12)) (m'.st (h + 17)) (5 + 12 * (intsL ws).length) ∧
          Scr C m m' ∧ m'.ir 0 = l.length := by
      intro m3 q s3 e0 e1 er ec epq hlt hq
      set n1 := eff (.iconst C 1) m3 with hn1
      set n2 := eff (.iadd 0 0 C) n1 with hn2
      set n3 := eff (.isub 1 1 C) n2 with hn3
      set n4 := eff (.iconst C 0) n3 with hn4
      have q1 : Reach 𝔽 prog (m3.st (h + 12)) (n1.st (h + 13)) 1 := st m3 12 _ a12 rfl
      have q2 : Reach 𝔽 prog (n1.st (h + 13)) (n2.st (h + 14)) 1 := st n1 13 _ a13 rfl
      have q3 : Reach 𝔽 prog (n2.st (h + 14)) (n3.st (h + 15)) 1 := st n2 14 _ a14 rfl
      have q4 : Reach 𝔽 prog (n3.st (h + 15)) (n4.st (h + 16)) 1 := st n3 15 _ a15 rfl
      have s4 : Scr C m n4 := by
        refine s3.trans ⟨rfl, fun r h0 h1 h2 h3 => ?_⟩
        simp [hn4, hn3, hn2, hn1, eff, Function.update_apply, h0, h1, h3]
      have n4P : n4.ir 0 = ((q + 1 : ℕ) : ℤ) := by
        simp [hn4, hn3, hn2, hn1, eff, Function.update_apply, e0, Ne.symm hC0, hC0, hC1, hC2]
      have n4N : n4.ir 1 = (ws.length : ℤ) := by
        simp [hn4, hn3, hn2, hn1, eff, Function.update_apply, e1, Ne.symm hC0, hC0, hC1, hC2, Ne.symm hC1]
      have n4C : n4.ir C = 0 := by simp [hn4, eff]
      have r4 := ((q1.trans q2).trans q3).trans q4
      by_cases hws : ws = []
      · have hcond : ¬ n4.ir C < n4.ir 1 := by rw [n4C, n4N, hws]; simp
        have q5 := reach_jge (𝔽 := 𝔽) (m := n4) a16 hcond
        refine ⟨n4, ?_, s4, ?_⟩
        · exact (r4.trans q5).mono (by omega)
        · rw [n4P]
          have := congrArg List.length er
          rw [hlenl, hws] at this
          simp [intsL] at this
          have : q + 1 = l.length := by omega
          rw [this]
      · have hcond : n4.ir C < n4.ir 1 := by
          rw [n4C, n4N]
          have := List.length_pos_of_ne_nil hws
          omega
        have q5 := reach_jlt (𝔽 := 𝔽) (m := n4) a16 hcond
        obtain ⟨m', r, s, e⟩ := finish ws (q + 1) n4 s4 n4P n4N er ec epq hlt hws
        exact ⟨m', ((r4.trans q5).trans r).mono (by omega), s, e⟩
    have lenv : 1 ≤ v.ints.length := by cases v <;> simp [MVal.ints]
    have nsum : v.ints.length + (intsL ws).length = n := by
      rw [← hn, hlist, List.length_append]
    rcases tag with ⟨t0, z, hv⟩ | ⟨t12, hv⟩ | ⟨t3, a, b, hv⟩
    · -- integer
      have c2 : m2.ir 2 < m2.ir C := by rw [m2T, m2C, t0]; omega
      have r2 := reach_jlt (𝔽 := 𝔽) (m := m2) a2 c2
      set k1 := eff (.iconst C 1) m2 with hk1
      set k2 := eff (.iadd 0 0 C) k1 with hk2
      have q1 : Reach 𝔽 prog (m2.st (h + 10)) (k1.st (h + 11)) 1 := st m2 10 _ a10 rfl
      have q2 : Reach 𝔽 prog (k1.st (h + 11)) (k2.st (h + 12)) 1 := st k1 11 _ a11 rfl
      have sk : Scr C m k2 := by
        refine s2.trans ⟨rfl, fun r h0 h1 h2 h3 => ?_⟩
        simp [hk2, hk1, eff, Function.update_apply, h0, h3]
      have kP : k2.ir 0 = ((p + 1 : ℕ) : ℤ) := by
        simp [hk2, hk1, eff, Function.update_apply, m2P, Ne.symm hC0, hC0, hC1, hC2]
      have kN : k2.ir 1 = (v :: ws).length := by
        simp [hk2, hk1, eff, Function.update_apply, m2N, Ne.symm hC1]
      have er : l.drop (p + 1 + 1) = intsL ws := by
        rw [hv] at hrest
        simp only [MVal.ints, List.cons_append, List.nil_append] at hrest
        exact (getD_of_drop (getD_of_drop hrest).2.1).2.1
      have l2 : v.ints.length = 2 := by rw [hv]; rfl
      have hq : p + 1 < l.length := by
        rw [hv] at hrest
        simp only [MVal.ints, List.cons_append, List.nil_append] at hrest
        exact (getD_of_drop (getD_of_drop hrest).2.1).2.2
      obtain ⟨m', r, s, e⟩ := leaf k2 (p + 1) sk kP kN er (by have := I.p4; omega) (by omega)
        (by omega) hq
      refine ⟨m', ?_, s, e, hplt⟩
      exact ((((((r0.trans r1).trans r2).trans q1).trans q2).trans r)).mono (by omega)
    · -- field element or nil
      have c2 : ¬ m2.ir 2 < m2.ir C := by rw [m2T, m2C]; omega
      have r2 := reach_jge (𝔽 := 𝔽) (m := m2) a2 c2
      set k1 := eff (.iconst C 3) m2 with hk1
      have q1 : Reach 𝔽 prog (m2.st (h + 3)) (k1.st (h + 4)) 1 := st m2 3 _ a3 rfl
      have c4 : k1.ir 2 < k1.ir C := by
        have e1 : k1.ir 2 = t := by simp [hk1, eff, Function.update_apply, m2T, Ne.symm hC2]
        have e2 : k1.ir C = 3 := by simp [hk1, eff]
        rw [e1, e2]
        omega
      have q2 := reach_jlt (𝔽 := 𝔽) (m := k1) a4 c4
      have sk : Scr C m k1 := by
        refine s2.trans ⟨rfl, fun r h0 h1 h2 h3 => ?_⟩
        simp [hk1, eff, Function.update_apply, h3]
      have kP : k1.ir 0 = (p : ℤ) := by simp [hk1, eff, Function.update_apply, m2P, Ne.symm hC0, hC0, hC1, hC2]
      have kN : k1.ir 1 = (v :: ws).length := by
        simp [hk1, eff, Function.update_apply, m2N, Ne.symm hC1]
      have er : l.drop (p + 1) = intsL ws := by
        rw [hv] at hrest
        exact (getD_of_drop hrest).2.1
      have l2 : v.ints.length = 1 := by rw [hv]; rfl
      obtain ⟨m', r, s, e⟩ := leaf k1 p sk kP kN er (by have := I.p4; omega) (by omega)
        (by omega) hplt
      refine ⟨m', ?_, s, e, hplt⟩
      exact ((((((r0.trans r1).trans r2).trans q1).trans q2).trans r)).mono (by omega)
    · -- cons
      have c2 : ¬ m2.ir 2 < m2.ir C := by rw [m2T, m2C]; omega
      have r2 := reach_jge (𝔽 := 𝔽) (m := m2) a2 c2
      set k1 := eff (.iconst C 3) m2 with hk1
      have q1 : Reach 𝔽 prog (m2.st (h + 3)) (k1.st (h + 4)) 1 := st m2 3 _ a3 rfl
      have c4 : ¬ k1.ir 2 < k1.ir C := by
        have e1 : k1.ir 2 = t := by simp [hk1, eff, Function.update_apply, m2T, Ne.symm hC2]
        have e2 : k1.ir C = 3 := by simp [hk1, eff]
        rw [e1, e2]
        omega
      have q2 := reach_jge (𝔽 := 𝔽) (m := k1) a4 c4
      set k2 := eff (.iconst C 1) k1 with hk2
      set k3 := eff (.iadd 0 0 C) k2 with hk3
      set k4 := eff (.iadd 1 1 C) k3 with hk4
      set k5 := eff (.iconst C 0) k4 with hk5
      have q3 : Reach 𝔽 prog (k1.st (h + 5)) (k2.st (h + 6)) 1 := st k1 5 _ a5 rfl
      have q4 : Reach 𝔽 prog (k2.st (h + 6)) (k3.st (h + 7)) 1 := st k2 6 _ a6 rfl
      have q5 : Reach 𝔽 prog (k3.st (h + 7)) (k4.st (h + 8)) 1 := st k3 7 _ a7 rfl
      have q6 : Reach 𝔽 prog (k4.st (h + 8)) (k5.st (h + 9)) 1 := st k4 8 _ a8 rfl
      have sk : Scr C m k5 := by
        refine s2.trans ⟨rfl, fun r h0 h1 h2 h3 => ?_⟩
        simp [hk5, hk4, hk3, hk2, hk1, eff, Function.update_apply, h0, h1, h3]
      have kP : k5.ir 0 = ((p + 1 : ℕ) : ℤ) := by
        simp [hk5, hk4, hk3, hk2, hk1, eff, Function.update_apply, m2P, Ne.symm hC0, hC0, hC1, hC2]
      have kN : k5.ir 1 = ((a :: b :: ws).length : ℤ) := by
        simp [hk5, hk4, hk3, hk2, hk1, eff, Function.update_apply, m2N, Ne.symm hC0, hC0, hC1, hC2, Ne.symm hC1]

      have kC : k5.ir C = 0 := by simp [hk5, eff]
      have c9 : k5.ir C < k5.ir 1 := by rw [kC, kN]; simp; omega
      have q7 := reach_jlt (𝔽 := 𝔽) (m := k5) a9 c9
      have er : l.drop (p + 1) = intsL (a :: b :: ws) := by
        rw [hv] at hrest
        simp only [MVal.ints, List.cons_append] at hrest
        rw [(getD_of_drop hrest).2.1]
        simp [intsL, List.append_assoc]
      have l2 : (intsL (a :: b :: ws)).length + 1 = n := by
        rw [← nsum, hv]
        simp [intsL, MVal.ints]
        omega
      obtain ⟨m', r, s, e⟩ := finish (a :: b :: ws) (p + 1) k5 sk kP kN er
        (by have := I.p4; omega) (by omega) (by omega) (by simp)
      refine ⟨m', ?_, s, e, hplt⟩
      exact ((((((((((r0.trans r1).trans r2).trans q1).trans q2).trans q3).trans q4).trans
        q5).trans q6).trans q7).trans r).mono (by omega)

end RoundOptVSS.Supplement.DevLC
end

section
/-! Phase 0: the integer stream moves to the heap. -/

namespace RoundOptVSS.Supplement.DevLC

open RoundOptVSS RoundOptVSS.Supplement

variable {𝔽 𝔼 : Type} [Field 𝔽] [Field 𝔼] [Algebra 𝔽 𝔼]

def relocCode (C q : ℕ) : List Instr :=
  [.iadd 1 0 0, .iadd 1 1 1, .iconst 2 30, .iadd 1 1 2, .iconst C 1, .isub 0 0 C,
   .iload 2 0, .istore 1 2, .iconst 2 0, .istore 0 2, .iconst C 1, .isub 0 0 C, .iconst C 4,
   .isub 1 1 C, .iblt C 0 q]

def fieldA (C : ℕ) : List Instr :=
  [.iadd 1 0 0, .iadd 1 1 1, .iconst 2 34, .iadd 1 1 2, .fstore 1 0, .iconst 2 4, .isub 1 1 2,
   .iconst C 1, .isub 0 0 C]

def fieldL (C q : ℕ) : List Instr :=
  [.fload 0 0, .fstore 1 0, .fzero 0, .fstore 0 0, .iconst C 1, .isub 0 0 C, .isub 1 1 2,
   .iconst C 0, .iblt C 0 q]

def fieldE : List Instr :=
  [.iadd 1 0 0, .iadd 1 1 1, .iconst 2 34, .iadd 1 1 2, .fload 0 1, .iconst 2 34, .fstore 2 0,
   .fzero 0]

def writeCode (C : ℕ) (w2 wC : ℤ) : List Instr :=
  [.iconst 34 3, .iconst 38 3, .iconst 42 w2, .iconst (4 * C + 34) wC,
   .iconst (4 * (7 - C) + 34) 0, .iadd (4 * (7 - C) + 34) (4 * (7 - C) + 34) (7 - C),
   .iconst 0 0, .iconst 1 0, .iconst 2 0, .iconst 3 0, .iconst 4 1, .iconst 8 4]

def leafCode (C p0 n0 : ℕ) (w2 wC : ℤ) (b e : ℕ) : List Instr :=
  [.iconst 0 p0, .iconst 1 n0] ++ (parseCode C (b + 2) ++ (fieldA C ++ (fieldL C (b + 28) ++
    ([.iconst 0 p0, .iconst 1 n0] ++ (parseCode C (b + 39) ++ (fieldE ++
    (relocCode C (b + 70) ++ (writeCode C w2 wC ++ [.iblt 0 4 e]))))))))

theorem leafCode_length (C p0 n0 : ℕ) (w2 wC : ℤ) (b e : ℕ) :
    (leafCode C p0 n0 w2 wC b e).length = 92 := rfl

/-- The integer stream `l` has been moved to the heap. -/
structure Moved (l : List ℤ) (m m' : Mem 𝔼) : Prop where
  fv : ∀ k < l.length, m'.fr (4 * k + 34) = m.fr k
  fs : ∀ r, r % 4 = 1 → m'.fr r = 0
  r0 : m'.ir 0 = 0
  r4 : m'.ir 4 = 1
  r8 : m'.ir 8 = 4
  val : ∀ k, m'.ir (4 * k + 34) = l.getD k 0
  s : ∀ r, r % 4 = 1 → m'.ir r = 0

/-- During the relocation: positions above `s` have been moved. -/
structure RInv (C : ℕ) (l : List ℤ) (s : ℕ) (m : Mem 𝔼) : Prop where
  S : m.ir 0 = s
  D : m.ir 1 = ((4 * s + 34 : ℕ) : ℤ)
  dst : ∀ j, s < j → j < l.length → m.ir (4 * j + 34) = l.getD j 0
  oth : ∀ r, r ≠ 0 → r ≠ 1 → r ≠ 2 → r ≠ C →
    (∀ j, s < j → j < l.length → r ≠ 4 * j + 34) →
    m.ir r = if s < r ∧ r < l.length then 0 else l.getD r 0

theorem reloc_loop {prog : Program} {C q : ℕ} (hC : C = 3 ∨ C = 4)
    (hh : Has prog q [.iload 2 0, .istore 1 2, .iconst 2 0, .istore 0 2, .iconst C 1,
      .isub 0 0 C, .iconst C 4, .isub 1 1 C, .iblt C 0 q])
    (l : List ℤ) : ∀ (d : ℕ) (m : Mem 𝔼), 5 + d < l.length → RInv C l (5 + d) m →
    ∃ m', Reach 𝔽 prog (m.st q) (m'.st (q + 9)) (9 * (d + 1)) ∧ m'.fr = m.fr ∧ RInv C l 4 m' := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro m hlt I
    set s := 5 + d with hs
    have hC0 : C ≠ 0 := by omega
    have hC1 : C ≠ 1 := by omega
    have hC2 : C ≠ 2 := by omega
    have hCs : s ≠ C := by omega
    have hs0 : s ≠ 0 := by omega
    have hs1 : s ≠ 1 := by omega
    have hs2 : s ≠ 2 := by omega
    set n1 := eff (.iload 2 0) m with hn1
    set n2 := eff (.istore 1 2) n1 with hn2
    set n3 := eff (.iconst 2 0) n2 with hn3
    set n4 := eff (.istore 0 2) n3 with hn4
    set n5 := eff (.iconst C 1) n4 with hn5
    set n6 := eff (.isub 0 0 C) n5 with hn6
    set n7 := eff (.iconst C 4) n6 with hn7
    set n8 := eff (.isub 1 1 C) n7 with hn8
    have eight : Reach 𝔽 prog (m.st q) (n8.st (q + 8)) 8 := by
      have h := reach_list (𝔽 := 𝔽) (prog := prog)
        [.iload 2 0, .istore 1 2, .iconst 2 0, .istore 0 2, .iconst C 1, .isub 0 0 C,
          .iconst C 4, .isub 1 1 C] q (has_take (d := [.iblt C 0 q]) hh) rfl m
      exact h
    have hv : m.ir s = l.getD s 0 := by
      rw [I.oth s hs0 hs1 hs2 hCs (fun j hj _ => by omega), if_neg (by omega)]
    have e1 : n1.ir = Function.update m.ir 2 (l.getD s 0) := by
      simp only [hn1, eff, I.S, Int.toNat_natCast, hv]
    have e2 : n2.ir = Function.update n1.ir (4 * s + 34) (l.getD s 0) := by
      have a : n1.ir 1 = ((4 * s + 34 : ℕ) : ℤ) := by
        rw [e1, Function.update_of_ne (by omega), I.D]
      have b : n1.ir 2 = l.getD s 0 := by rw [e1, Function.update_self]
      simp only [hn2, eff, a, b, Int.toNat_natCast]
    have e3 : n3.ir = Function.update n2.ir 2 0 := rfl
    have e4 : n4.ir = Function.update n3.ir s 0 := by
      have a : n3.ir 0 = (s : ℤ) := by
        rw [e3, Function.update_of_ne (by omega), e2, Function.update_of_ne (by omega), e1,
          Function.update_of_ne (by omega), I.S]
      have b : n3.ir 2 = 0 := by rw [e3, Function.update_self]
      simp only [hn4, eff, a, b, Int.toNat_natCast]
    have other : ∀ r, r ≠ 0 → r ≠ 1 → r ≠ 2 → r ≠ C →
        n8.ir r = if r = s then 0 else if r = 4 * s + 34 then l.getD s 0 else m.ir r := by
      intro r h0 h1 h2 h3
      have : n8.ir r = n4.ir r := by
        simp only [hn8, hn7, hn6, hn5, eff, Function.update_apply, if_neg h0, if_neg h1,
          if_neg h3]
      rw [this, e4, e3, e2, e1]
      simp only [Function.update_apply, if_neg h2]
    have n40 : n4.ir 0 = (s : ℤ) := by
      rw [e4, Function.update_of_ne (by omega), e3, Function.update_of_ne (by omega), e2,
        Function.update_of_ne (by omega), e1, Function.update_of_ne (by omega), I.S]
    have n41 : n4.ir 1 = ((4 * s + 34 : ℕ) : ℤ) := by
      rw [e4, Function.update_of_ne (by omega), e3, Function.update_of_ne (by omega), e2,
        Function.update_of_ne (by omega), e1, Function.update_of_ne (by omega), I.D]
    have f0 : n8.ir 0 = ((s - 1 : ℕ) : ℤ) := by
      simp [hn8, hn7, hn6, hn5, eff, Function.update_apply, n40, hC0, hC1, Ne.symm hC0,
        Ne.symm hC1]
      omega
    have f1 : n8.ir 1 = ((4 * (s - 1) + 34 : ℕ) : ℤ) := by
      simp [hn8, hn7, hn6, hn5, eff, Function.update_apply, n41, hC0, hC1, Ne.symm hC0,
        Ne.symm hC1]
      omega
    have fC : n8.ir C = 4 := by
      simp [hn8, hn7, eff, Function.update_apply, hC1]
    have J : RInv C l (s - 1) n8 := by
      refine ⟨f0, f1, fun j hj hjl => ?_, fun r h0 h1 h2 h3 hr => ?_⟩
      · rw [other _ (by omega) (by omega) (by omega) (by omega), if_neg (by omega)]
        by_cases h : j = s
        · rw [if_pos (by omega), h]
        · rw [if_neg (by omega)]
          exact I.dst j (by omega) hjl
      · have hne : r ≠ 4 * s + 34 := hr s (by omega) hlt
        rw [other r h0 h1 h2 h3]
        by_cases h : r = s
        · rw [if_pos h, if_pos (by omega)]
        · rw [if_neg h, if_neg hne, I.oth r h0 h1 h2 h3 (fun j hj hjl => hr j (by omega) hjl)]
          exact if_congr (by omega) rfl rfl
    have fr : n8.fr = m.fr := rfl
    have br : prog[q + 8]? = some (.iblt C 0 q) := by
      rw [hh 8 (by simp)]; rfl
    by_cases hd : d = 0
    · have c : ¬ n8.ir C < n8.ir 0 := by rw [fC, f0]; omega
      refine ⟨n8, ?_, fr, ?_⟩
      · exact (eight.trans (reach_jge br c)).mono (by omega)
      · have : s - 1 = 4 := by omega
        rwa [this] at J
    · have c : n8.ir C < n8.ir 0 := by rw [fC, f0]; omega
      have e : s - 1 = 5 + (d - 1) := by omega
      rw [e] at J
      obtain ⟨m', r, f, K⟩ := ih (d - 1) (by omega) n8 (by omega) J
      exact ⟨m', ((eight.trans (reach_jlt br c)).trans r).mono (by omega), f.trans fr, K⟩

/-- During the field relocation: positions above `s` have been moved. -/
structure FInv (g : ℕ → 𝔼) (L s : ℕ) (m : Mem 𝔼) : Prop where
  S : m.ir 0 = s
  D : m.ir 1 = ((4 * s + 34 : ℕ) : ℤ)
  four : m.ir 2 = 4
  save : m.fr (4 * L + 34) = g 0
  dst : ∀ j, s < j → j < L → m.fr (4 * j + 34) = g j
  oth : ∀ r, r ≠ 0 → r ≠ 4 * L + 34 → (∀ j, s < j → j < L → r ≠ 4 * j + 34) →
    m.fr r = if s < r ∧ r < L then 0 else g r

theorem field_loop {prog : Program} {C q : ℕ} (hC : C = 3 ∨ C = 4)
    (hh : Has prog q (fieldL C q)) (g : ℕ → 𝔼) (L : ℕ) :
    ∀ (d : ℕ) (m : Mem 𝔼), 1 + d < L → FInv g L (1 + d) m →
    ∃ m', Reach 𝔽 prog (m.st q) (m'.st (q + 9)) (9 * (d + 1)) ∧ Scr C m' m' ∧
      (∀ r, r ≠ 0 → r ≠ 1 → r ≠ C → m'.ir r = m.ir r) ∧ FInv g L 0 m' := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro m hlt I
    set s := 1 + d with hs
    have hC0 : C ≠ 0 := by omega
    have hC1 : C ≠ 1 := by omega
    have hC2 : C ≠ 2 := by omega
    set n1 := eff (.fload 0 0) m with hn1
    set n2 := eff (.fstore 1 0) n1 with hn2
    set n3 := eff (.fzero 0) n2 with hn3
    set n4 := eff (.fstore 0 0) n3 with hn4
    set n5 := eff (.iconst C 1) n4 with hn5
    set n6 := eff (.isub 0 0 C) n5 with hn6
    set n7 := eff (.isub 1 1 2) n6 with hn7
    set n8 := eff (.iconst C 0) n7 with hn8
    have eight : Reach 𝔽 prog (m.st q) (n8.st (q + 8)) 8 := by
      have h := reach_list (𝔽 := 𝔽) (prog := prog)
        [.fload 0 0, .fstore 1 0, .fzero 0, .fstore 0 0, .iconst C 1, .isub 0 0 C,
          .isub 1 1 2, .iconst C 0] q (has_take (d := [.iblt C 0 q]) hh) rfl m
      exact h
    have hv : m.fr s = g s := by
      rw [I.oth s (by omega) (by omega) (fun j hj _ => by omega), if_neg (by omega)]
    have e1 : n1.fr = Function.update m.fr 0 (g s) := by
      simp only [hn1, eff, I.S, Int.toNat_natCast, hv]
    have e2 : n2.fr = Function.update n1.fr (4 * s + 34) (g s) := by
      have a : n1.ir 1 = ((4 * s + 34 : ℕ) : ℤ) := I.D
      have b : n1.fr 0 = g s := by rw [e1, Function.update_self]
      simp only [hn2, eff, a, b, Int.toNat_natCast]
    have e3 : n3.fr = Function.update n2.fr 0 0 := rfl
    have e4 : n4.fr = Function.update n3.fr s 0 := by
      have a : n3.ir 0 = (s : ℤ) := I.S
      have b : n3.fr 0 = 0 := by rw [e3, Function.update_self]
      simp only [hn4, eff, a, b, Int.toNat_natCast]
    have e8 : n8.fr = n4.fr := rfl
    have other : ∀ r, r ≠ 0 →
        n8.fr r = if r = s then 0 else if r = 4 * s + 34 then g s else m.fr r := by
      intro r hr
      rw [e8, e4, e3, e2, e1]
      simp only [Function.update_apply, if_neg hr]
    have i40 : n4.ir 0 = (s : ℤ) := I.S
    have i41 : n4.ir 1 = ((4 * s + 34 : ℕ) : ℤ) := I.D
    have i42 : n4.ir 2 = 4 := I.four
    have f0 : n8.ir 0 = ((s - 1 : ℕ) : ℤ) := by
      simp [hn8, hn7, hn6, hn5, eff, Function.update_apply, i40, hC0, Ne.symm hC0]
      omega
    have f1 : n8.ir 1 = ((4 * (s - 1) + 34 : ℕ) : ℤ) := by
      simp [hn8, hn7, hn6, hn5, eff, Function.update_apply, i41, i42, hC0, hC1, hC2,
        Ne.symm hC0, Ne.symm hC1, Ne.symm hC2]
      omega
    have f2 : n8.ir 2 = 4 := by
      simp [hn8, hn7, hn6, hn5, eff, Function.update_apply, i42, Ne.symm hC2]
    have fC : n8.ir C = 0 := by simp [hn8, eff]
    have keep : ∀ r, r ≠ 0 → r ≠ 1 → r ≠ C → n8.ir r = m.ir r := by
      intro r a b c
      have : n4.ir r = m.ir r := rfl
      rw [← this]
      simp only [hn8, hn7, hn6, hn5, eff, Function.update_apply, if_neg a, if_neg b, if_neg c]
    have J : FInv g L (s - 1) n8 := by
      refine ⟨f0, f1, f2, ?_, fun j hj hjl => ?_, fun r a b hr => ?_⟩
      · rw [other _ (by omega), if_neg (by omega), if_neg (by omega)]
        exact I.save
      · rw [other _ (by omega), if_neg (by omega)]
        by_cases h : j = s
        · rw [if_pos (by omega), h]
        · rw [if_neg (by omega)]
          exact I.dst j (by omega) hjl
      · have hne : r ≠ 4 * s + 34 := hr s (by omega) hlt
        rw [other r a]
        by_cases h : r = s
        · rw [if_pos h, if_pos (by omega)]
        · rw [if_neg h, if_neg hne, I.oth r a b (fun j hj hjl => hr j (by omega) hjl)]
          exact if_congr (by omega) rfl rfl
    have br : prog[q + 8]? = some (.iblt C 0 q) := by
      rw [hh 8 (by simp [fieldL])]; rfl
    by_cases hd : d = 0
    · have c : ¬ n8.ir C < n8.ir 0 := by rw [fC, f0]; omega
      refine ⟨n8, ?_, ⟨rfl, fun _ _ _ _ _ => rfl⟩, keep, ?_⟩
      · exact (eight.trans (reach_jge br c)).mono (by omega)
      · have : s - 1 = 0 := by omega
        rwa [this] at J
    · have c : n8.ir C < n8.ir 0 := by rw [fC, f0]; omega
      have e : s - 1 = 1 + (d - 1) := by omega
      rw [e] at J
      obtain ⟨m', r, sc, k, K⟩ := ih (d - 1) (by omega) n8 (by omega) J
      exact ⟨m', ((eight.trans (reach_jlt br c)).trans r).mono (by omega), sc,
        fun r a b c => (k r a b c).trans (keep r a b c), K⟩

set_option maxHeartbeats 4000000 in
theorem leaf_run {prog : Program} {C p0 n0 b e : ℕ} {w2 wC : ℤ} (hC : C = 3 ∨ C = 4)
    (hh : Has prog b (leafCode C p0 n0 w2 wC b e))
    (l : List ℤ) (vs : List (MVal 𝔼)) (hvs : vs ≠ []) (hn : vs.length = n0)
    (hrest : l.drop p0 = intsL vs) (hp : C < p0) (hL : 6 ≤ l.length)
    (h0 : l.getD 0 0 = 3) (h1 : l.getD 1 0 = 3) (h2 : l.getD 2 0 = w2) (h3 : l.getD C 0 = wC)
    (m : Mem 𝔼) (d : Data0 C l m) (hfr : ∀ r, l.length ≤ r → m.fr r = 0) :
    ∃ m', Reach 𝔽 prog (m.st b) (m'.st e) (60 * l.length + 90) ∧ Moved l m m' := by
  unfold leafCode at hh
  have hC0 : C ≠ 0 := by omega
  have hC1 : C ≠ 1 := by omega
  have hC2 : C ≠ 2 := by omega
  have h_init := has_take hh
  have h_a := has_drop hh (n := 2) rfl
  have h_parse := has_take h_a
  have h_f := has_drop h_a (n := 17) rfl
  have h_fieldA := has_take h_f
  have h_g := has_drop h_f (n := 9) rfl
  have h_fieldL := has_take h_g
  have h_h := has_drop h_g (n := 9) rfl
  have h_init2 := has_take h_h
  have h_i := has_drop h_h (n := 2) rfl
  have h_parse2 := has_take h_i
  have h_j := has_drop h_i (n := 17) rfl
  have h_fieldE := has_take h_j
  have h_b := has_drop h_j (n := 8) rfl
  have h_reloc := has_take h_b
  have h_c := has_drop h_b (n := 15) rfl
  have h_write := has_take h_c
  have h_jump := has_drop h_c (n := 12) rfl
  -- initialise and parse, from any state with the data in place
  have lenle : (intsL vs).length ≤ l.length := by
    rw [← hrest, List.length_drop]; omega
  have getL : ∀ (x : ℕ), Has prog x [.iconst 0 p0, .iconst 1 n0] →
      Has prog (x + 2) (parseCode C (x + 2)) → ∀ m : Mem 𝔼, Data0 C l m →
      ∃ m', Reach 𝔽 prog (m.st x) (m'.st (x + 19)) (12 * l.length + 2) ∧ Scr C m m' ∧
        m'.ir 0 = l.length := by
    intro x hi hp' m d
    set m1 := effs [.iconst 0 p0, .iconst 1 n0] m with hm1
    have r1 : Reach 𝔽 prog (m.st x) (m1.st (x + 2)) 2 := reach_list _ _ hi rfl m
    have s1 : Scr C m m1 := by
      refine ⟨rfl, fun r a0 a1 a2 a3 => ?_⟩
      simp only [hm1, effs, List.foldl_cons, List.foldl_nil, eff, Function.update_apply,
        if_neg a0, if_neg a1]
    have P : Pend C l vs p0 m1 := by
      refine ⟨s1.data d, ?_, ?_, hrest, hp⟩
      · simp [hm1, effs, eff, Function.update_apply]
      · simp [hm1, effs, eff, hn]
    obtain ⟨m2, r2, s2, e2, _⟩ := parse_loop (𝔽 := 𝔽) hC hp' l _ vs p0 m1 rfl hvs P
    refine ⟨m2, (r1.trans r2).mono (by omega), s1.trans s2, e2⟩
  have ep2 : b + 2 + 17 + 9 + 9 = b + 37 := by omega
  have ep3 : b + 37 + 2 = b + 39 := by omega
  rw [ep2] at h_init2 h_parse2
  rw [ep3] at h_parse2
  obtain ⟨m2, r2, s2, e2⟩ := getL b h_init h_parse m d
  have d2 : Data0 C l m2 := s2.data d
  have fr2 : m2.fr = m.fr := s2.1
  -- the field registers
  set g : ℕ → 𝔼 := m.fr with hg
  set L := l.length with hLd
  set f5 := effs [.iadd 1 0 0, .iadd 1 1 1, .iconst 2 34, .iadd 1 1 2] m2 with hf5
  have f5q : f5.ir 1 = ((4 * L + 34 : ℕ) : ℤ) := by
    simp [hf5, effs, eff, Function.update_apply, e2]
    omega
  have f50 : f5.ir 0 = (L : ℤ) := by simp [hf5, effs, eff, Function.update_apply, e2]
  set m3 := effs (fieldA C) m2 with hm3
  have r3 : Reach 𝔽 prog (m2.st (b + 2 + 17)) (m3.st (b + 2 + 17 + 9)) 9 :=
    reach_list _ _ h_fieldA rfl m2
  have m3e : m3 = effs [.fstore 1 0, .iconst 2 4, .isub 1 1 2, .iconst C 1, .isub 0 0 C] f5 :=
    rfl
  have m3fr : m3.fr = Function.update g (4 * L + 34) (g 0) := by
    have : m3.fr = (eff (.fstore 1 0) f5).fr := by rw [m3e]; rfl
    rw [this]
    have a : f5.fr = g := fr2
    simp only [eff, f5q, a, Int.toNat_natCast]
  have I3 : FInv g L (1 + (L - 2)) m3 := by
    have es : 1 + (L - 2) = L - 1 := by omega
    rw [es]
    refine ⟨?_, ?_, ?_, ?_, fun j hj hjl => by omega, fun r a0 a1 _ => ?_⟩
    · simp [m3e, effs, eff, Function.update_apply, f50, hC0, Ne.symm hC0]
      omega
    · simp [m3e, effs, eff, Function.update_apply, f5q, hC1, Ne.symm hC1, Ne.symm hC0]
      omega
    · simp [m3e, effs, eff, Function.update_apply, Ne.symm hC2]
    · rw [m3fr, Function.update_self]
    · rw [m3fr, Function.update_of_ne a1]
      split
      · omega
      · rfl
  have s3 : Scr C m2 m3 → True := fun _ => trivial
  have d3 : Data0 C l m3 := by
    intro r a0 a1 a2 a3
    have : m3.ir r = m2.ir r := by
      simp only [hm3, fieldA, effs, List.foldl_cons, List.foldl_nil, eff, Function.update_apply,
        if_neg a0, if_neg a1, if_neg a2, if_neg a3]
    rw [this]
    exact d2 r a0 a1 a2 a3
  have eL : b + 2 + 17 + 9 = b + 28 := by omega
  rw [eL] at h_fieldL r3
  obtain ⟨m4, r4, _, k4, J4⟩ := field_loop (𝔽 := 𝔽) hC h_fieldL g L (L - 2) m3 (by omega) I3
  have d4 : Data0 C l m4 := by
    intro r a0 a1 a2 a3
    rw [k4 r a0 a1 a3]
    exact d3 r a0 a1 a2 a3
  have e37 : b + 28 + 9 = b + 37 := by omega
  rw [e37] at r4
  obtain ⟨m5', r5', s5', e5'⟩ := getL (b + 37) h_init2 (by rw [ep3]; exact h_parse2) m4 d4
  have d5' : Data0 C l m5' := s5'.data d4
  have fr5' : m5'.fr = m4.fr := s5'.1
  set f6 := effs [.iadd 1 0 0, .iadd 1 1 1, .iconst 2 34, .iadd 1 1 2] m5' with hf6
  have f6q : f6.ir 1 = ((4 * L + 34 : ℕ) : ℤ) := by
    simp [hf6, effs, eff, Function.update_apply, e5']
    omega
  set m6 := effs fieldE m5' with hm6
  have eE : b + 37 + 2 + 17 = b + 56 := by omega
  have eE' : b + 37 + 19 = b + 56 := by omega
  have eE2 : b + 37 + 2 + 17 + 8 = b + 64 := by omega
  have r6 : Reach 𝔽 prog (m5'.st (b + 56)) (m6.st (b + 64)) 8 :=
    reach_list _ _ (by rw [eE] at h_fieldE; exact h_fieldE) rfl m5'
  have m6e : m6 = effs [.fload 0 1, .iconst 2 34, .fstore 2 0, .fzero 0] f6 := rfl
  have m6fr : ∀ r, r ≠ 0 → m6.fr r = if r = 34 then g 0 else m4.fr r := by
    intro r hr
    have a : f6.fr = m4.fr := fr5'
    have h1 : (eff (.fload 0 1) f6).fr = Function.update m4.fr 0 (g 0) := by
      simp only [eff, f6q, a, Int.toNat_natCast, J4.save]
    have h2 : m6.fr = Function.update (Function.update (Function.update m4.fr 0 (g 0)) 34
        (g 0)) 0 0 := by
      have : m6.fr = Function.update (Function.update (eff (.fload 0 1) f6).fr 34
          ((eff (.fload 0 1) f6).fr 0)) 0 0 := by
        rw [m6e]
        simp [effs, eff]
      rw [this, h1, Function.update_self]
    rw [h2]
    simp only [Function.update_apply, if_neg hr]
  have Fv : ∀ k < L, m6.fr (4 * k + 34) = g k := by
    intro k hk
    rw [m6fr _ (by omega)]
    by_cases h : k = 0
    · rw [if_pos (by omega), h]
    · rw [if_neg (by omega)]
      exact J4.dst k (by omega) hk
  have Fs : ∀ r, r % 4 = 1 → m6.fr r = 0 := by
    intro r hr
    rw [m6fr r (by omega), if_neg (by omega),
      J4.oth r (by omega) (by omega) (fun j _ _ => by omega)]
    split
    · rfl
    · exact hfr r (by omega)
  have d6 : Data0 C l m6 := by
    intro r a0 a1 a2 a3
    have : m6.ir r = m5'.ir r := by
      simp only [hm6, fieldE, effs, List.foldl_cons, List.foldl_nil, eff, Function.update_apply,
        if_neg a1, if_neg a2]
    rw [this]
    exact d5' r a0 a1 a2 a3
  have m60 : m6.ir 0 = (L : ℤ) := by
    simp [hm6, fieldE, effs, eff, Function.update_apply, e5']
  -- relocation
  have h_pre : Has prog (b + 64) [.iadd 1 0 0, .iadd 1 1 1, .iconst 2 30, .iadd 1 1 2,
      .iconst C 1, .isub 0 0 C] := by
    rw [eE2] at h_reloc
    exact has_take (d := [.iload 2 0, .istore 1 2, .iconst 2 0, .istore 0 2, .iconst C 1,
      .isub 0 0 C, .iconst C 4, .isub 1 1 C, .iblt C 0 (b + 70)]) h_reloc
  have h_loop : Has prog (b + 70) [.iload 2 0, .istore 1 2, .iconst 2 0, .istore 0 2,
      .iconst C 1, .isub 0 0 C, .iconst C 4, .isub 1 1 C, .iblt C 0 (b + 70)] := by
    rw [eE2] at h_reloc
    exact has_drop (c := [.iadd 1 0 0, .iadd 1 1 1, .iconst 2 30, .iadd 1 1 2,
      .iconst C 1, .isub 0 0 C]) (n := 6) h_reloc rfl
  set m7 := effs [.iadd 1 0 0, .iadd 1 1 1, .iconst 2 30, .iadd 1 1 2,
      .iconst C 1, .isub 0 0 C] m6 with hm7
  have r7 : Reach 𝔽 prog (m6.st (b + 64)) (m7.st (b + 70)) 6 := reach_list _ _ h_pre rfl m6
  have I : RInv C l (5 + (l.length - 6)) m7 := by
    have es : 5 + (l.length - 6) = l.length - 1 := by omega
    rw [es]
    refine ⟨?_, ?_, fun j hj hjl => by omega, fun r a0 a1 a2 a3 _ => ?_⟩
    · simp [hm7, effs, eff, Function.update_apply, m60, hC0, hC1, Ne.symm hC0, Ne.symm hC1]
      omega
    · simp [hm7, effs, eff, Function.update_apply, m60, hC0, hC1, Ne.symm hC0, Ne.symm hC1,
        Ne.symm hC2]
      omega
    · have : m7.ir r = m6.ir r := by
        simp only [hm7, effs, List.foldl_cons, List.foldl_nil, eff, Function.update_apply,
          if_neg a0, if_neg a1, if_neg a2, if_neg a3]
      rw [this, d6 r a0 a1 a2 a3, if_neg (by omega)]
  obtain ⟨m4', r4', f4', J⟩ := reloc_loop (𝔽 := 𝔽) hC h_loop l (l.length - 6) m7 (by omega) I
  have fr4' : m4'.fr = m6.fr := f4'
  -- write the first five positions
  set m5 := effs (writeCode C w2 wC) m4' with hm5
  have r5 : Reach 𝔽 prog (m4'.st (b + 70 + 9)) (m5.st (b + 91)) 12 := by
    have := reach_list (𝔽 := 𝔽) (prog := prog) (writeCode C w2 wC) _ h_write rfl m4'
    have e : b + 70 + 9 = b + 2 + 17 + 9 + 9 + 2 + 17 + 8 + 15 := by omega
    have e' : b + 91 = b + 2 + 17 + 9 + 9 + 2 + 17 + 8 + 15 + (writeCode C w2 wC).length := by
      simp [writeCode]
    rw [e, e']
    exact this
  have hK : m4'.ir (7 - C) = l.getD (7 - C) 0 := by
    rw [J.oth _ (by omega) (by omega) (by omega) (by omega) (fun j _ _ => by omega),
      if_neg (by omega)]
  have low : m5.ir 0 = 0 ∧ m5.ir 1 = 0 ∧ m5.ir 4 = 1 ∧ m5.ir 8 = 4 := by
    simp [hm5, writeCode, effs, eff, Function.update_apply]
  have high : ∀ r, 5 ≤ r → r ≠ 8 → m5.ir r =
      if r = 34 then 3 else if r = 38 then 3 else if r = 42 then w2
      else if r = 4 * C + 34 then wC else if r = 4 * (7 - C) + 34 then l.getD (7 - C) 0
      else m4'.ir r := by
    intro r hr hr8
    have n0' : r ≠ 0 := by omega
    have n1' : r ≠ 1 := by omega
    have n2' : r ≠ 2 := by omega
    have n3' : r ≠ 3 := by omega
    have n4' : r ≠ 4 := by omega
    rcases hC with rfl | rfl
    · simp only [hm5, writeCode, effs, List.foldl_cons, List.foldl_nil, eff,
        Function.update_apply, if_neg n0', if_neg n1', if_neg n2', if_neg n3', if_neg n4',
        if_neg hr8]
      norm_num [hK]
      split_ifs <;> first | rfl | omega
    · simp only [hm5, writeCode, effs, List.foldl_cons, List.foldl_nil, eff,
        Function.update_apply, if_neg n0', if_neg n1', if_neg n2', if_neg n3', if_neg n4',
        if_neg hr8]
      norm_num [hK]
      split_ifs <;> first | rfl | omega
  have fr5 : m5.fr = m6.fr := (show m5.fr = m4'.fr from rfl).trans fr4'
  have M : Moved l m m5 := by
    refine ⟨fun k hk => by rw [fr5]; exact Fv k hk, fun r hr => by rw [fr5]; exact Fs r hr,
      low.1, low.2.2.1, low.2.2.2, fun k => ?_, fun r hr => ?_⟩
    · rw [high _ (by omega) (by omega)]
      by_cases k0 : k = 0
      · rw [if_pos (by omega), k0, h0]
      rw [if_neg (by omega)]
      by_cases k1 : k = 1
      · rw [if_pos (by omega), k1, h1]
      rw [if_neg (by omega)]
      by_cases k2 : k = 2
      · rw [if_pos (by omega), k2, h2]
      rw [if_neg (by omega)]
      by_cases kC : k = C
      · rw [if_pos (by omega), kC, h3]
      rw [if_neg (by omega)]
      by_cases kK : k = 7 - C
      · rw [if_pos (by omega), kK]
      rw [if_neg (by omega)]
      have k5 : 4 < k := by omega
      by_cases kl : k < l.length
      · exact J.dst k k5 kl
      · rw [J.oth _ (by omega) (by omega) (by omega) (by omega) (fun j _ _ => by omega),
          if_neg (by omega), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    · by_cases r1' : r = 1
      · rw [r1']; exact low.2.1
      rw [high r (by omega) (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega),
        J.oth r (by omega) r1' (by omega) (by omega) (fun j _ _ => by omega)]
      split
      · rfl
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
        rfl
  have jmp : prog[b + 91]? = some (.iblt 0 4 e) := by
    have := h_jump.head
    rwa [show b + 2 + 17 + 9 + 9 + 2 + 17 + 8 + 15 + 12 = b + 91 by omega] at this
  have r8 := reach_jlt (𝔽 := 𝔽) (m := m5) jmp (by rw [M.r0, M.r4]; omega)
  have a1 : b + 2 + 17 = b + 19 := by omega
  have a2 : b + 37 + 19 = b + 56 := by omega
  rw [a1] at r3
  rw [a2] at r5'
  exact ⟨m5, (((((((((r2.trans (by rw [a1] at *; exact r3)).trans r4).trans r5').trans
    r6).trans r7).trans r4').trans r5).trans r8)).mono (by omega), M⟩

/-! ## The dispatch on the first positions -/

def phase0Code (b : ℕ) : List Instr :=
  [.iconst 0 1, .iblt 2 0 (b + 104), .iconst 0 2, .iblt 2 0 (b + 196), .iconst 0 3,
    .iblt 2 0 (b + 288), .iconst 0 1, .iblt 3 0 (b + 380), .iconst 0 2, .iblt 3 0 (b + 472),
    .iconst 0 3, .iblt 3 0 (b + 564)] ++
  (leafCode 3 4 5 3 3 (b + 12) (b + 656) ++
  (leafCode 4 5 3 0 3 (b + 104) (b + 656) ++
  (leafCode 3 4 3 1 3 (b + 196) (b + 656) ++
  (leafCode 3 4 3 2 3 (b + 288) (b + 656) ++
  (leafCode 3 5 3 3 0 (b + 380) (b + 656) ++
  (leafCode 3 4 3 3 1 (b + 472) (b + 656) ++
  leafCode 3 4 3 3 2 (b + 564) (b + 656)))))))

def phase0 : Blk := ⟨656, phase0Code, fun b => by
  simp only [phase0Code, List.length_append, leafCode_length, List.length_cons, List.length_nil]⟩

theorem phase0_run (parP X Y Z : MVal 𝔼) (m : Mem 𝔼)
    (hm : ∀ r, m.ir r = (MVal.cons (.cons parP (.cons X Y)) Z).ints.getD r 0)
    (hfr : ∀ r, (MVal.cons (.cons parP (.cons X Y)) Z).ints.length ≤ r → m.fr r = 0) :
    Run 𝔽 phase0 m (60 * (MVal.cons (.cons parP (.cons X Y)) Z).ints.length + 120)
      (fun m' => Moved (MVal.cons (.cons parP (.cons X Y)) Z).ints m m') := by
  intro prog base hh
  set l := (MVal.cons (.cons parP (.cons X Y)) Z).ints with hl
  have hl' : l = 3 :: 3 :: (parP.ints ++ (3 :: (X.ints ++ Y.ints)) ++ Z.ints) := by
    simp [hl, MVal.ints]
  change Has prog base (phase0Code base) at hh
  unfold phase0Code at hh
  have hd := has_take hh
  have h1 := has_drop hh (n := 12) rfl
  have L1 := has_take h1
  have h2 := has_drop h1 (n := 92) rfl
  have L2 := has_take h2
  have h3 := has_drop h2 (n := 92) rfl
  have L3 := has_take h3
  have h4 := has_drop h3 (n := 92) rfl
  have L4 := has_take h4
  have h5 := has_drop h4 (n := 92) rfl
  have L5 := has_take h5
  have h6 := has_drop h5 (n := 92) rfl
  have L6 := has_take h6
  have L7 := has_drop h6 (n := 92) rfl
  have e2 : base + 12 + 92 = base + 104 := by omega
  have e3 : base + 104 + 92 = base + 196 := by omega
  have e4 : base + 196 + 92 = base + 288 := by omega
  have e5 : base + 288 + 92 = base + 380 := by omega
  have e6 : base + 380 + 92 = base + 472 := by omega
  have e7 : base + 472 + 92 = base + 564 := by omega
  simp only [e2, e3, e4, e5, e6, e7] at L2 L3 L4 L5 L6 L7
  have lenX : 1 ≤ X.ints.length := by cases X <;> simp [MVal.ints]
  have lenY : 1 ≤ Y.ints.length := by cases Y <;> simp [MVal.ints]
  have lenZ : 1 ≤ Z.ints.length := by cases Z <;> simp [MVal.ints]
  have lenP : 1 ≤ parP.ints.length := by cases parP <;> simp [MVal.ints]
  have hL : 6 ≤ l.length := by rw [hl']; simp; omega
  have at_ : ∀ k (i : Instr), ([.iconst 0 1, .iblt 2 0 (base + 104), .iconst 0 2,
      .iblt 2 0 (base + 196), .iconst 0 3, .iblt 2 0 (base + 288), .iconst 0 1,
      .iblt 3 0 (base + 380), .iconst 0 2, .iblt 3 0 (base + 472), .iconst 0 3,
      .iblt 3 0 (base + 564)] : List Instr)[k]? = some i → prog[base + k]? = some i := by
    intro k i hk
    rw [hd k (by
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at hk
      simp at hk), hk]
  -- one test: set register 0 and branch
  have test : ∀ (m0 : Mem 𝔼) (k r target : ℕ) (c : ℤ), r ≠ 0 →
      prog[base + k]? = some (.iconst 0 c) → prog[base + (k + 1)]? = some (.iblt r 0 target) →
      (∀ q, q ≠ 0 → m0.ir q = l.getD q 0) →
      ∃ m1 : Mem 𝔼, m1.fr = m0.fr ∧ (∀ q, q ≠ 0 → m1.ir q = l.getD q 0) ∧
        Reach 𝔽 prog (m0.st (base + k))
          (m1.st (if l.getD r 0 < c then target else base + (k + 2))) 2 := by
    intro m0 k r target c hr a b hq
    have r1 := reach_straight (𝔽 := 𝔽) (m := m0) a rfl
    set m1 := eff (.iconst 0 c) m0 with hm1
    have q1 : ∀ q, q ≠ 0 → m1.ir q = l.getD q 0 := by
      intro q hq0
      simp only [hm1, eff, Function.update_of_ne hq0]
      exact hq q hq0
    have r2 := reach_iblt (𝔽 := 𝔽) (m := m1) b
    have ec : m1.ir 0 = c := by simp [hm1, eff]
    rw [q1 r hr, ec] at r2
    exact ⟨m1, rfl, q1, r1.trans r2⟩
  have hm0 : ∀ q, q ≠ 0 → m.ir q = l.getD q 0 := fun q _ => hm q
  have data : ∀ (C : ℕ) (m1 : Mem 𝔼), (∀ q, q ≠ 0 → m1.ir q = l.getD q 0) → Data0 C l m1 :=
    fun C m1 h r h0 _ _ _ => h r h0
  have fin : ∀ (m1 m' : Mem 𝔼), m1.fr = m.fr → Moved l m1 m' → Moved l m m' :=
    fun m1 m' f M => ⟨fun k hk => by rw [← f]; exact M.fv k hk, M.fs, M.r0, M.r4, M.r8, M.val,
      M.s⟩
  have zf : ∀ m1 : Mem 𝔼, m1.fr = m.fr → ∀ r, l.length ≤ r → m1.fr r = 0 :=
    fun m1 f r hr => by rw [f]; exact hfr r hr
  have g0 : l.getD 0 0 = 3 := by rw [hl']; rfl
  have g1 : l.getD 1 0 = 3 := by rw [hl']; rfl
  have endpc : base + phase0.len = base + 656 := rfl
  rw [endpc]
  cases parP with
  | int z =>
    have el : l = 3 :: 3 :: 0 :: z :: 3 :: (X.ints ++ Y.ints ++ Z.ints) := by
      rw [hl']; simp [MVal.ints]
    obtain ⟨m1, f1, q1, t1⟩ := test m 0 2 (base + 104) 1 (by omega) (at_ 0 _ rfl) (at_ 1 _ rfl) hm0
    rw [if_pos (by rw [el]; simp), Nat.add_zero] at t1
    obtain ⟨m', r, M⟩ := leaf_run (𝔽 := 𝔽) (Or.inr rfl) L2 l [X, Y, Z] (by simp) rfl
      (by rw [el]; simp [intsL]) (by omega) hL g0 g1 (by rw [el]; rfl) (by rw [el]; rfl)
      m1 (data _ _ q1) (zf _ f1)
    exact ⟨m', (t1.trans r).mono (by omega), fin _ _ f1 M⟩
  | fld x =>
    have el : l = 3 :: 3 :: 1 :: 3 :: (X.ints ++ Y.ints ++ Z.ints) := by
      rw [hl']; simp [MVal.ints]
    obtain ⟨m1, f1, q1, t1⟩ := test m 0 2 (base + 104) 1 (by omega) (at_ 0 _ rfl) (at_ 1 _ rfl) hm0
    rw [if_neg (by rw [el]; simp), Nat.add_zero] at t1
    obtain ⟨m2, f2, q2, t2⟩ := test m1 2 2 (base + 196) 2 (by omega) (at_ 2 _ rfl)
      (at_ 3 _ rfl) q1
    rw [if_pos (by rw [el]; simp)] at t2
    obtain ⟨m', r, M⟩ := leaf_run (𝔽 := 𝔽) (Or.inl rfl) L3 l [X, Y, Z] (by simp) rfl
      (by rw [el]; simp [intsL]) (by omega) hL g0 g1 (by rw [el]; rfl) (by rw [el]; rfl)
      m2 (data _ _ q2) (zf _ (f2.trans f1))
    exact ⟨m', ((t1.trans t2).trans r).mono (by omega), fin _ _ (f2.trans f1) M⟩
  | nil =>
    have el : l = 3 :: 3 :: 2 :: 3 :: (X.ints ++ Y.ints ++ Z.ints) := by
      rw [hl']; simp [MVal.ints]
    obtain ⟨m1, f1, q1, t1⟩ := test m 0 2 (base + 104) 1 (by omega) (at_ 0 _ rfl) (at_ 1 _ rfl) hm0
    rw [if_neg (by rw [el]; simp), Nat.add_zero] at t1
    obtain ⟨m2, f2, q2, t2⟩ := test m1 2 2 (base + 196) 2 (by omega) (at_ 2 _ rfl)
      (at_ 3 _ rfl) q1
    rw [if_neg (by rw [el]; simp)] at t2
    obtain ⟨m3, f3, q3, t3⟩ := test m2 4 2 (base + 288) 3 (by omega) (at_ 4 _ rfl)
      (at_ 5 _ rfl) q2
    rw [if_pos (by rw [el]; simp)] at t3
    obtain ⟨m', r, M⟩ := leaf_run (𝔽 := 𝔽) (Or.inl rfl) L4 l [X, Y, Z] (by simp) rfl
      (by rw [el]; simp [intsL]) (by omega) hL g0 g1 (by rw [el]; rfl) (by rw [el]; rfl)
      m3 (data _ _ q3) (zf _ (f3.trans (f2.trans f1)))
    exact ⟨m', (((t1.trans t2).trans t3).trans r).mono (by omega),
      fin _ _ (f3.trans (f2.trans f1)) M⟩
  | cons a c =>
    have el : l = 3 :: 3 :: 3 :: (a.ints ++ c.ints ++ (3 :: (X.ints ++ Y.ints)) ++ Z.ints) := by
      rw [hl']; simp [MVal.ints]
    have g2 : l.getD 2 0 = 3 := by rw [el]; rfl
    obtain ⟨m1, f1, q1, t1⟩ := test m 0 2 (base + 104) 1 (by omega) (at_ 0 _ rfl) (at_ 1 _ rfl) hm0
    rw [if_neg (by rw [g2]; omega), Nat.add_zero] at t1
    obtain ⟨m2, f2, q2, t2⟩ := test m1 2 2 (base + 196) 2 (by omega) (at_ 2 _ rfl)
      (at_ 3 _ rfl) q1
    rw [if_neg (by rw [g2]; omega)] at t2
    obtain ⟨m3, f3, q3, t3⟩ := test m2 4 2 (base + 288) 3 (by omega) (at_ 4 _ rfl)
      (at_ 5 _ rfl) q2
    rw [if_neg (by rw [g2]; omega)] at t3
    have T := (t1.trans t2).trans t3
    have F : m3.fr = m.fr := f3.trans (f2.trans f1)
    obtain ⟨m4, f4, q4, t4⟩ := test m3 6 3 (base + 380) 1 (by omega) (at_ 6 _ rfl)
      (at_ 7 _ rfl) q3
    cases a with
    | int z =>
      have el' : l = 3 :: 3 :: 3 :: 0 :: z :: (c.ints ++ (3 :: (X.ints ++ Y.ints)) ++ Z.ints) := by
        rw [el]; simp [MVal.ints]
      rw [if_pos (by rw [el']; simp)] at t4
      obtain ⟨m', r, M⟩ := leaf_run (𝔽 := 𝔽) (Or.inl rfl) L5 l [c, .cons X Y, Z] (by simp) rfl
        (by rw [el']; simp [intsL, MVal.ints]) (by omega) hL g0 g1 g2 (by rw [el']; rfl)
        m4 (data _ _ q4) (zf _ (f4.trans F))
      exact ⟨m', ((T.trans t4).trans r).mono (by omega), fin _ _ (f4.trans F) M⟩
    | fld x =>
      have el' : l = 3 :: 3 :: 3 :: 1 :: (c.ints ++ (3 :: (X.ints ++ Y.ints)) ++ Z.ints) := by
        rw [el]; simp [MVal.ints]
      rw [if_neg (by rw [el']; simp)] at t4
      obtain ⟨m5, f5, q5, t5⟩ := test m4 8 3 (base + 472) 2 (by omega) (at_ 8 _ rfl)
        (at_ 9 _ rfl) q4
      rw [if_pos (by rw [el']; simp)] at t5
      obtain ⟨m', r, M⟩ := leaf_run (𝔽 := 𝔽) (Or.inl rfl) L6 l [c, .cons X Y, Z] (by simp) rfl
        (by rw [el']; simp [intsL, MVal.ints]) (by omega) hL g0 g1 g2 (by rw [el']; rfl)
        m5 (data _ _ q5) (zf _ (f5.trans (f4.trans F)))
      exact ⟨m', (((T.trans t4).trans t5).trans r).mono (by omega),
        fin _ _ (f5.trans (f4.trans F)) M⟩
    | nil =>
      have el' : l = 3 :: 3 :: 3 :: 2 :: (c.ints ++ (3 :: (X.ints ++ Y.ints)) ++ Z.ints) := by
        rw [el]; simp [MVal.ints]
      rw [if_neg (by rw [el']; simp)] at t4
      obtain ⟨m5, f5, q5, t5⟩ := test m4 8 3 (base + 472) 2 (by omega) (at_ 8 _ rfl)
        (at_ 9 _ rfl) q4
      rw [if_neg (by rw [el']; simp)] at t5
      obtain ⟨m6, f6, q6, t6⟩ := test m5 10 3 (base + 564) 3 (by omega) (at_ 10 _ rfl)
        (at_ 11 _ rfl) q5
      rw [if_pos (by rw [el']; simp)] at t6
      obtain ⟨m', r, M⟩ := leaf_run (𝔽 := 𝔽) (Or.inl rfl) L7 l [c, .cons X Y, Z] (by simp) rfl
        (by rw [el']; simp [intsL, MVal.ints]) (by omega) hL g0 g1 g2 (by rw [el']; rfl)
        m6 (data _ _ q6) (zf _ (f6.trans (f5.trans (f4.trans F))))
      exact ⟨m', ((((T.trans t4).trans t5).trans t6).trans r).mono (by omega),
        fin _ _ (f6.trans (f5.trans (f4.trans F))) M⟩
    | cons x y =>
      have el' : l = 3 :: 3 :: 3 :: 3 :: (x.ints ++ y.ints ++ c.ints ++
          (3 :: (X.ints ++ Y.ints)) ++ Z.ints) := by
        rw [el]; simp [MVal.ints]
      have g3 : l.getD 3 0 = 3 := by rw [el']; rfl
      rw [if_neg (by rw [g3]; omega)] at t4
      obtain ⟨m5, f5, q5, t5⟩ := test m4 8 3 (base + 472) 2 (by omega) (at_ 8 _ rfl)
        (at_ 9 _ rfl) q4
      rw [if_neg (by rw [g3]; omega)] at t5
      obtain ⟨m6, f6, q6, t6⟩ := test m5 10 3 (base + 564) 3 (by omega) (at_ 10 _ rfl)
        (at_ 11 _ rfl) q5
      rw [if_neg (by rw [g3]; omega)] at t6
      obtain ⟨m', r, M⟩ := leaf_run (𝔽 := 𝔽) (Or.inl rfl) L1 l [x, y, c, .cons X Y, Z] (by simp)
        rfl (by rw [el']; simp [intsL, MVal.ints]) (by omega) hL g0 g1 g2 g3 m6 (data _ _ q6) (zf _ (f6.trans (f5.trans (f4.trans F))))
      exact ⟨m', ((((T.trans t4).trans t5).trans t6).trans r).mono (by omega),
        fin _ _ (f6.trans (f5.trans (f4.trans F))) M⟩

end RoundOptVSS.Supplement.DevLC
end

section
/-! The field stream moves to the heap; writing the output; the theorem. -/

namespace RoundOptVSS.Supplement.DevLC

open RoundOptVSS RoundOptVSS.Supplement

variable {𝔽 𝔼 : Type} [Field 𝔽] [Field 𝔼] [Algebra 𝔽 𝔼]

def dec (m : Mem 𝔼) : A 𝔼 :=
  ⟨fun k => m.ir (4 * k), fun k => m.ir (4 * k + 1), fun k => m.ir (4 * k + 2),
    fun k => m.ir (4 * k + 3), fun k => m.fr (4 * k), fun k => m.fr (4 * k + 1),
    fun k => m.fr (4 * k + 2), fun k => m.fr (4 * k + 3)⟩

theorem dec_enc (m : Mem 𝔼) : (dec m).enc = m := by
  have e1 : weave (dec m).fv (dec m).fs (dec m).fh (dec m).fx = m.fr := by
    refine weave_ext (fun k => ?_) (fun k => ?_) (fun k => ?_) (fun k => ?_) <;>
      simp only [weave0, weave1, weave2, weave3] <;> rfl
  have e2 : weave (dec m).v (dec m).s (dec m).h (dec m).j = m.ir := by
    refine weave_ext (fun k => ?_) (fun k => ?_) (fun k => ?_) (fun k => ?_) <;>
      simp only [weave0, weave1, weave2, weave3] <;> rfl
  unfold A.enc
  rw [e1, e2]

/-! ## The whole setup -/

def setupBlk : Blk := phase0

theorem setup_run (D : Data 𝔼) (m : Mem 𝔼) (hir : ∀ r, m.ir r = D.inpV.ints.getD r 0)
    (hfr : ∀ r, m.fr r = D.inpV.flds.getD r 0) :
    Run 𝔽 setupBlk m (60 * lz D.inpV + 120)
      (fun m' => ∃ a : A 𝔼, m' = a.enc ∧ Init D a) := by
  have shape : D.inpV = .cons (.cons D.parP (.cons (.ofList D.mpar)
      (MVal.ofList [.fld D.lam, .int D.ℓ]))) (MVal.ofList [.int D.i, D.stV]) := rfl
  have hFl : D.inpV.flds.length ≤ lz D.inpV := flds_le_ints _
  have p0 := phase0_run (𝔽 := 𝔽) D.parP (.ofList D.mpar) (MVal.ofList [.fld D.lam, .int D.ℓ])
    (MVal.ofList [.int D.i, D.stV]) m (by rw [← shape]; exact hir)
    (by
      rw [← shape]
      intro r hr
      unfold lz at hFl
      rw [hfr, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      rfl)
  rw [← shape] at p0
  unfold setupBlk
  refine p0.mono le_rfl fun m3 M => ?_
  refine ⟨dec m3, (dec_enc m3).symm, ?_⟩
  refine ⟨⟨M.r0, M.r4, M.r8⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro k hk
    show m3.ir (4 * (8 + k) + 2) = D.inpV.ints[k]
    rw [show 4 * (8 + k) + 2 = 4 * k + 34 by omega, M.val k, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hk]
    rfl
  · intro k hk
    show m3.fr (4 * (8 + k) + 2) = D.inpV.flds[k]
    have hkl : k < D.inpV.ints.length := by unfold lz at hFl; omega
    rw [show 4 * (8 + k) + 2 = 4 * k + 34 by omega, M.fv k hkl, hfr,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    rfl
  · intro x hx
    unfold setupHI at hx
    show m3.ir (4 * x + 2) = 0
    rw [show 4 * x + 2 = 4 * (x - 8) + 34 by omega, M.val,
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl
  · constructor
    · funext k
      show m3.ir (4 * k + 1) = 0
      exact M.s _ (by omega)
    · funext k
      show m3.fr (4 * k + 1) = 0
      exact M.fs _ (by omega)

end RoundOptVSS.Supplement.DevLC
end

section
/-! Writing the output, and the theorem. -/

namespace RoundOptVSS.Supplement.DevLC

open RoundOptVSS RoundOptVSS.Supplement

variable {𝔽 𝔼 : Type} [Field 𝔽] [Field 𝔼] [Algebra 𝔽 𝔼]

theorem run_list (cd : List Instr) (hs : cd.all straight = true) (m : Mem 𝔼) :
    Run 𝔽 ⟨cd.length, fun _ => cd, fun _ => rfl⟩ m cd.length (fun m' => m' = effs cd m) :=
  fun _ base hh => ⟨effs cd m, reach_list cd base hh hs m, rfl⟩

def lst (cd : List Instr) : Blk := ⟨cd.length, fun _ => cd, fun _ => rfl⟩

theorem run_lst {cd : List Instr} {m : Mem 𝔼} {k : ℕ} {Q : Mem 𝔼 → Prop}
    (hs : cd.all straight = true) (hq : Q (effs cd m)) (hk : cd.length ≤ k) :
    Run 𝔽 (lst cd) m k Q :=
  (run_list cd hs m).mono hk fun _ e => e ▸ hq

/-! ## The `⊥` case -/

def noneOut : Blk := lst [.iconst 0 2, .iconst 1 0, .iconst 2 0, .iconst 3 0, .iconst 4 3]

/-! ## Copying the field elements -/

def copyPre : Blk :=
  lst [.iadd 20 540 0, .iadd 28 324 324, .iadd 28 28 28, .iadd 28 28 540, .fload 0 20,
    .fstore 28 0, .iconst 24 1]

def copyBody : Blk := lst [.iadd 20 20 8, .fload 0 20, .fstore 24 0, .iadd 24 24 4]

def copyOut : Blk := copyPre ;; Blk.loop 24 324 copyBody ;; lst [.fload 0 28]

structure CInv (hh HF : ℕ) (r : ℕ → 𝔼) (m0 : Mem 𝔼) (t : ℕ) (m : Mem 𝔼) : Prop where
  ir : ∀ q, q ≠ 20 → q ≠ 24 → q ≠ 28 → m.ir q = m0.ir q
  src : m.ir 20 = ((4 * (HF + t) + 2 : ℕ) : ℤ)
  k : m.ir 24 = ((1 + t : ℕ) : ℤ)
  save : m.ir 28 = ((4 * (HF + hh) + 2 : ℕ) : ℤ)
  saved : 0 < hh → m.fr (4 * (HF + hh) + 2) = r 0
  done : ∀ i, 1 ≤ i → i < 1 + t → i < hh → m.fr i = r i
  todo : ∀ i, 1 + t ≤ i → i < hh → m.fr (4 * (HF + i) + 2) = r i

theorem copyOut_run (hh HF : ℕ) (r : ℕ → 𝔼) (m : Mem 𝔼) (h0 : m.ir 0 = 0) (h4 : m.ir 4 = 1)
    (h8 : m.ir 8 = 4) (hn : m.ir 324 = hh) (hp : m.ir 540 = ((4 * HF + 2 : ℕ) : ℤ))
    (hsrc : ∀ i < hh, m.fr (4 * (HF + i) + 2) = r i) :
    Run 𝔽 copyOut m (7 * hh + 20) (fun m' =>
      (∀ q, q ≠ 20 → q ≠ 24 → q ≠ 28 → m'.ir q = m.ir q) ∧ ∀ i < hh, m'.fr i = r i) := by
  unfold copyOut
  set m1 := effs [.iadd 20 540 0, .iadd 28 324 324, .iadd 28 28 28, .iadd 28 28 540, .fload 0 20,
    .fstore 28 0, .iconst 24 1] m with hm1
  have I0 : CInv hh HF r m 0 m1 := by
    have s20 : m1.ir 20 = ((4 * HF + 2 : ℕ) : ℤ) := by
      simp [hm1, effs, eff, Function.update_apply, h0, hp]
    have s28 : m1.ir 28 = ((4 * (HF + hh) + 2 : ℕ) : ℤ) := by
      simp [hm1, effs, eff, Function.update_apply, hn, hp]
      omega
    have fr1 : m1.fr = Function.update (Function.update m.fr 0 (m.fr (4 * HF + 2)))
        (4 * (HF + hh) + 2) (m.fr (4 * HF + 2)) := by
      have a : (((4 * HF + 2 : ℕ) : ℤ) + 0).toNat = 4 * HF + 2 := by omega
      have b : ((hh : ℤ) + hh + ((hh : ℤ) + hh) + ((4 * HF + 2 : ℕ) : ℤ)).toNat
          = 4 * (HF + hh) + 2 := by omega
      simp only [hm1, effs, List.foldl_cons, List.foldl_nil, eff, Function.update_apply,
        h0, hn, hp]
      norm_num only [if_true, if_false, reduceCtorEq, a, b, hp, h0, hn]
    refine ⟨fun q a b c => ?_, by simpa using s20, ?_, s28, fun hpos => ?_, fun i a b _ => by omega,
      fun i a hi => ?_⟩
    · simp only [hm1, effs, List.foldl_cons, List.foldl_nil, eff, Function.update_apply,
        if_neg a, if_neg b, if_neg c]
    · simp [hm1, effs, eff]
    · rw [fr1, Function.update_self]
      simpa using hsrc 0 hpos
    · rw [fr1, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hsrc i hi
  refine (run_seq (k1 := 7) (k2 := 7 * hh + 3) (Q1 := fun x => x = m1)
    (run_lst rfl rfl (le_refl _)) (fun x ex => ?_)).mono (by omega) (fun _ h => h)
  subst x
  have loop := run_loop_count (𝔽 := 𝔽) (b := copyBody) (i := 24) (j := 324) (m := m1) (c := 4)
    (hh - 1) (CInv hh HF r m) I0
    (fun t ht x hx => by
      have xn : x.ir 324 = hh := (hx.ir 324 (by omega) (by omega) (by omega)).trans hn
      have x8 : x.ir 8 = 4 := (hx.ir 8 (by omega) (by omega) (by omega)).trans h8
      refine ⟨by rw [hx.k, xn]; omega, ?_⟩
      refine run_lst rfl ?_ (le_refl _)
      set y := effs [.iadd 20 20 8, .fload 0 20, .fstore 24 0, .iadd 24 24 4] x with hy
      have x4 : x.ir 4 = 1 := (hx.ir 4 (by omega) (by omega) (by omega)).trans h4
      have y20 : y.ir 20 = ((4 * (HF + (t + 1)) + 2 : ℕ) : ℤ) := by
        simp [hy, effs, eff, Function.update_apply, hx.src, x8]
        omega
      have y24 : y.ir 24 = ((1 + (t + 1) : ℕ) : ℤ) := by
        simp [hy, effs, eff, Function.update_apply, hx.k, x4]
        omega
      have oth : ∀ q, q ≠ 20 → q ≠ 24 → y.ir q = x.ir q := by
        intro q a b
        simp only [hy, effs, List.foldl_cons, List.foldl_nil, eff, Function.update_apply,
          if_neg a, if_neg b]
      have yfr : y.fr = Function.update (Function.update x.fr 0 (r (t + 1))) (1 + t)
          (r (t + 1)) := by
        have v : x.fr (4 * (HF + (t + 1)) + 2) = r (t + 1) := by
          have := hx.todo (1 + t) le_rfl (by omega)
          rwa [Nat.add_comm 1 t] at this
        have a : (((4 * (HF + t) + 2 : ℕ) : ℤ) + 4).toNat = 4 * (HF + (t + 1)) + 2 := by omega
        have s : (eff (.iadd 20 20 8) x).ir 20 = ((4 * (HF + t) + 2 : ℕ) : ℤ) + 4 := by
          simp only [eff, Function.update_self, hx.src, x8]
        set z1 := eff (.iadd 20 20 8) x with hz1
        have z2 : (eff (.fload 0 20) z1).fr = Function.update x.fr 0 (r (t + 1)) := by
          have : z1.fr = x.fr := rfl
          simp only [eff, s, a, this, v]
        set w := eff (.fload 0 20) z1 with hw
        have w24 : w.ir 24 = ((1 + t : ℕ) : ℤ) := by
          have : w.ir = z1.ir := rfl
          rw [this, hz1]
          simp only [eff]
          rw [Function.update_of_ne (by omega), hx.k]
        have : y.fr = (eff (.fstore 24 0) w).fr := rfl
        rw [this]
        have b : w.fr 0 = r (t + 1) := by rw [z2, Function.update_self]
        simp only [eff, w24, Int.toNat_natCast, b, z2]
      refine ⟨fun q a b c => (oth q a b).trans (hx.ir q a b c), y20, y24,
        (oth 28 (by omega) (by omega)).trans hx.save, fun hpos => ?_, fun i a b c => ?_,
        fun i a b => ?_⟩
      · rw [yfr, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hx.saved hpos
      · rw [yfr]
        by_cases h : i = 1 + t
        · rw [h, Function.update_self, Nat.add_comm]
        · rw [Function.update_of_ne h, Function.update_of_ne (by omega)]
          exact hx.done i a (by omega) c
      · rw [yfr, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hx.todo i (by omega) b)
    (fun t _ x hx => by
      show x.ir 0 < x.ir 4
      rw [(hx.ir 0 (by omega) (by omega) (by omega)).trans h0,
        (hx.ir 4 (by omega) (by omega) (by omega)).trans h4]
      omega)
    (fun x hx => by
      rw [hx.k, (hx.ir 324 (by omega) (by omega) (by omega)).trans hn]
      omega)
  refine (run_seq (k1 := (hh - 1) * (4 + 2) + 2) (k2 := 1) loop (fun x hx => ?_)).mono
    (by omega) (fun _ h => h)
  refine run_lst rfl ?_ (le_refl _)
  have a : x.ir 28 = ((4 * (HF + hh) + 2 : ℕ) : ℤ) := hx.save
  have e : (effs [.fload 0 28] x).fr = Function.update x.fr 0 (x.fr (4 * (HF + hh) + 2)) := by
    simp only [effs, List.foldl_cons, List.foldl_nil, eff, a, Int.toNat_natCast]
  refine ⟨fun q a b c => hx.ir q a b c, fun i hi => ?_⟩
  rw [e]
  by_cases h : i = 0
  · rw [h, Function.update_self]
    exact hx.saved (by omega)
  · rw [Function.update_of_ne h]
    exact hx.done i (by omega) (by omega) hi

/-! ## Writing the integers -/

def intPre : Blk :=
  lst [.iconst 0 0, .iadd 0 0 324, .iconst 1 5, .iadd 1 1 0, .iadd 1 1 0, .iconst 2 2,
    .istore 1 2, .iconst 2 3, .iconst 4 1, .isub 1 1 4]

def intBody : Blk :=
  ⟨5, fun b => [.istore 1 4, .isub 1 1 4, .istore 1 2, .isub 1 1 4, .iblt 2 1 b], fun _ => rfl⟩

def intPost : Blk :=
  lst [.iconst 3 0, .iconst 1 0, .iadd 1 1 0, .iadd 0 0 0, .iadd 0 0 4, .iadd 0 0 4,
    .iadd 0 0 4, .iadd 0 0 4]

def someOut : Blk := copyOut ;; intPre ;; intBody ;; intPost

/-- The integer registers while writing: positions above `p` are written. -/
structure WInv (hh p : ℕ) (m : Mem 𝔼) : Prop where
  n : m.ir 0 = hh
  ptr : m.ir 1 = p
  three : m.ir 2 = 3
  one : m.ir 4 = 1
  last : m.ir (5 + 2 * hh) = 2
  written : ∀ q, p < q → q ≤ 4 + 2 * hh → m.ir q = if q % 2 = 0 then 1 else 3

theorem int_loop (hh : ℕ) : ∀ (k : ℕ) (m : Mem 𝔼), k ≤ hh → WInv hh (4 + 2 * k) m →
    Run 𝔽 intBody m (5 * (k + 1)) (fun m' => m'.fr = m.fr ∧ WInv hh 2 m') := by
  intro k
  induction k with
  | zero =>
    intro m hk I prog base hh'
    change Has prog base [.istore 1 4, .isub 1 1 4, .istore 1 2, .isub 1 1 4, .iblt 2 1 base]
      at hh'
    set y := effs [.istore 1 4, .isub 1 1 4, .istore 1 2, .isub 1 1 4] m with hy
    have r : Reach 𝔽 prog (m.st base) (y.st (base + 4)) 4 :=
      reach_list _ _ (has_take (d := [.iblt 2 1 base]) hh') rfl m
    have I1 : m.ir 1 = 4 := by rw [I.ptr]; rfl
    have e : y.ir = Function.update (Function.update (Function.update (Function.update m.ir 4 1)
        1 3) 3 3) 1 2 := by
      simp [hy, effs, eff, Function.update_apply, I1, I.one, I.three]
    have J : WInv hh 2 y := by
      refine ⟨?_, ?_, ?_, ?_, ?_, fun q a b => ?_⟩
      · rw [e]; simp [Function.update_apply, I.n]
      · rw [e]; simp
      · rw [e]; simp [Function.update_apply, I.three]
      · rw [e]; simp [Function.update_apply]
      · rw [e]
        simp only [Function.update_apply]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), I.last]
      · rw [e]
        simp only [Function.update_apply]
        rw [if_neg (by omega : q ≠ 1)]
        by_cases h3 : q = 3
        · rw [if_pos h3, h3]; rfl
        rw [if_neg h3, if_neg (by omega : q ≠ 1)]
        by_cases h4 : q = 4
        · rw [if_pos h4, h4]; rfl
        rw [if_neg h4]
        exact I.written q (by omega) b
    have br : prog[base + 4]? = some (.iblt 2 1 base) := by rw [hh' 4 (by simp)]; rfl
    have c : ¬ y.ir 2 < y.ir 1 := by rw [J.three, J.ptr]; omega
    exact ⟨y, (r.trans (reach_jge br c)).mono (by omega), rfl, J⟩
  | succ k ih =>
    intro m hk I prog base hh'
    have hh0 := hh'
    change Has prog base [.istore 1 4, .isub 1 1 4, .istore 1 2, .isub 1 1 4, .iblt 2 1 base]
      at hh'
    set p := 4 + 2 * (k + 1) with hp
    set y := effs [.istore 1 4, .isub 1 1 4, .istore 1 2, .isub 1 1 4] m with hy
    have r : Reach 𝔽 prog (m.st base) (y.st (base + 4)) 4 :=
      reach_list _ _ (has_take (d := [.iblt 2 1 base]) hh') rfl m
    set z1 := eff (.istore 1 4) m with hz1
    have e1 : z1.ir = Function.update m.ir p 1 := by
      simp only [hz1, eff, I.ptr, I.one, Int.toNat_natCast]
    set z2 := eff (.isub 1 1 4) z1 with hz2
    have e2 : z2.ir = Function.update z1.ir 1 ((p - 1 : ℕ) : ℤ) := by
      have a : z1.ir 1 = (p : ℤ) := by rw [e1, Function.update_of_ne (by omega), I.ptr]
      have b : z1.ir 4 = 1 := by rw [e1, Function.update_of_ne (by omega), I.one]
      simp only [hz2, eff, a, b]
      congr 1
      omega
    set z3 := eff (.istore 1 2) z2 with hz3
    have e3 : z3.ir = Function.update z2.ir (p - 1) 3 := by
      have a : z2.ir 1 = ((p - 1 : ℕ) : ℤ) := by rw [e2, Function.update_self]
      have b : z2.ir 2 = 3 := by
        rw [e2, Function.update_of_ne (by omega), e1, Function.update_of_ne (by omega), I.three]
      simp only [hz3, eff, a, b, Int.toNat_natCast]
    have e4 : y.ir = Function.update z3.ir 1 ((p - 2 : ℕ) : ℤ) := by
      have a : z3.ir 1 = ((p - 1 : ℕ) : ℤ) := by
        rw [e3, Function.update_of_ne (by omega), e2, Function.update_self]
      have b : z3.ir 4 = 1 := by
        rw [e3, Function.update_of_ne (by omega), e2, Function.update_of_ne (by omega), e1,
          Function.update_of_ne (by omega), I.one]
      have : y.ir = (eff (.isub 1 1 4) z3).ir := rfl
      rw [this]
      simp only [eff, a, b]
      congr 1
      omega
    have other : ∀ q, q ≠ 1 → y.ir q = if q = p - 1 then 3 else if q = p then 1 else m.ir q := by
      intro q hq
      rw [e4, Function.update_of_ne hq, e3, e2, e1]
      simp only [Function.update_apply, if_neg hq]
    have J : WInv hh (4 + 2 * k) y := by
      refine ⟨?_, ?_, ?_, ?_, ?_, fun q a b => ?_⟩
      · rw [e4, Function.update_of_ne (by omega), e3, Function.update_of_ne (by omega), e2,
          Function.update_of_ne (by omega), e1, Function.update_of_ne (by omega)]
        exact I.n
      · rw [e4, Function.update_self]
        congr 1
      · rw [other 2 (by omega), if_neg (by omega), if_neg (by omega), I.three]
      · rw [other 4 (by omega), if_neg (by omega), if_neg (by omega), I.one]
      · rw [other _ (by omega), if_neg (by omega), if_neg (by omega), I.last]
      · rw [other q (by omega)]
        by_cases h1 : q = p - 1
        · rw [if_pos h1, if_neg (by omega)]
        rw [if_neg h1]
        by_cases h2 : q = p
        · rw [if_pos h2, if_pos (by omega)]
        rw [if_neg h2]
        exact I.written q (by omega) b
    have br : prog[base + 4]? = some (.iblt 2 1 base) := by rw [hh' 4 (by simp)]; rfl
    have c : y.ir 2 < y.ir 1 := by rw [J.three, J.ptr]; omega
    obtain ⟨m', r', f, K⟩ := ih y (by omega) J prog base hh0
    exact ⟨m', ((r.trans (reach_jlt br c)).trans r').mono (by omega), f.trans rfl, K⟩

/-- The output memory. -/
structure Out (hh : ℕ) (r : ℕ → 𝔼) (m : Mem 𝔼) : Prop where
  a : m.ir 0 = ((2 * hh + 4 : ℕ) : ℤ)
  b : m.ir 1 = hh
  h2 : m.ir 2 = 3
  h3 : m.ir 3 = 0
  h4 : m.ir 4 = 1
  body : ∀ i < hh, m.ir (5 + 2 * i) = 3 ∧ m.ir (6 + 2 * i) = 1
  last : m.ir (5 + 2 * hh) = 2
  f : ∀ i < hh, m.fr i = r i

theorem someOut_run (hh HF : ℕ) (r : ℕ → 𝔼) (m : Mem 𝔼) (h0 : m.ir 0 = 0) (h4 : m.ir 4 = 1)
    (h8 : m.ir 8 = 4) (hn : m.ir 324 = hh) (hp : m.ir 540 = ((4 * HF + 2 : ℕ) : ℤ))
    (hsrc : ∀ i < hh, m.fr (4 * (HF + i) + 2) = r i) :
    Run 𝔽 someOut m (12 * hh + 50) (Out hh r) := by
  unfold someOut
  refine (run_seq (k2 := 5 * hh + 30) (copyOut_run hh HF r m h0 h4 h8 hn hp hsrc)
    (fun m1 h1 => ?_)).mono (by omega) (fun _ h => h)
  obtain ⟨hi, hf⟩ := h1
  have n1 : m1.ir 324 = hh := (hi _ (by omega) (by omega) (by omega)).trans hn
  set m2 := effs [.iconst 0 0, .iadd 0 0 324, .iconst 1 5, .iadd 1 1 0, .iadd 1 1 0, .iconst 2 2,
    .istore 1 2, .iconst 2 3, .iconst 4 1, .isub 1 1 4] m1 with hm2
  refine (run_seq (k1 := 10) (k2 := 5 * hh + 13) (Q1 := fun x => x = m2)
    (run_lst rfl rfl (le_refl _)) (fun x ex => ?_)).mono (by omega) (fun _ h => h)
  subst x
  have J : WInv hh (4 + 2 * hh) m2 ∧ m2.fr = m1.fr := by
    refine ⟨?_, rfl⟩
    set z := effs [.iconst 0 0, .iadd 0 0 324, .iconst 1 5, .iadd 1 1 0, .iadd 1 1 0,
      .iconst 2 2] m1 with hz
    have z0 : z.ir 0 = (hh : ℤ) := by simp [hz, effs, eff, Function.update_apply, n1]
    have z1 : z.ir 1 = ((5 + 2 * hh : ℕ) : ℤ) := by
      simp [hz, effs, eff, Function.update_apply, n1]
      ring
    have z2 : z.ir 2 = 2 := by simp [hz, effs, eff]
    set w := eff (.istore 1 2) z with hw
    have ew : w.ir = Function.update z.ir (5 + 2 * hh) 2 := by
      simp only [hw, eff, z1, z2, Int.toNat_natCast]
    have e2 : m2 = effs [.iconst 2 3, .iconst 4 1, .isub 1 1 4] w := rfl
    have w1 : w.ir 1 = ((5 + 2 * hh : ℕ) : ℤ) := by
      rw [ew, Function.update_of_ne (by omega), z1]
    have oth : ∀ q, q ≠ 1 → q ≠ 2 → q ≠ 4 → m2.ir q = w.ir q := by
      intro q a b c
      simp only [e2, effs, List.foldl_cons, List.foldl_nil, eff, Function.update_apply,
        if_neg a, if_neg b, if_neg c]
    refine ⟨?_, ?_, ?_, ?_, ?_, fun q a b => by omega⟩
    · rw [oth 0 (by omega) (by omega) (by omega), ew, Function.update_of_ne (by omega), z0]
    · simp [e2, effs, eff, Function.update_apply, w1]
      omega
    · simp [e2, effs, eff, Function.update_apply]
    · simp [e2, effs, eff, Function.update_apply]
    · rw [oth _ (by omega) (by omega) (by omega), ew, Function.update_self]
  refine (run_seq (k1 := 5 * (hh + 1)) (k2 := 8) (int_loop (𝔽 := 𝔽) hh hh m2 le_rfl J.1)
    (fun m3 h3 => ?_)).mono (by omega) (fun _ h => h)
  obtain ⟨f3, W⟩ := h3
  refine run_lst rfl ?_ (le_refl _)
  set y := effs [.iconst 3 0, .iconst 1 0, .iadd 1 1 0, .iadd 0 0 0, .iadd 0 0 4, .iadd 0 0 4,
    .iadd 0 0 4, .iadd 0 0 4] m3 with hy
  have oth : ∀ q, q ≠ 0 → q ≠ 1 → q ≠ 3 → y.ir q = m3.ir q := by
    intro q a b c
    simp only [hy, effs, List.foldl_cons, List.foldl_nil, eff, Function.update_apply,
      if_neg a, if_neg b, if_neg c]
  refine ⟨?_, ?_, ?_, ?_, ?_, fun i hi' => ⟨?_, ?_⟩, ?_, fun i hi' => ?_⟩
  · simp [hy, effs, eff, Function.update_apply]
    rw [W.n, W.one]
    push_cast
    ring
  · simp [hy, effs, eff, Function.update_apply]
    rw [W.n]
  · rw [oth 2 (by omega) (by omega) (by omega), W.three]
  · simp [hy, effs, eff, Function.update_apply]
  · rw [oth 4 (by omega) (by omega) (by omega), W.one]
  · rw [oth _ (by omega) (by omega) (by omega), W.written _ (by omega) (by omega),
      if_neg (by omega)]
  · rw [oth _ (by omega) (by omega) (by omega), W.written _ (by omega) (by omega),
      if_pos (by omega)]
  · rw [oth _ (by omega) (by omega) (by omega), W.last]
  · have : y.fr = m1.fr := (show y.fr = m3.fr from rfl).trans (f3.trans J.2)
    rw [this]
    exact hf i hi'

/-! ## Reading off the output -/

def outBlk : Blk := Blk.ite 0 164 someOut noneOut

theorem flds_ofList_fld (l : List 𝔼) :
    (MVal.ofList (l.map MVal.fld)).flds = l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [MVal.ofList, MVal.flds, ih]

theorem ints_range (l : List 𝔼) : ∀ (g : ℕ → ℤ),
    (∀ i < l.length, g (2 * i) = 3 ∧ g (2 * i + 1) = 1) → g (2 * l.length) = 2 →
    (MVal.ofList (l.map MVal.fld)).ints = (List.range (2 * l.length + 1)).map g := by
  induction l with
  | nil =>
    intro g _ h
    simp only [List.length_nil, Nat.mul_zero] at h
    simp [MVal.ofList, MVal.ints, List.range_succ, h]
  | cons x l ih =>
    intro g hb hl
    have e : 2 * (x :: l).length + 1 = 2 * l.length + 1 + 1 + 1 := by simp; ring
    have h0 := hb 0 (by simp)
    have := ih (fun k => g (k + 2)) (fun i hi => by
      have := hb (i + 1) (by simpa using hi)
      exact ⟨by rw [show 2 * i + 2 = 2 * (i + 1) by ring]; exact this.1,
        by rw [show 2 * i + 1 + 2 = 2 * (i + 1) + 1 by ring]; exact this.2⟩)
      (by
        show g (2 * l.length + 2) = 2
        rw [show 2 * l.length + 2 = 2 * (x :: l).length by simp; ring]
        exact hl)
    rw [e, List.range_succ_eq_map, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, MVal.ofList, MVal.ints, List.cons_append,
      List.nil_append]
    rw [this]
    have g0 : g 0 = 3 := h0.1
    have g1 : g (Nat.succ 0) = 1 := h0.2
    rw [g0, g1]
    rfl

/-- The final state, as the output of `layOpt layVec res`. -/
structure Final (w : MVal 𝔼) (m : Mem 𝔼) : Prop where
  ints : w.ints = (List.range (m.ir 0).toNat).map fun k => m.ir (k + 2)
  flds : w.flds = (List.range (m.ir 1).toNat).map fun k => m.fr k

theorem final_of_out (hh : ℕ) (r : Fin hh → 𝔼) (g : ℕ → 𝔼) (hg : ∀ i : Fin hh, g i = r i)
    (m : Mem 𝔼) (O : Out hh g m) : Final (layOpt layVec (some r)) m := by
  have ev : layVec r = MVal.ofList ((List.ofFn r).map MVal.fld) := by
    unfold layVec layFin
    rw [List.map_ofFn]
    rfl
  constructor
  · have : (m.ir 0).toNat = 2 * hh + 1 + 1 + 1 + 1 := by rw [O.a]; omega
    rw [this]
    have E := ints_range (List.ofFn r) (fun k => m.ir (k + 5))
      (fun i hi => by
        rw [List.length_ofFn] at hi
        have := O.body i hi
        exact ⟨by rw [Nat.add_comm]; exact this.1,
          by rw [show 2 * i + 1 + 5 = 6 + 2 * i by ring]; exact this.2⟩)
      (by
        show m.ir (2 * (List.ofFn r).length + 5) = 2
        rw [List.length_ofFn, Nat.add_comm]
        exact O.last)
    rw [List.length_ofFn] at E
    rw [List.range_succ_eq_map, List.range_succ_eq_map, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map]
    show 3 :: (0 :: 1 :: (layVec r).ints) = _
    rw [ev, E]
    have h2 : m.ir (0 + 2) = 3 := O.h2
    have h3 : m.ir (Nat.succ 0 + 2) = 0 := O.h3
    have h4 : m.ir (Nat.succ (Nat.succ 0) + 2) = 1 := O.h4
    rw [h2, h3, h4]
    rfl
  · have : (m.ir 1).toNat = hh := by rw [O.b]; omega
    rw [this]
    show (layVec r).flds = _
    rw [ev, flds_ofList_fld]
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
      rw [List.length_ofFn] at h1
      rw [O.f i h1]
      exact (hg ⟨i, h1⟩).symm

theorem outBlk_run (D : Data 𝔼) (hh : ℕ) (res : Option (Fin hh → 𝔼)) (a : A 𝔼)
    (Dn : Done D hh res a) :
    Run 𝔽 outBlk a.enc (12 * hh + 60) (Final (layOpt layVec res)) := by
  have h0 : a.enc.ir 0 = 0 := (enc_ir0 a 0).trans Dn.c.z
  have h4 : a.enc.ir 4 = 1 := (enc_ir0 a 1).trans Dn.c.o
  have h8 : a.enc.ir 8 = 4 := (enc_ir0 a 2).trans Dn.c.f
  have hf : a.enc.ir 164 = otag res := (enc_ir0 a 41).trans Dn.flag
  unfold outBlk
  refine (run_ite (k := 12 * hh + 50) (fun h => ?_) (fun h => ?_)).mono (by omega) (fun _ h => h)
  · rw [h0, hf] at h
    cases res with
    | none => simp [otag] at h
    | some r =>
      obtain ⟨e1, e2, e3⟩ := Dn.some r rfl
      set HF := setupFHI D + 3 * (D.n * D.m) with hHF
      let g : ℕ → 𝔼 := fun i => if hi : i < hh then r ⟨i, hi⟩ else 0
      have n1 : a.enc.ir 324 = hh := (enc_ir0 a 81).trans e1
      have p1 : a.enc.ir 540 = ((4 * HF + 2 : ℕ) : ℤ) := (enc_ir0 a 135).trans e2
      have src : ∀ i < hh, a.enc.fr (4 * (HF + i) + 2) = g i := by
        intro i hi
        have : a.enc.fr (4 * (HF + i) + 2) = a.fh (HF + i) := weave2 _ _ _ _ _
        rw [this, e3 ⟨i, hi⟩]
        show r ⟨i, hi⟩ = if h : i < hh then r ⟨i, h⟩ else 0
        rw [dif_pos hi]
      refine (someOut_run (𝔽 := 𝔽) hh HF g a.enc h0 h4 h8 n1 p1 src).mono le_rfl fun m O => ?_
      exact final_of_out hh r g (fun i => dif_pos i.isLt) m O
  · rw [h0, hf] at h
    cases res with
    | some r => simp [otag] at h
    | none =>
      refine run_lst rfl ?_ (by simp)
      set y := effs [.iconst 0 2, .iconst 1 0, .iconst 2 0, .iconst 3 0, .iconst 4 3] a.enc
        with hy
      have y0 : y.ir 0 = 2 := by simp [hy, effs, eff, Function.update_apply]
      have y1 : y.ir 1 = 0 := by simp [hy, effs, eff, Function.update_apply]
      have y2 : y.ir 2 = 0 := by simp [hy, effs, eff, Function.update_apply]
      have y3 : y.ir 3 = 0 := by simp [hy, effs, eff, Function.update_apply]
      have y4 : y.ir 4 = 3 := by simp [hy, effs, eff]
      refine ⟨?_, ?_, ?_⟩
      · show y.ir 0 < y.ir 4
        rw [y0, y4]; omega
      · rw [y0]
        show [0, 0] = [y.ir (0 + 2), y.ir (1 + 2)]
        rw [show y.ir (0 + 2) = 0 from y2, show y.ir (1 + 2) = 0 from y3]
      · rw [y1]
        rfl

/-! ## The theorem -/

def progBlk (cOut cS : Program) : Blk := setupBlk ;; mainBlk cOut cS ;; outBlk

theorem eval_mono_nat (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]
  exact Finset.sum_le_sum fun n _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h n)

theorem runsWithin_mono {prog : Program} {v w : MVal 𝔼} {B B' : ℕ} (h : RunsWithin 𝔽 prog v w B)
    (hB : B ≤ B') : RunsWithin 𝔽 prog v w B' := by
  obtain ⟨s, hs, h1⟩ := h
  exact ⟨s, hs.trans hB, h1⟩

theorem runsWithin_of_run (b : Blk) (v w : MVal 𝔼) (B : ℕ)
    (h : Run 𝔽 b ⟨(minit v).fr, (minit v).ir⟩ B (Final w)) :
    RunsWithin 𝔽 (b.code 0) v w B := by
  have has : Has (b.code 0) 0 (b.code 0) := fun k _ => by rw [Nat.zero_add]
  obtain ⟨m', ⟨t, ht, e⟩, F⟩ := h (b.code 0) 0 has
  have e0 : (⟨(minit v).fr, (minit v).ir⟩ : Mem 𝔼).st 0 = minit v := rfl
  rw [e0, Nat.zero_add] at e
  refine ⟨t, ht, ?_, ?_, ?_⟩
  · rw [e]
    have : (m'.st b.len).instr (b.code 0) = .halt := by
      unfold MState.instr
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [b.hlen]; exact le_rfl)]
      rfl
    rw [this]
    rfl
  · rw [e]; exact F.ints
  · rw [e]; exact F.flds

theorem cost_bound (W B hh L : ℕ) (hW : 20 ≤ W) (hhW : hh ≤ W) (hL : L ≤ W) :
    60 * L + 120 + (mainK W B + (12 * hh + 60)) ≤ 1000 * W ^ 6 * (1 + B) := by
  unfold mainK protoK callK
  have h1 : W ≤ W ^ 6 := Nat.le_self_pow (by omega) W
  have h3 : W ^ 3 ≤ W ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
  have e : 5 * W ^ 3 * (100 * W ^ 3 + 22 * B) = 500 * W ^ 6 + 110 * (W ^ 3 * B) := by ring
  have h4 : W ^ 3 * B ≤ W ^ 6 * B := Nat.mul_le_mul_right _ h3
  have e2 : 1000 * W ^ 6 * (1 + B) = 1000 * W ^ 6 + 1000 * (W ^ 6 * B) := by ring
  rw [e, e2]
  omega

end RoundOptVSS.Supplement.DevLC

namespace RoundOptVSS.Supplement

open DevLC

theorem chk_theorem_8_7_localComputation (p : Polynomial ℕ) :
    ∃ p' : Polynomial ℕ,
      ∀ (𝔽 𝔼 : Type) [Field 𝔽] [Fintype 𝔽] [Field 𝔼] [Fintype 𝔼] [Algebra 𝔽 𝔼]
        (Msg St Op : Type) (S : BTD 𝔼 Msg St Op) (L : BTDLayout 𝔼 Msg St Op) (Search : SearchFn S)
        (AdmK : Params → Prop) (cOut cSearch : Program),
        OutComputed 𝔽 AdmK S L (fun P => P.n + P.κ + P.h + S.ℓ P) p cOut →
        SearchComputed 𝔽 AdmK S L Search (fun P => P.n + P.κ + P.h + S.ℓ P) p cSearch →
        ∀ (lam : Params → 𝔼),
        ∃ code : Program,
          LocalComputation 𝔽 (compAdm 𝔽 S AdmK lam) (compLayout S L lam) (compiled S Search lam)
            (fun P => P.n + P.κ + P.h + S.ℓ P) p' code := by
  refine ⟨Polynomial.C 1000 * (Polynomial.X + Polynomial.C 20) ^ 6 *
    (1 + p.comp (Polynomial.C 20 * (Polynomial.X + Polynomial.C 20) ^ 2)), ?_⟩
  intro 𝔽 𝔼 _ _ _ _ _ Msg St Op S L Search AdmK cOut cSearch hOut hSearch lam
  refine ⟨(progBlk cOut cSearch).code 0, ?_⟩
  intro P hv hadm i st
  obtain ⟨hAdm, hAdmM, _, _⟩ := hadm
  set D := theData S L lam P i st with hD
  have einp : outputIn (compLayout S L lam) P i st = D.inpV := inp_eq S L lam P i st
  set N := P.n + P.κ + P.h + S.ℓ P with hN
  set X := N + valSize (outputIn (compLayout S L lam) P i st) with hX
  set W := X + 20 with hWd
  set B := p.eval (20 * W ^ 2) with hB
  have ev : (Polynomial.C 1000 * (Polynomial.X + Polynomial.C 20) ^ 6 *
      (1 + p.comp (Polynomial.C 20 * (Polynomial.X + Polynomial.C 20) ^ 2))).eval X
      = 1000 * W ^ 6 * (1 + B) := by
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_comp]
    rfl
  show RunsWithin 𝔽 ((progBlk cOut cSearch).code 0) (outputIn (compLayout S L lam) P i st)
    (layOpt layVec (protocol9Output S Search lam P i st)) (Polynomial.eval X _)
  rw [ev]
  have hW : 20 ≤ W := by omega
  have hinp : lz D.inpV ≤ W := by
    have : lz D.inpV ≤ valSize (outputIn (compLayout S L lam) P i st) := by
      rw [einp]; unfold lz valSize; omega
    omega
  have hn : D.n ≤ W := by
    show P.n ≤ W
    omega
  have hell : D.ℓ ≤ W := by
    show S.ℓ P ≤ W
    omega
  have hhW : P.h ≤ W := by omega
  have hmp : D.mpar.length = D.n := by
    show (List.ofFn _).length = P.n
    rw [List.length_ofFn]
  set O := theOrc S L Search lam P i st with hO
  -- the calls
  have bound : ∀ (P' : Params) (v : MVal 𝔼), P'.n = P.n → P'.κ = P.κ → P'.h ≤ (P.n + 1) * S.ℓ P ∨
      P'.h = P.h → S.ℓ P' = S.ℓ P → valSize v ≤ 14 * W ^ 2 →
      p.eval ((P'.n + P'.κ + P'.h + S.ℓ P') + valSize v) ≤ B := by
    intro P' v e1 e2 e3 e4 hv'
    refine eval_mono_nat p ?_
    rw [e1, e2, e4]
    have a : P.n ≤ W := hn
    have b : S.ℓ P ≤ W := hell
    have c : P.n + P.κ + S.ℓ P ≤ W := by omega
    have d : (P.n + 1) * S.ℓ P ≤ (W + 1) * W := Nat.mul_le_mul (by omega) b
    have e : P'.h ≤ (W + 1) * W := by
      rcases e3 with h | h
      · exact h.trans d
      · rw [h]
        exact hhW.trans (by nlinarith)
    have f : 20 * W ≤ W ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hW
    have g : (W + 1) * W = W ^ 2 + W := by ring
    omega
  have main : Run 𝔽 (progBlk cOut cSearch)
      ⟨(minit (outputIn (compLayout S L lam) P i st)).fr,
        (minit (outputIn (compLayout S L lam) P i st)).ir⟩
      (1000 * W ^ 6 * (1 + B))
      (Final (layOpt layVec (protocol9Output S Search lam P i st))) := by
    unfold progBlk
    have s0 := setup_run (𝔽 := 𝔽) D ⟨(minit (outputIn (compLayout S L lam) P i st)).fr,
      (minit (outputIn (compLayout S L lam) P i st)).ir⟩
      (fun r => by rw [einp]; rfl) (fun r => by rw [einp]; rfl)
    refine (run_seq (k2 := mainK W B + (12 * P.h + 60)) s0 (fun m1 h1 => ?_)).mono
      (cost_bound W B P.h (lz D.inpV) hW hhW hinp) (fun _ h => h)
    obtain ⟨a, e, I⟩ := h1
    subst m1
    have size : ∀ (b : ℕ) (K : KeyT 𝔼 D.n D.ℓ) (S' : Sz D W),
        valSize (D.outInV b K) ≤ 14 * W ^ 2 := by
      intro b K S'
      have h1 := lz_outInV S' b K
      have h2 := valSize_le (D.outInV b K)
      omega
    have sizeS : ∀ (b : ℕ) (Z : Finset (Fin D.n)) (K : KeyT 𝔼 D.n D.ℓ) (md : ℤ)
        (S' : Sz D W), valSize (D.searchInV b Z K md) ≤ 14 * W ^ 2 := by
      intro b Z K md S'
      have h1 := lz_searchInV S' b Z K md
      have h2 := valSize_le (D.searchInV b Z K md)
      omega
    have szOf : D.inst.length = D.n + 1 → Sz D W := fun h => ⟨hinp, hn, hell, hmp, h, hW⟩
    have lenst : D.inst.length = D.n + 1 → st.inst.length = P.n + 1 := by
      intro h
      have : (st.inst.map L.st).length = P.n + 1 := h
      rwa [List.length_map] at this
    have M := mainBlk_run (𝔽 := 𝔽) (cOut := cOut) (cS := cSearch) (B := B) (W := W)
      (hh := P.h) (D := D) (a := a) I hW hinp hn hell hmp hhW O rfl rfl
      (fun hl K => by
        have S' := szOf hl
        have e := out0_in S L lam P i st (lenst hl) K
        have sz := size 0 K S'
        rw [e] at sz ⊢
        refine runsWithin_mono (hOut P hv hAdm i _ K _) ?_
        exact bound P _ rfl rfl (Or.inr rfl) rfl sz)
      (fun hl b K => by
        have S' := szOf hl
        have e := outM_in S L lam P i st (lenst hl) b K
        have sz := size (b + 1) K S'
        rw [e] at sz ⊢
        refine runsWithin_mono (hOut (maskParams P (S.mlen P) b) hv (hAdmM b) i _ K _) ?_
        exact bound (maskParams P (S.mlen P) b) _ rfl rfl (Or.inl le_rfl) rfl sz)
      (fun hl b Z K mode => by
        have S' := szOf hl
        have e := search_in S L lam P i st (lenst hl) b Z K mode
        have sz := sizeS (b + 1) Z K (if mode then 1 else 0) S'
        rw [e] at sz ⊢
        refine runsWithin_mono (hSearch (maskParams P (S.mlen P) b) hv (hAdmM b) i _ _ Z K _) ?_
        exact bound (maskParams P (S.mlen P) b) _ rfl rfl (Or.inl le_rfl) rfl sz)
    have res : (if D.inst.length = D.n + 1 then O.result else none)
        = protocol9Output S Search lam P i st := by
      by_cases hl : D.inst.length = D.n + 1
      · rw [if_pos hl]
        exact result_eq S L Search lam P i st (lenst hl)
      · rw [if_neg hl]
        have : st.inst.length ≠ P.n + 1 := by
          intro h
          apply hl
          show (st.inst.map L.st).length = P.n + 1
          rw [List.length_map, h]
        unfold protocol9Output
        exact (if_neg this).symm
    rw [res] at M
    unfold RunA at M
    refine run_seq M (fun m2 h2 => ?_)
    obtain ⟨a2, e2, Dn⟩ := h2
    subst m2
    exact outBlk_run (𝔽 := 𝔽) D P.h _ a2 Dn
  exact runsWithin_of_run _ _ _ _ main

end RoundOptVSS.Supplement
end

theorem solution : type_of% @RoundOptVSS.Supplement.chk_theorem_8_7_localComputation := @RoundOptVSS.Supplement.chk_theorem_8_7_localComputation

