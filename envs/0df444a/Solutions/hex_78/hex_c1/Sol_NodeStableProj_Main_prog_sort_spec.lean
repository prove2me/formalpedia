-- Prove2me | solution 1 for NodeStableProj.Main.prog_sort_spec
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T19:47:05.725476+00:00
-- url     : https://prove2.me/submissions/2bb27aaf-7f8f-4d16-9438-00b1ba364068

import Mathlib
import Definitions.hex_20.hex_54.Def_NodeStableProj_Main_ReleaseProgCore

section
/-! A Hoare-style kit for the machine: `To P t k s Q` says that from `s` a state satisfying `Q`
is reached within `k` steps. -/

namespace NodeStableProj.ReleaseProg
open NodeStableProj.Main SmaleNinth

variable {P : Program} {t : ℕ → unitInterval} {Q Q' : State → Prop} {k : ℕ} {s : State}
  {pc : ℕ} {R : ℕ → ℝ} {Pt : ℕ → ℤ} {M : ℤ → ℝ} {I : ℤ → ℤ} {cur : ℕ}

lemma To.done (h : Q s) : To P t k s Q := ⟨0, Nat.zero_le _, h⟩

lemma To.trans {k1 k2 : ℕ} (h : To P t k1 s Q) (h' : ∀ s', Q s' → To P t k2 s' Q')
    (hk : k1 + k2 ≤ k) : To P t k s Q' := by
  obtain ⟨n, hn, hq⟩ := h
  obtain ⟨m, hm, hq'⟩ := h' _ hq
  refine ⟨m + n, by omega, ?_⟩
  rw [Function.iterate_add_apply]; exact hq'

lemma To.mono {k' : ℕ} (h : To P t k s Q) (hk : k ≤ k') : To P t k' s Q := by
  obtain ⟨n, hn, hq⟩ := h; exact ⟨n, hn.trans hk, hq⟩

lemma To.step1 {s' : State} (hs : step P t s = s') (h : To P t k s' Q) : To P t (k + 1) s Q := by
  obtain ⟨n, hn, hq⟩ := h
  refine ⟨n + 1, by omega, ?_⟩
  rw [Function.iterate_succ_apply, hs]; exact hq

lemma At.left {a b : List Instr} (h : At P pc (a ++ b)) : At P pc a := by
  intro i hi
  rw [h i (by rw [List.length_append]; omega), List.getElem_append_left hi]

lemma At.right {a b : List Instr} (h : At P pc (a ++ b)) {pc' : ℕ} (e : pc' = pc + a.length) :
    At P pc' b := by
  intro i hi
  have := h (a.length + i) (by rw [List.length_append]; omega)
  rw [e, Nat.add_assoc, this, List.getElem_append_right (Nat.le_add_right _ _)]
  simp

lemma core_at {i : RAMInstr} (h : P[pc]? = some (.core i)) :
    (coreProgram P)[pc]? = some i := by
  simp [coreProgram, h]

section
variable {d a b q i : ℕ} {tg : ℕ}

lemma i_iload (h : P[pc]? = some (.iload d a))
    (H : To P t k (mk (pc + 1) R (Function.update Pt d (I (Pt a))) M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h])

lemma i_istore (h : P[pc]? = some (.istore a b))
    (H : To P t k (mk (pc + 1) R Pt M (Function.update I (Pt a) (Pt b)) cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h])

lemma i_padd (h : P[pc]? = some (.padd d a b))
    (H : To P t k (mk (pc + 1) R (Function.update Pt d (Pt a + Pt b)) M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h])

lemma i_pcopy (h : P[pc]? = some (.core (.pcopy q i)))
    (H : To P t k (mk (pc + 1) R (Function.update Pt q (Pt i)) M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h])

lemma i_pjle_t (h : P[pc]? = some (.core (.pjle q i tg))) (hc : Pt q ≤ Pt i)
    (H : To P t k (mk tg R Pt M I cur) Q) : To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h, hc])

lemma i_pjle_f (h : P[pc]? = some (.core (.pjle q i tg))) (hc : ¬ Pt q ≤ Pt i)
    (H : To P t k (mk (pc + 1) R Pt M I cur) Q) : To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h, hc])

end

end NodeStableProj.ReleaseProg
end

section
/-! The output law: the tape-driven abstract algorithm against Algorithm 5. -/

set_option linter.unusedSimpArgs false

open MeasureTheory Set
open scoped ENNReal

namespace NodeStableProj.ReleaseProg
open NodeStableProj.Main PrivLearn.Generic

/-! ### The probability of a raised flag -/

instance : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; simp⟩

/-! ### Measurability -/

instance : MeasurableSpace (List (ℕ × ℕ)) := ⊤
instance : DiscreteMeasurableSpace (List (ℕ × ℕ)) := ⟨fun _ => trivial⟩

def AS.tup (σ : AS) := (σ.e, σ.c, σ.f, σ.s, σ.H, σ.a, σ.bad)

instance : MeasurableSpace AS := MeasurableSpace.comap AS.tup inferInstance

variable {α : Type*} [MeasurableSpace α]

/-! ### The noise-driven version of the abstract algorithm -/

variable (D Dh : ℕ) (τ ε : ℝ)

/-! ### Lazy sampling on both sides -/


/-! The noise side. -/

section
variable {V : Finset ℕ} {M : ℕ} (u0 : ↥V) (hM : 0 < M)

end

end NodeStableProj.ReleaseProg
end

section
/-! A reusable bottom-up merge sort of integer pairs on the real RAM.

`sortB pc` sorts, lexicographically, the `m` pairs stored (two cells each) from address
`p[33]`, with `p[31] = 1`, `p[32] = 2`, `p[34] = 2 * m`, `p[35] = 2`.  It uses the memory from
`p[33]` upwards (one fresh buffer per pass), leaves every cell below `p[33]` unchanged, ends at
`pc + 52` with the sorted pairs from the (new) address `p[33]`, takes at most
`47 * m * clog 2 m + 1` steps, and writes only the pointer registers in `used`. -/

set_option linter.unusedSimpArgs false

namespace NodeStableProj.ReleaseProgG
open NodeStableProj.Main SmaleNinth
open NodeStableProj.ReleaseProg

/-! ### Arrays of pairs -/

lemma Arr_append (I : ℤ → ℤ) (l1 l2 : List (ℤ × ℤ)) : ∀ a : ℤ,
    Arr I a (l1 ++ l2) ↔ Arr I a l1 ∧ Arr I (a + 2 * l1.length) l2 := by
  induction l1 with
  | nil => intro a; simp [Arr]
  | cons x l1 ih =>
    intro a
    have e : a + 2 + 2 * (l1.length : ℤ) = a + 2 * ((x :: l1).length : ℕ) := by
      rw [List.length_cons]; push_cast; ring
    simp only [List.cons_append, Arr, ih, e, and_assoc]

lemma Arr_congr {I I' : ℤ → ℤ} (l : List (ℤ × ℤ)) : ∀ a : ℤ,
    (∀ z, a ≤ z → z < a + 2 * l.length → I' z = I z) → Arr I a l → Arr I' a l := by
  induction l with
  | nil => intros; trivial
  | cons x l ih =>
    intro a h ⟨h1, h2, h3⟩
    have hl : ((x :: l).length : ℤ) = l.length + 1 := by simp
    refine ⟨?_, ?_, ih _ (fun z hz hz' => h z (by omega) (by omega)) h3⟩
    · rw [h a le_rfl (by omega), h1]
    · rw [h (a + 1) (by omega) (by omega), h2]

/-! ### The registers -/

lemma Fr.refl (a : ℕ → ℤ) : Fr a a := fun _ _ => rfl
lemma Fr.trans {a b c : ℕ → ℤ} (h : Fr a b) (h' : Fr b c) : Fr a c :=
  fun r hr => (h' r hr).trans (h r hr)
lemma Fr.upd {a b : ℕ → ℤ} (h : Fr a b) {q : ℕ} (v : ℤ) (hq : q ∈ used) :
    Fr a (Function.update b q v) := by
  intro r hr
  have e : r ≠ q := by rintro rfl; exact hr hq
  rw [Function.update_of_ne e, h r hr]

/-! ### The order -/

lemma leP_trans (a b c : ℤ × ℤ) : leP a b = true → leP b c = true → leP a c = true := by
  simp only [leP, decide_eq_true_eq]; omega

lemma leP_total (a b : ℤ × ℤ) : (leP a b || leP b a) = true := by
  simp only [leP, Bool.or_eq_true, decide_eq_true_eq]; omega

/-! ### The code -/

variable {P : Program} {t : ℕ → unitInterval} {pc cur : ℕ} {R : ℕ → ℝ} {Pt : ℕ → ℤ}
  {M : ℤ → ℝ} {I : ℤ → ℤ}

/-! ### Merging -/

lemma take_spec (s pc0 : ℕ) (hs : s = 41 ∨ s = 43) (hP : At P pc (takeB s pc0))
    (x : ℤ × ℤ) (a o : ℤ) (h31 : Pt 31 = 1) (h32 : Pt 32 = 2) (hsv : Pt s = a)
    (h45 : Pt 45 = o) (hx1 : I a = x.1) (hx2 : I (a + 1) = x.2) (hao : a + 2 ≤ o) :
    To P t 9 (mk pc R Pt M I cur) (fun st => ∃ Pt' I',
      st = mk pc0 R Pt' M I' cur ∧ Fr Pt Pt' ∧ Pt' s = a + 2 ∧ Pt' 45 = o + 2 ∧
      (∀ r, r ≠ s → r ≠ 45 → r < 60 → Pt' r = Pt r) ∧
      I' o = x.1 ∧ I' (o + 1) = x.2 ∧ (∀ z, z ≠ o → z ≠ o + 1 → I' z = I z)) := by
  have hsu : s ∈ used := by rcases hs with rfl | rfl <;> decide
  have s31 : s ≠ 31 := by omega
  have s32 : s ≠ 32 := by omega
  have s45 : s ≠ 45 := by omega
  have s60 : s ≠ 60 := by omega
  have s62 : s ≠ 62 := by omega
  have s63 : s ≠ 63 := by omega
  refine i_iload (hP 0 (by simp [takeB])) ?_
  refine i_istore (hP 1 (by simp [takeB])) ?_
  refine i_padd (hP 2 (by simp [takeB])) ?_
  refine i_iload (hP 3 (by simp [takeB])) ?_
  refine i_padd (hP 4 (by simp [takeB])) ?_
  refine i_istore (hP 5 (by simp [takeB])) ?_
  refine i_padd (hP 6 (by simp [takeB])) ?_
  refine i_padd (hP 7 (by simp [takeB])) ?_
  refine i_pjle_t (hP 8 (by simp [takeB])) le_rfl (To.done ?_)
  have n1 : a + 1 ≠ o := by omega
  refine ⟨_, _, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (((((((Fr.refl Pt).upd _ (by decide)).upd _ (by decide)).upd _ (by decide)).upd _
      (by decide))).upd _ hsu).upd _ (by decide)
  · simp [Function.update_apply, s31, s32, s45, s60, s62, s63, s31.symm, s32.symm, s45.symm,
      s60.symm, s62.symm, s63.symm, hsv, h32]
  · simp [Function.update_apply, s31, s32, s45, s60, s62, s63, s31.symm, s32.symm, s45.symm,
      s60.symm, s62.symm, s63.symm, h45, h32]
  · intro r h1 h2 h3
    have a1 : r ≠ 60 := by omega
    have a2 : r ≠ 62 := by omega
    have a3 : r ≠ 63 := by omega
    simp [Function.update_apply, h1, h2, a1, a2, a3]
  · simp [Function.update_apply, s31, s32, s45, s60, s62, s63, s31.symm, s32.symm, s45.symm,
      s60.symm, s62.symm, s63.symm, h45, h31, hsv, hx1]
  · simp [Function.update_apply, s31, s32, s45, s60, s62, s63, s31.symm, s32.symm, s45.symm,
      s60.symm, s62.symm, s63.symm, h45, h31, hsv, n1, hx2]
  · intro z h1 h2
    simp [Function.update_apply, s31, s32, s45, s60, s62, s63, s31.symm, s32.symm, s45.symm,
      s60.symm, s62.symm, s63.symm, h45, h31, h1, h2]

/-- Which side the comparison selects. -/
lemma cmp_spec {pc0 : ℕ} (hP : At P pc0 (cmpB pc0)) (x y : ℤ × ℤ) (a b : ℤ)
    (h31 : Pt 31 = 1) (h41 : Pt 41 = a) (h43 : Pt 43 = b) (hp : ¬ Pt 42 ≤ Pt 41)
    (hq : ¬ Pt 44 ≤ Pt 43) (hx1 : I a = x.1) (hx2 : I (a + 1) = x.2) (hy1 : I b = y.1)
    (hy2 : I (b + 1) = y.2) :
    To P t 14 (mk pc0 R Pt M I cur) (fun st => ∃ Pt',
      st = mk (if leP x y then pc0 + 16 else pc0 + 25) R Pt' M I cur ∧ Fr Pt Pt' ∧
      (∀ r, r < 60 → Pt' r = Pt r)) := by
  refine i_pjle_f (hP 0 (by simp [cmpB])) hp ?_
  refine i_pjle_f (hP 1 (by simp [cmpB])) hq ?_
  refine i_iload (hP 2 (by simp [cmpB])) ?_
  refine i_iload (hP 3 (by simp [cmpB])) ?_
  have key : ∀ (Pt' : ℕ → ℤ) (pc' : ℕ), Fr Pt Pt' → (∀ r, r < 60 → Pt' r = Pt r) →
      pc' = (if leP x y then pc0 + 16 else pc0 + 25) →
      ∃ Pt'', mk pc' R Pt' M I cur
        = mk (if leP x y then pc0 + 16 else pc0 + 25) R Pt'' M I cur ∧ Fr Pt Pt'' ∧
        (∀ r, r < 60 → Pt'' r = Pt r) :=
    fun Pt' pc' h1 h2 e => ⟨Pt', by rw [e], h1, h2⟩
  have F2 : Fr Pt (Function.update (Function.update Pt 60 (I (Pt 41))) 61
      (I (Function.update Pt 60 (I (Pt 41)) 43))) :=
    ((Fr.refl Pt).upd _ (by decide)).upd _ (by decide)
  have v60 : (Function.update (Function.update Pt 60 (I (Pt 41))) 61
      (I (Function.update Pt 60 (I (Pt 41)) 43))) 60 = x.1 := by
    simp [Function.update_apply, h41, hx1]
  have v61 : (Function.update (Function.update Pt 60 (I (Pt 41))) 61
      (I (Function.update Pt 60 (I (Pt 41)) 43))) 61 = y.1 := by
    simp [Function.update_apply, h43, hy1]
  have low : ∀ r, r < 60 → (Function.update (Function.update Pt 60 (I (Pt 41))) 61
      (I (Function.update Pt 60 (I (Pt 41)) 43))) r = Pt r := by
    intro r hr
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  generalize Function.update (Function.update Pt 60 (I (Pt 41))) 61
      (I (Function.update Pt 60 (I (Pt 41)) 43)) = Q at F2 v60 v61 low ⊢
  by_cases c1 : x.1 ≤ y.1
  swap
  · refine To.mono (k := 1 + 1 + 0) ?_ (by omega)
    refine i_pjle_f (hP 4 (by simp [cmpB])) (by rw [v60, v61]; exact c1) ?_
    refine i_pjle_t (hP 5 (by simp [cmpB])) le_rfl (To.done ?_)
    refine key _ _ F2 low ?_
    rw [if_neg]; simp only [leP, decide_eq_true_eq]; omega
  by_cases c2 : y.1 ≤ x.1
  swap
  · refine To.mono (k := 1 + 1 + 1 + 0) ?_ (by omega)
    refine i_pjle_t (hP 4 (by simp [cmpB])) (by rw [v60, v61]; exact c1) ?_
    refine i_pjle_f (hP 6 (by simp [cmpB])) (by rw [v60, v61]; exact c2) ?_
    refine i_pjle_t (hP 7 (by simp [cmpB])) le_rfl (To.done ?_)
    refine key _ _ F2 low ?_
    rw [if_pos]; simp only [leP, decide_eq_true_eq]; omega
  refine To.mono (k := 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 0) ?_ (by omega)
  refine i_pjle_t (hP 4 (by simp [cmpB])) (by rw [v60, v61]; exact c1) ?_
  refine i_pjle_t (hP 6 (by simp [cmpB])) (by rw [v60, v61]; exact c2) ?_
  refine i_padd (hP 8 (by simp [cmpB])) ?_
  refine i_iload (hP 9 (by simp [cmpB])) ?_
  refine i_padd (hP 10 (by simp [cmpB])) ?_
  refine i_iload (hP 11 (by simp [cmpB])) ?_
  have e41 : Q 41 = a := (low 41 (by omega)).trans h41
  have e43 : Q 43 = b := (low 43 (by omega)).trans h43
  have e31 : Q 31 = 1 := (low 31 (by omega)).trans h31
  generalize hQ' : Function.update (Function.update (Function.update (Function.update Q 62
    (Q 41 + Q 31)) 60 _) 62 _) 61 _ = Q'
  have w60 : Q' 60 = x.2 := by
    rw [← hQ']; simp [Function.update_apply, e41, e31, hx2]
  have w61 : Q' 61 = y.2 := by
    rw [← hQ']; simp [Function.update_apply, e43, e31, hy2]
  have F' : Fr Pt Q' := by
    rw [← hQ']
    exact (((F2.upd _ (by decide)).upd _ (by decide)).upd _ (by decide)).upd _ (by decide)
  have low' : ∀ r, r < 60 → Q' r = Pt r := by
    intro r hr
    rw [← hQ', Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega), low r hr]
  by_cases c3 : x.2 ≤ y.2
  · refine i_pjle_t (hP 12 (by simp [cmpB])) (by rw [w60, w61]; exact c3) (To.done ?_)
    refine key _ _ F' low' ?_
    rw [if_pos]; simp only [leP, decide_eq_true_eq]; omega
  · refine i_pjle_f (hP 12 (by simp [cmpB])) (by rw [w60, w61]; exact c3) ?_
    refine To.mono (k := 0 + 1) ?_ (by omega)
    refine i_pjle_t (hP 13 (by simp [cmpB])) le_rfl (To.done ?_)
    refine key _ _ F' low' ?_
    rw [if_neg]; simp only [leP, decide_eq_true_eq]; omega

def MPost (pc' cur : ℕ) (R : ℕ → ℝ) (M : ℤ → ℝ) (Pt : ℕ → ℤ) (I : ℤ → ℤ) (o : ℤ)
    (l : List (ℤ × ℤ)) (st : State) : Prop :=
  ∃ Pt' I', st = mk pc' R Pt' M I' cur ∧ Fr Pt Pt' ∧
    (∀ r, r ≠ 41 → r ≠ 43 → r ≠ 45 → r < 60 → Pt' r = Pt r) ∧
    Pt' 45 = o + 2 * l.length ∧ Arr I' o l ∧
    (∀ z, z < o ∨ o + 2 * l.length ≤ z → I' z = I z)

lemma merge_spec {pc0 : ℕ} (hP : At P pc0 (mergeB pc0)) (N : ℕ) :
    ∀ (A B : List (ℤ × ℤ)), A.length + B.length = N → ∀ (a b o : ℤ) (Pt : ℕ → ℤ) (I : ℤ → ℤ),
      Pt 31 = 1 → Pt 32 = 2 → Pt 41 = a → Pt 42 = a + 2 * A.length → Pt 43 = b →
      Pt 44 = b + 2 * B.length → Pt 45 = o → a + 2 * A.length ≤ o → b + 2 * B.length ≤ o →
      Arr I a A → Arr I b B →
      To P t (25 * N + 2) (mk pc0 R Pt M I cur)
        (MPost (pc0 + 34) cur R M Pt I o (A.merge B leP)) := by
  have h0 : At P pc0 (cmpB pc0) := At.left hP
  have h1 : At P (pc0 + 16) (takeB 41 pc0 ++ takeB 43 pc0) := At.right hP rfl
  have hL : At P (pc0 + 16) (takeB 41 pc0) := At.left h1
  have hRt : At P (pc0 + 25) (takeB 43 pc0) := At.right h1 rfl
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro A B hN a b o Pt I h31 h32 h41 h42 h43 h44 h45 hao hbo hA hB
  -- one take step from the left or right, then the induction hypothesis
  have stepL : ∀ (x : ℤ × ℤ) (A' : List (ℤ × ℤ)), A = x :: A' → ∀ (Q : ℕ → ℤ), Fr Pt Q →
      (∀ r, r < 60 → Q r = Pt r) →
      To P t (25 * (A'.length + B.length) + 11) (mk (pc0 + 16) R Q M I cur)
        (MPost (pc0 + 34) cur R M Pt I o (x :: A'.merge B leP)) := by
    intro x A' eA Q FQ low
    subst eA
    have lA : ((x :: A').length : ℤ) = A'.length + 1 := by simp
    obtain ⟨hx1, hx2, hA'⟩ := hA
    refine (take_spec (cur := cur) 41 pc0 (Or.inl rfl) hL x a o
      (by rw [low 31 (by omega)]; exact h31) (by rw [low 32 (by omega)]; exact h32)
      (by rw [low 41 (by omega)]; exact h41) (by rw [low 45 (by omega)]; exact h45)
      hx1 hx2 (by omega)).trans (k2 := 25 * (A'.length + B.length) + 2) (fun st h => ?_)
      (by omega)
    obtain ⟨Q1, I1, rfl, F1, v41, v45, k1, o1, o2, keep⟩ := h
    have hlt : A'.length + B.length < N := by rw [← hN, List.length_cons]; omega
    have hA1 : Arr I1 (a + 2) A' :=
      Arr_congr _ _ (fun z _ h2 => keep z (by omega) (by omega)) hA'
    have hB1 : Arr I1 b B :=
      Arr_congr _ _ (fun z _ h2 => keep z (by omega) (by omega)) hB
    refine (ih _ hlt A' B rfl (a + 2) b (o + 2) Q1 I1
      (by rw [k1 31 (by omega) (by omega) (by omega), low 31 (by omega)]; exact h31)
      (by rw [k1 32 (by omega) (by omega) (by omega), low 32 (by omega)]; exact h32)
      v41 (by rw [k1 42 (by omega) (by omega) (by omega), low 42 (by omega), h42, lA]; ring)
      (by rw [k1 43 (by omega) (by omega) (by omega), low 43 (by omega)]; exact h43)
      (by rw [k1 44 (by omega) (by omega) (by omega), low 44 (by omega)]; exact h44)
      v45 (by omega) (by omega) hA1 hB1).mono le_rfl |>.trans (k2 := 0)
      (fun st h => To.done ?_) (by omega)
    obtain ⟨Q2, I2, rfl, F2, k2, w45, harr, keep2⟩ := h
    have ll : ((x :: A'.merge B leP).length : ℤ) = (A'.merge B leP).length + 1 := by simp
    refine ⟨Q2, I2, rfl, FQ.trans (F1.trans F2), fun r r1 r2 r3 r4 => ?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [k2 r r1 r2 r3 r4, k1 r r1 r3 r4, low r r4]
    · rw [w45, ll]; ring
    · rw [keep2 o (Or.inl (by omega))]; exact o1
    · rw [keep2 (o + 1) (Or.inl (by omega))]; exact o2
    · exact harr
    · intro z hz
      rw [ll] at hz
      rw [keep2 z (by omega), keep z (by omega) (by omega)]
  have stepR : ∀ (y : ℤ × ℤ) (B' : List (ℤ × ℤ)), B = y :: B' → ∀ (Q : ℕ → ℤ), Fr Pt Q →
      (∀ r, r < 60 → Q r = Pt r) →
      To P t (25 * (A.length + B'.length) + 11) (mk (pc0 + 25) R Q M I cur)
        (MPost (pc0 + 34) cur R M Pt I o (y :: A.merge B' leP)) := by
    intro y B' eB Q FQ low
    subst eB
    have lB : ((y :: B').length : ℤ) = B'.length + 1 := by simp
    obtain ⟨hy1, hy2, hB'⟩ := hB
    refine (take_spec (cur := cur) 43 pc0 (Or.inr rfl) hRt y b o
      (by rw [low 31 (by omega)]; exact h31) (by rw [low 32 (by omega)]; exact h32)
      (by rw [low 43 (by omega)]; exact h43) (by rw [low 45 (by omega)]; exact h45)
      hy1 hy2 (by omega)).trans (k2 := 25 * (A.length + B'.length) + 2) (fun st h => ?_)
      (by omega)
    obtain ⟨Q1, I1, rfl, F1, v43, v45, k1, o1, o2, keep⟩ := h
    have hlt : A.length + B'.length < N := by rw [← hN, List.length_cons]; omega
    have hA1 : Arr I1 a A :=
      Arr_congr _ _ (fun z _ h2 => keep z (by omega) (by omega)) hA
    have hB1 : Arr I1 (b + 2) B' :=
      Arr_congr _ _ (fun z _ h2 => keep z (by omega) (by omega)) hB'
    refine (ih _ hlt A B' rfl a (b + 2) (o + 2) Q1 I1
      (by rw [k1 31 (by omega) (by omega) (by omega), low 31 (by omega)]; exact h31)
      (by rw [k1 32 (by omega) (by omega) (by omega), low 32 (by omega)]; exact h32)
      (by rw [k1 41 (by omega) (by omega) (by omega), low 41 (by omega)]; exact h41)
      (by rw [k1 42 (by omega) (by omega) (by omega), low 42 (by omega)]; exact h42)
      v43 (by rw [k1 44 (by omega) (by omega) (by omega), low 44 (by omega), h44, lB]; ring)
      v45 (by omega) (by omega) hA1 hB1).mono le_rfl |>.trans (k2 := 0)
      (fun st h => To.done ?_) (by omega)
    obtain ⟨Q2, I2, rfl, F2, k2, w45, harr, keep2⟩ := h
    have ll : ((y :: A.merge B' leP).length : ℤ) = (A.merge B' leP).length + 1 := by simp
    refine ⟨Q2, I2, rfl, FQ.trans (F1.trans F2), fun r r1 r2 r3 r4 => ?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [k2 r r1 r2 r3 r4, k1 r r2 r3 r4, low r r4]
    · rw [w45, ll]; ring
    · rw [keep2 o (Or.inl (by omega))]; exact o1
    · rw [keep2 (o + 1) (Or.inl (by omega))]; exact o2
    · exact harr
    · intro z hz
      rw [ll] at hz
      rw [keep2 z (by omega), keep z (by omega) (by omega)]
  cases hAc : A with
  | nil =>
    have c0 : Pt 42 ≤ Pt 41 := by rw [h42, h41, hAc]; simp
    cases hBc : B with
    | nil =>
      have hN0 : N = 0 := by rw [← hN, hAc, hBc]; rfl
      subst hN0
      refine i_pjle_t (k := 1) (h0 0 (by simp [cmpB])) c0 ?_
      refine i_pjle_t (k := 0) (h0 14 (by simp [cmpB]))
        (by rw [h44, h43, hBc]; simp) (To.done ?_)
      refine ⟨Pt, I, rfl, Fr.refl _, fun _ _ _ _ _ => rfl, ?_, ?_, fun _ _ => rfl⟩
      · rw [h45]; simp
      · simp [Arr]
    | cons y B' =>
      have hNe : N = B'.length + 1 := by rw [← hN, hAc, hBc]; simp
      refine To.mono (k := (25 * (A.length + B'.length) + 11) + 1 + 1 + 1) ?_
        (by rw [hAc, List.length_nil]; omega)
      refine i_pjle_t (h0 0 (by simp [cmpB])) c0 ?_
      refine i_pjle_f (h0 14 (by simp [cmpB]))
        (by rw [h44, h43, hBc, List.length_cons]; omega) ?_
      refine i_pjle_t (h0 15 (by simp [cmpB])) le_rfl ?_
      have := stepR y B' hBc Pt (Fr.refl _) (fun _ _ => rfl)
      rw [hAc] at this ⊢
      simpa [List.merge] using this
  | cons x A' =>
    have c0 : ¬ Pt 42 ≤ Pt 41 := by rw [h42, h41, hAc, List.length_cons]; omega
    cases hBc : B with
    | nil =>
      have hNe : N = A'.length + 1 := by rw [← hN, hAc, hBc]; simp
      refine To.mono (k := (25 * (A'.length + B.length) + 11) + 1 + 1) ?_
        (by rw [hBc, List.length_nil]; omega)
      refine i_pjle_f (h0 0 (by simp [cmpB])) c0 ?_
      refine i_pjle_t (h0 1 (by simp [cmpB])) (by rw [h44, h43, hBc]; simp) ?_
      have := stepL x A' hAc Pt (Fr.refl _) (fun _ _ => rfl)
      rw [hBc] at this ⊢
      simpa [List.merge] using this
    | cons y B' =>
      have cq : ¬ Pt 44 ≤ Pt 43 := by rw [h44, h43, hBc, List.length_cons]; omega
      have hNe : N = A'.length + B'.length + 2 := by
        rw [← hN, hAc, hBc]; simp; omega
      have hA0 := hA
      have hB0 := hB
      rw [hAc] at hA0
      rw [hBc] at hB0
      refine (cmp_spec (cur := cur) h0 x y a b h31 h41 h43 c0 cq hA0.1 hA0.2.1 hB0.1
        hB0.2.1).trans (k2 := 25 * N + 2 - 14) (fun st h => ?_) (by omega)
      obtain ⟨Q, rfl, FQ, low⟩ := h
      have em : (x :: A').merge (y :: B') leP
          = if leP x y then x :: A'.merge (y :: B') leP else y :: (x :: A').merge B' leP := by
        simp [List.merge]
      by_cases c : leP x y = true
      · rw [if_pos c, em, if_pos c]
        have := stepL x A' hAc Q FQ low
        rw [hBc] at this
        refine this.mono ?_
        rw [List.length_cons]; omega
      · rw [if_neg c, em, if_neg c]
        have := stepR y B' hBc Q FQ low
        rw [hAc] at this
        refine this.mono ?_
        rw [List.length_cons]; omega

/-! ### One pass -/

def passL (w : ℕ) (l : List (ℤ × ℤ)) : List (ℤ × ℤ) :=
  if h : l = [] ∨ w = 0 then []
  else (l.take w).merge ((l.drop w).take w) leP ++ passL w (l.drop (2 * w))
termination_by l.length
decreasing_by
  rw [not_or] at h
  have := List.length_pos_of_ne_nil h.1
  rw [List.length_drop]
  omega

lemma split3 (w : ℕ) (l : List (ℤ × ℤ)) :
    l = l.take w ++ ((l.drop w).take w ++ l.drop (2 * w)) := by
  rw [two_mul, ← List.drop_drop, List.take_append_drop, List.take_append_drop]

lemma split3_len (w : ℕ) (l : List (ℤ × ℤ)) :
    l.length = (l.take w).length + ((l.drop w).take w).length + (l.drop (2 * w)).length := by
  have := congrArg List.length (split3 w l)
  rw [List.length_append, List.length_append] at this
  omega

lemma passL_nil (w : ℕ) : passL w [] = [] := by rw [passL]; simp

lemma passL_cons (w : ℕ) (hw : 0 < w) (l : List (ℤ × ℤ)) (hl : l ≠ []) :
    passL w l = (l.take w).merge ((l.drop w).take w) leP ++ passL w (l.drop (2 * w)) := by
  rw [passL, dif_neg]
  rw [not_or]; exact ⟨hl, by omega⟩

lemma passL_perm (w : ℕ) (hw : 0 < w) (l : List (ℤ × ℤ)) : (passL w l).Perm l := by
  induction h : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
  by_cases hl : l = []
  · rw [hl, passL_nil]
  have hpos := List.length_pos_of_ne_nil hl
  rw [passL_cons w hw l hl]
  conv_rhs => rw [split3 w l, ← List.append_assoc]
  exact (List.merge_perm_append _).append
    (ih _ (by rw [List.length_drop]; omega) _ rfl)

lemma passL_length (w : ℕ) (hw : 0 < w) (l : List (ℤ × ℤ)) : (passL w l).length = l.length :=
  (passL_perm w hw l).length_eq

def Chk (w : ℕ) (l : List (ℤ × ℤ)) : Prop := ∀ i, Srt ((l.drop (i * w)).take w)

lemma Chk_one (l : List (ℤ × ℤ)) : Chk 1 l := by
  intro i
  unfold Srt
  generalize l.drop (i * 1) = d
  cases d <;> simp

lemma Chk_full (w : ℕ) (l : List (ℤ × ℤ)) (h : l.length ≤ w) (hc : Chk w l) : Srt l := by
  have := hc 0
  rwa [Nat.zero_mul, List.drop_zero, List.take_of_length_le h] at this

lemma Chk_drop (w k : ℕ) (l : List (ℤ × ℤ)) (hc : Chk w l) : Chk w (l.drop (k * w)) := by
  intro i
  rw [List.drop_drop, ← Nat.add_mul]
  exact hc _

lemma merge_srt {a b : List (ℤ × ℤ)} (ha : Srt a) (hb : Srt b) : Srt (a.merge b leP) :=
  List.pairwise_merge leP_trans leP_total _ _ ha hb

lemma passL_chk (w : ℕ) (hw : 0 < w) (l : List (ℤ × ℤ)) (hc : Chk w l) :
    Chk (2 * w) (passL w l) := by
  induction h : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
  by_cases hl : l = []
  · rw [hl, passL_nil]; intro i; simp [Srt]
  have hpos := List.length_pos_of_ne_nil hl
  rw [passL_cons w hw l hl]
  set m := (l.take w).merge ((l.drop w).take w) leP with hm
  have hms : Srt m := by
    refine merge_srt ?_ ?_
    · have := hc 0; rwa [Nat.zero_mul, List.drop_zero] at this
    · have := hc 1; rwa [Nat.one_mul] at this
  have hmlen : m.length = (l.take w).length + ((l.drop w).take w).length := by
    rw [hm, List.length_merge]
  have hrest : Chk (2 * w) (passL w (l.drop (2 * w))) :=
    ih _ (by rw [List.length_drop]; omega) _ (Chk_drop w 2 l hc) rfl
  by_cases hbig : 2 * w ≤ l.length
  · have e : m.length = 2 * w := by
      rw [hmlen, List.length_take, List.length_take, List.length_drop]; omega
    intro i
    cases i with
    | zero =>
      rw [Nat.zero_mul, List.drop_zero, List.take_left' e]; exact hms
    | succ i =>
      rw [show (i + 1) * (2 * w) = m.length + i * (2 * w) by rw [e]; ring,
        List.drop_length_add_append]
      exact hrest i
  · have e0 : l.drop (2 * w) = [] := List.drop_of_length_le (by omega)
    rw [e0, passL_nil, List.append_nil]
    have e : m.length ≤ 2 * w := by
      rw [hmlen, List.length_take, List.length_take, List.length_drop]; omega
    intro i
    cases i with
    | zero => rw [Nat.zero_mul, List.drop_zero, List.take_of_length_le e]; exact hms
    | succ i =>
      have : m.length ≤ (i + 1) * (2 * w) :=
        e.trans (Nat.le_mul_of_pos_left _ (by omega))
      rw [List.drop_of_length_le this]; simp [Srt]

lemma block_loop (hP : At P pc (sortB pc)) (w : ℕ) (hw : 0 < w) (E : ℤ) (N : ℕ) :
    ∀ (l : List (ℤ × ℤ)), l.length = N → ∀ (i : ℤ) (Pt : ℕ → ℤ) (I : ℤ → ℤ),
      Pt 31 = 1 → Pt 32 = 2 → Pt 35 = 2 * w → Pt 36 = E → Pt 40 = i → E = i + 2 * l.length →
      i + 2 * l.length ≤ Pt 45 → Arr I i l →
      To P t (39 * N + 1) (mk (pc + 4) R Pt M I cur) (fun st => ∃ Pt' I',
        st = mk (pc + 49) R Pt' M I' cur ∧ Fr Pt Pt' ∧
        (∀ r, r ≤ 39 ∨ (46 ≤ r ∧ r ≤ 59) → Pt' r = Pt r) ∧ Arr I' (Pt 45) (passL w l) ∧
        (∀ z, z < Pt 45 → I' z = I z)) := by
  have hA : At P pc ([ c_ (.pjle 34 35 (pc + 52)), .padd 36 33 34, c_ (.pcopy 45 36),
      c_ (.pcopy 40 33) ]) := At.left hP
  have hB : At P (pc + 4) ([ c_ (.pjle 36 40 (pc + 49)), c_ (.pcopy 41 40), .padd 42 40 35,
      c_ (.pjle 42 36 (pc + 9)), c_ (.pcopy 42 36), c_ (.pcopy 43 42), .padd 44 42 35,
      c_ (.pjle 44 36 (pc + 13)), c_ (.pcopy 44 36) ] ++ (mergeB (pc + 13) ++
      [ c_ (.pcopy 40 44), c_ (.pjle 31 31 (pc + 4)), c_ (.pcopy 33 36), .padd 35 35 35,
        c_ (.pjle 31 31 pc) ])) := At.right hP rfl
  have hH := At.left hB
  have hC : At P (pc + 13) (mergeB (pc + 13) ++
      [ c_ (.pcopy 40 44), c_ (.pjle 31 31 (pc + 4)), c_ (.pcopy 33 36), .padd 35 35 35,
        c_ (.pjle 31 31 pc) ]) := At.right hB rfl
  have hMg := At.left hC
  have hT : At P (pc + 47) [ c_ (.pcopy 40 44), c_ (.pjle 31 31 (pc + 4)), c_ (.pcopy 33 36),
      .padd 35 35 35, c_ (.pjle 31 31 pc) ] := At.right hC rfl
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro l hN i Pt I h31 h32 h35 h36 h40 hE ho harr
  by_cases hl : l = []
  · refine To.mono (k := 0 + 1) ?_ (by omega)
    refine i_pjle_t (hH 0 (by simp)) (by rw [h36, h40, hE, hl]; simp) (To.done ?_)
    refine ⟨Pt, I, rfl, Fr.refl _, fun _ _ => rfl, ?_, fun _ _ => rfl⟩
    rw [hl, passL_nil]; trivial
  have hpos := List.length_pos_of_ne_nil hl
  set A := l.take w with hAd
  set B := (l.drop w).take w with hBd
  set rest := l.drop (2 * w) with hrd
  have hlen : l.length = A.length + B.length + rest.length := split3_len w l
  have hAlen : A.length = min w l.length := List.length_take
  have hBlen : B.length = min w (l.length - w) := by rw [hBd, List.length_take, List.length_drop]
  have harr3 := harr
  rw [split3 w l, Arr_append, Arr_append, ← hAd, ← hBd, ← hrd] at harr3
  obtain ⟨arrA, arrB, arrR⟩ := harr3
  have hrlt : rest.length < N := by omega
  have hsz : 1 ≤ A.length + B.length := by omega
  refine To.mono (k := (8 + (25 * (A.length + B.length) + 2) + 2 + (39 * rest.length + 1)) + 1)
    ?_ (by omega)
  refine i_pjle_f (hH 0 (by simp)) (by rw [h36, h40, hE]; omega) ?_
  -- set up the bounds of the two runs
  have setup : To P t 8 (mk (pc + 5) R Pt M I cur) (fun st => ∃ Q,
      st = mk (pc + 13) R Q M I cur ∧ Fr Pt Q ∧ (∀ r, r ≤ 40 ∨ (45 ≤ r ∧ r ≤ 59) → Q r = Pt r) ∧
      Q 41 = i ∧ Q 42 = i + 2 * A.length ∧ Q 43 = i + 2 * A.length ∧
      Q 44 = i + 2 * A.length + 2 * B.length) := by
    refine i_pcopy (hH 1 (by simp)) ?_
    refine i_padd (hH 2 (by simp)) ?_
    have second : ∀ (Q : ℕ → ℤ), Fr Pt Q → (∀ r, r ≤ 40 ∨ (45 ≤ r ∧ r ≤ 59) → Q r = Pt r) → Q 41 = i →
        Q 42 = i + 2 * A.length →
        To P t 4 (mk (pc + 9) R Q M I cur) (fun st => ∃ Q',
          st = mk (pc + 13) R Q' M I cur ∧ Fr Pt Q' ∧ (∀ r, r ≤ 40 ∨ (45 ≤ r ∧ r ≤ 59) → Q' r = Pt r) ∧
          Q' 41 = i ∧ Q' 42 = i + 2 * A.length ∧ Q' 43 = i + 2 * A.length ∧
          Q' 44 = i + 2 * A.length + 2 * B.length) := by
      intro Q FQ low q41 q42
      refine i_pcopy (hH 5 (by simp)) ?_
      refine i_padd (hH 6 (by simp)) ?_
      have e35 : Q 35 = 2 * w := by rw [low 35 (by omega)]; exact h35
      have e36 : Q 36 = E := by rw [low 36 (by omega)]; exact h36
      generalize hQ1 : Function.update (Function.update Q 43 (Q 42)) 44
        (Function.update Q 43 (Q 42) 42 + Function.update Q 43 (Q 42) 35) = Q1
      have FQ1 : Fr Pt Q1 := by rw [← hQ1]; exact (FQ.upd _ (by decide)).upd _ (by decide)
      have low1 : ∀ r, r ≠ 43 → r ≠ 44 → Q1 r = Q r := by
        intro r a b; rw [← hQ1, Function.update_of_ne b, Function.update_of_ne a]
      have v43 : Q1 43 = i + 2 * A.length := by
        rw [← hQ1]; simp [Function.update_apply, q42]
      have v44 : Q1 44 = i + 2 * A.length + 2 * w := by
        rw [← hQ1]; simp [Function.update_apply, q42, e35]
      have v36 : Q1 36 = E := by rw [low1 36 (by omega) (by omega)]; exact e36
      have fin : ∀ Q2 : ℕ → ℤ, Fr Pt Q2 → (∀ r, r ≠ 44 → Q2 r = Q1 r) →
          Q2 44 = i + 2 * A.length + 2 * B.length →
          ∃ Q', mk (pc + 13) R Q2 M I cur = mk (pc + 13) R Q' M I cur ∧ Fr Pt Q' ∧
            (∀ r, r ≤ 40 ∨ (45 ≤ r ∧ r ≤ 59) → Q' r = Pt r) ∧ Q' 41 = i ∧ Q' 42 = i + 2 * A.length ∧
            Q' 43 = i + 2 * A.length ∧ Q' 44 = i + 2 * A.length + 2 * B.length := by
        intro Q2 F2 l2 w44
        refine ⟨Q2, rfl, F2, fun r hr => ?_, ?_, ?_, ?_, w44⟩
        · rw [l2 r (by omega), low1 r (by omega) (by omega), low r hr]
        · rw [l2 41 (by omega), low1 41 (by omega) (by omega)]; exact q41
        · rw [l2 42 (by omega), low1 42 (by omega) (by omega)]; exact q42
        · rw [l2 43 (by omega)]; exact v43
      by_cases c : Q1 44 ≤ Q1 36
      · refine To.mono (k := 0 + 1) ?_ (by omega)
        refine i_pjle_t (hH 7 (by simp)) c (To.done ?_)
        refine fin Q1 FQ1 (fun _ _ => rfl) ?_
        rw [v44]; rw [v44, v36] at c; omega
      · refine i_pjle_f (hH 7 (by simp)) c ?_
        refine i_pcopy (hH 8 (by simp)) (To.done ?_)
        refine fin _ (FQ1.upd _ (by decide)) (fun r hr => Function.update_of_ne hr _ _) ?_
        rw [Function.update_self, v36]; rw [v44, v36] at c; omega
    generalize hQ0 : Function.update (Function.update Pt 41 (Pt 40)) 42
      (Function.update Pt 41 (Pt 40) 40 + Function.update Pt 41 (Pt 40) 35) = Q0
    have FQ0 : Fr Pt Q0 := by
      rw [← hQ0]; exact ((Fr.refl _).upd _ (by decide)).upd _ (by decide)
    have low0 : ∀ r, r ≠ 41 → r ≠ 42 → Q0 r = Pt r := by
      intro r a b; rw [← hQ0, Function.update_of_ne b, Function.update_of_ne a]
    have v41 : Q0 41 = i := by rw [← hQ0]; simp [Function.update_apply, h40]
    have v42 : Q0 42 = i + 2 * w := by rw [← hQ0]; simp [Function.update_apply, h40, h35]
    have v36 : Q0 36 = E := by rw [low0 36 (by omega) (by omega)]; exact h36
    by_cases c : Q0 42 ≤ Q0 36
    · refine To.mono (k := 4 + 1) ?_ (by omega)
      refine i_pjle_t (hH 3 (by simp)) c ?_
      refine second Q0 FQ0 (fun r hr => low0 r (by omega) (by omega)) v41 ?_
      rw [v42]; rw [v42, v36] at c; omega
    · refine i_pjle_f (hH 3 (by simp)) c ?_
      refine i_pcopy (hH 4 (by simp)) ?_
      refine second _ (FQ0.upd _ (by decide)) (fun r hr => ?_) ?_ ?_
      · rw [Function.update_of_ne (by omega), low0 r (by omega) (by omega)]
      · rw [Function.update_of_ne (by omega)]; exact v41
      · rw [Function.update_self, v36]; rw [v42, v36] at c; omega
  refine setup.trans (k2 := (25 * (A.length + B.length) + 2) + 2 + (39 * rest.length + 1))
    (fun st h => ?_) (by omega)
  obtain ⟨Q, rfl, FQ, low, q41, q42, q43, q44⟩ := h
  have hlz : (l.length : ℤ) = A.length + B.length + rest.length := by rw [hlen]; push_cast; ring
  refine (merge_spec hMg (A.length + B.length) A B rfl i (i + 2 * A.length) (Pt 45) Q I
    (by rw [low 31 (by omega)]; exact h31) (by rw [low 32 (by omega)]; exact h32)
    q41 q42 q43 q44 (low 45 (by omega)) (by omega) (by omega) arrA arrB).trans
    (k2 := 2 + (39 * rest.length + 1)) (fun st h => ?_) (by omega)
  obtain ⟨Q1, I1, rfl, F1, k1, w45, marr, keep⟩ := h
  refine To.mono (k := (39 * rest.length + 1) + 1 + 1) ?_ (by omega)
  refine i_pcopy (hT 0 (by simp)) ?_
  refine i_pjle_t (hT 1 (by simp)) le_rfl ?_
  have g44 : Q1 44 = i + 2 * A.length + 2 * B.length := by
    rw [k1 44 (by omega) (by omega) (by omega) (by omega)]; exact q44
  have e40 : Function.update Q1 40 (Q1 44) 40 = i + 2 * A.length + 2 * B.length := by
    rw [Function.update_self, g44]
  have kk : ∀ r, r ≤ 39 ∨ (46 ≤ r ∧ r ≤ 59) → Function.update Q1 40 (Q1 44) r = Pt r := by
    intro r hr
    rw [Function.update_of_ne (by omega),
      k1 r (by omega) (by omega) (by omega) (by omega), low r (by omega)]
  have e45 : Function.update Q1 40 (Q1 44) 45
      = Pt 45 + 2 * ((A.merge B leP).length : ℕ) := by
    rw [Function.update_of_ne (by omega)]; exact w45
  have ml : (A.merge B leP).length = A.length + B.length := List.length_merge ..
  have mlz : ((A.merge B leP).length : ℤ) = A.length + B.length := by rw [ml]; push_cast; ring
  have arrR1 : Arr I1 (i + 2 * A.length + 2 * B.length) rest :=
    Arr_congr _ _ (fun z _ h2 => keep z (Or.inl (by omega))) arrR
  refine (ih rest.length hrlt rest rfl (i + 2 * A.length + 2 * B.length)
    (Function.update Q1 40 (Q1 44)) I1
    (by rw [kk 31 (by omega)]; exact h31) (by rw [kk 32 (by omega)]; exact h32)
    (by rw [kk 35 (by omega)]; exact h35) (by rw [kk 36 (by omega)]; exact h36) e40
    (by omega) (by rw [e45]; omega) arrR1).trans (k2 := 0) (fun st h => To.done ?_) (by omega)
  obtain ⟨Q2, I2, rfl, F2, k2, parr, keep2⟩ := h
  refine ⟨Q2, I2, rfl, FQ.trans (F1.trans ((Fr.upd (Fr.refl _) _ (by decide)).trans F2)),
    fun r hr => by rw [k2 r hr, kk r hr], ?_, ?_⟩
  · rw [passL_cons w hw l hl, ← hAd, ← hBd, ← hrd, Arr_append]
    refine ⟨Arr_congr _ _ (fun z _ h2 => keep2 z (by rw [e45]; omega)) marr, ?_⟩
    rw [← e45]; exact parr
  · intro z hz
    rw [keep2 z (by rw [e45]; omega), keep z (Or.inl hz)]

/-! ### The sort -/

lemma sort_outer (hP : At P pc (sortB pc)) (m : ℕ) (K : ℕ) :
    ∀ j, Nat.clog 2 m - j = K → ∀ (S : ℤ) (l : List (ℤ × ℤ)) (Pt : ℕ → ℤ) (I : ℤ → ℤ),
      l.length = m → Chk (2 ^ j) l → Pt 31 = 1 → Pt 32 = 2 → Pt 33 = S → Pt 34 = 2 * m →
      Pt 35 = 2 * (2 ^ j : ℕ) → Arr I S l →
      To P t (47 * m * K + 1) (mk pc R Pt M I cur) (fun st => ∃ Pt' I' l',
        st = mk (pc + 52) R Pt' M I' cur ∧ Fr Pt Pt' ∧
        (∀ r, r ≤ 32 ∨ r = 34 ∨ (46 ≤ r ∧ r ≤ 59) → Pt' r = Pt r) ∧ S ≤ Pt' 33 ∧
        l'.Perm l ∧ Srt l' ∧ Arr I' (Pt' 33) l' ∧ (∀ z, z < S → I' z = I z)) := by
  have hA : At P pc ([ c_ (.pjle 34 35 (pc + 52)), .padd 36 33 34, c_ (.pcopy 45 36),
      c_ (.pcopy 40 33) ]) := At.left hP
  have hB : At P (pc + 4) ([ c_ (.pjle 36 40 (pc + 49)), c_ (.pcopy 41 40), .padd 42 40 35,
      c_ (.pjle 42 36 (pc + 9)), c_ (.pcopy 42 36), c_ (.pcopy 43 42), .padd 44 42 35,
      c_ (.pjle 44 36 (pc + 13)), c_ (.pcopy 44 36) ] ++ (mergeB (pc + 13) ++
      [ c_ (.pcopy 40 44), c_ (.pjle 31 31 (pc + 4)), c_ (.pcopy 33 36), .padd 35 35 35,
        c_ (.pjle 31 31 pc) ])) := At.right hP rfl
  have hC : At P (pc + 13) (mergeB (pc + 13) ++
      [ c_ (.pcopy 40 44), c_ (.pjle 31 31 (pc + 4)), c_ (.pcopy 33 36), .padd 35 35 35,
        c_ (.pjle 31 31 pc) ]) := At.right hB rfl
  have hT : At P (pc + 47) [ c_ (.pcopy 40 44), c_ (.pjle 31 31 (pc + 4)), c_ (.pcopy 33 36),
      .padd 35 35 35, c_ (.pjle 31 31 pc) ] := At.right hC rfl
  induction K using Nat.strong_induction_on with
  | _ K ih =>
  intro j hK S l Pt I hlm hc h31 h32 h33 h34 h35 harr
  by_cases hdone : m ≤ 2 ^ j
  · refine To.mono (k := 0 + 1) ?_ (by omega)
    refine i_pjle_t (hA 0 (by simp)) (by rw [h34, h35]; omega) (To.done ?_)
    refine ⟨Pt, I, l, rfl, Fr.refl _, fun _ _ => rfl, by rw [h33], List.Perm.refl _,
      Chk_full _ _ (by omega) hc, by rw [h33]; exact harr, fun _ _ => rfl⟩
  have hlt : 2 ^ j < m := by omega
  have hj : j < Nat.clog 2 m := (Nat.lt_clog_iff_pow_lt (by omega)).2 hlt
  have hm2 : 2 ≤ m := by
    have := Nat.one_le_two_pow (n := j); omega
  have hw : 0 < 2 ^ j := Nat.two_pow_pos j
  have hcost : 47 * m * K = 47 * m * (K - 1) + 47 * m := by
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    rw [Nat.add_sub_cancel]; ring
  refine To.mono (k := (((39 * m + 1) + ((47 * m * (K - 1) + 1) + 1 + 1 + 1)) + 1 + 1 + 1) + 1)
    ?_ (by omega)
  refine i_pjle_f (hA 0 (by simp)) (by rw [h34, h35]; omega) ?_
  refine i_padd (hA 1 (by simp)) ?_
  refine i_pcopy (hA 2 (by simp)) ?_
  refine i_pcopy (hA 3 (by simp)) ?_
  generalize hQ : Function.update (Function.update (Function.update Pt 36 (Pt 33 + Pt 34)) 45
    (Function.update Pt 36 (Pt 33 + Pt 34) 36)) 40
    (Function.update (Function.update Pt 36 (Pt 33 + Pt 34)) 45
      (Function.update Pt 36 (Pt 33 + Pt 34) 36) 33) = Q
  have FQ : Fr Pt Q := by
    rw [← hQ]
    exact (((Fr.refl _).upd _ (by decide)).upd _ (by decide)).upd _ (by decide)
  have low : ∀ r, r ≠ 36 → r ≠ 45 → r ≠ 40 → Q r = Pt r := by
    intro r a b c
    rw [← hQ, Function.update_of_ne c, Function.update_of_ne b, Function.update_of_ne a]
  have q36 : Q 36 = S + 2 * m := by rw [← hQ]; simp [Function.update_apply, h33, h34]
  have q45 : Q 45 = S + 2 * m := by rw [← hQ]; simp [Function.update_apply, h33, h34]
  have q40 : Q 40 = S := by rw [← hQ]; simp [Function.update_apply, h33]
  have hlz : (l.length : ℤ) = m := by rw [hlm]
  refine (block_loop hP (2 ^ j) hw (S + 2 * m) m l hlm S Q I
    (by rw [low 31 (by omega) (by omega) (by omega)]; exact h31)
    (by rw [low 32 (by omega) (by omega) (by omega)]; exact h32)
    (by rw [low 35 (by omega) (by omega) (by omega)]; exact h35)
    q36 q40 (by rw [hlz]) (by rw [q45, hlz]) harr).trans
    (k2 := (47 * m * (K - 1) + 1) + 1 + 1 + 1) (fun st h => ?_) le_rfl
  obtain ⟨Q1, I1, rfl, F1, k1, parr, keep⟩ := h
  rw [q45] at parr keep
  refine i_pcopy (hT 2 (by simp)) ?_
  refine i_padd (hT 3 (by simp)) ?_
  refine i_pjle_t (hT 4 (by simp)) le_rfl ?_
  generalize hQ2 : Function.update (Function.update Q1 33 (Q1 36)) 35
    (Function.update Q1 33 (Q1 36) 35 + Function.update Q1 33 (Q1 36) 35) = Q2
  have F2 : Fr Q1 Q2 := by
    rw [← hQ2]; exact ((Fr.refl _).upd _ (by decide)).upd _ (by decide)
  have low2 : ∀ r, r ≠ 33 → r ≠ 35 → Q2 r = Q1 r := by
    intro r a b; rw [← hQ2, Function.update_of_ne b, Function.update_of_ne a]
  have kk : ∀ r, r ≤ 32 ∨ r = 34 ∨ (46 ≤ r ∧ r ≤ 59) → Q2 r = Pt r := by
    intro r hr
    rw [low2 r (by omega) (by omega), k1 r (by omega),
      low r (by omega) (by omega) (by omega)]
  have w33 : Q2 33 = S + 2 * m := by
    rw [← hQ2]; simp [Function.update_apply, k1 36 (by omega), q36]
  have w35 : Q2 35 = 2 * (2 ^ (j + 1) : ℕ) := by
    have : Q1 35 = 2 * (2 ^ j : ℕ) := by
      rw [k1 35 (by omega), low 35 (by omega) (by omega) (by omega)]; exact h35
    rw [← hQ2]; simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, this]
    push_cast; ring
  have hc' : Chk (2 ^ (j + 1)) (passL (2 ^ j) l) := by
    rw [pow_succ']; exact passL_chk _ hw _ hc
  refine (ih (K - 1) (by omega) (j + 1) (by omega) (S + 2 * m) (passL (2 ^ j) l) Q2 I1
    (by rw [passL_length _ hw, hlm]) hc' (by rw [kk 31 (by omega)]; exact h31)
    (by rw [kk 32 (by omega)]; exact h32) w33 (by rw [kk 34 (by omega)]; exact h34) w35
    parr).trans (k2 := 0) (fun st h => To.done ?_) (by omega)
  obtain ⟨Q3, I3, l', rfl, F3, k3, hS, hp, hs, ha, hz⟩ := h
  refine ⟨Q3, I3, l', rfl, FQ.trans (F1.trans (F2.trans F3)),
    fun r hr => by rw [k3 r hr, kk r hr], by omega, hp.trans (passL_perm _ hw _), hs, ha,
    fun z hz' => by rw [hz z (by omega), keep z (by omega)]⟩

/-- **The sort.** -/
lemma sort_spec (hP : At P pc (sortB pc)) (S : ℤ) (l : List (ℤ × ℤ)) (h31 : Pt 31 = 1)
    (h32 : Pt 32 = 2) (h33 : Pt 33 = S) (h34 : Pt 34 = 2 * l.length) (h35 : Pt 35 = 2)
    (harr : Arr I S l) :
    To P t (47 * l.length * Nat.clog 2 l.length + 1) (mk pc R Pt M I cur)
      (fun st => ∃ Pt' I' l',
        st = mk (pc + 52) R Pt' M I' cur ∧ Fr Pt Pt' ∧
        (∀ r, r ≤ 32 ∨ r = 34 ∨ (46 ≤ r ∧ r ≤ 59) → Pt' r = Pt r) ∧ S ≤ Pt' 33 ∧
        l'.Perm l ∧ Srt l' ∧ Arr I' (Pt' 33) l' ∧ (∀ z, z < S → I' z = I z)) :=
  sort_outer hP l.length _ 0 (Nat.sub_zero _) S l Pt I rfl (by rw [pow_zero]; exact Chk_one l)
    h31 h32 h33 h34 (by simpa using h35) harr

end NodeStableProj.ReleaseProgG
end

section
/-! The laws of the random choices read from the tape: the head of the tape, inversion sampling
and the Fisher–Yates indices. -/

set_option linter.unusedSimpArgs false

namespace NodeStableProj.ReleaseProg5
open NodeStableProj.Main MeasureTheory
open scoped ENNReal unitInterval

instance : IsProbabilityMeasure tapeLaw := by unfold tapeLaw; infer_instance

end NodeStableProj.ReleaseProg5
end

theorem solution : type_of% @NodeStableProj.ReleaseProgG.sort_spec := @NodeStableProj.ReleaseProgG.sort_spec
