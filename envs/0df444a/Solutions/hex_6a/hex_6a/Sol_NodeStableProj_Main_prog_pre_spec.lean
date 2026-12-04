-- Prove2me | solution 1 for NodeStableProj.Main.prog_pre_spec
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T19:48:25.889253+00:00
-- url     : https://prove2.me/submissions/711ee712-27ee-4c4b-ad97-8f05b87a9fae

import Mathlib
import Theorems.hex_78.hex_c1.Thm_NodeStableProj_Main_prog_sort_spec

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

lemma i_pset {c : ℤ} (h : P[pc]? = some (.core (.pset q c)))
    (H : To P t k (mk (pc + 1) R (Function.update Pt q c) M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h])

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

lemma Arr_of_get (I : ℤ → ℤ) (l : List (ℤ × ℤ)) : ∀ a : ℤ,
    (∀ j (h : j < l.length), I (a + 2 * j) = (l[j]).1 ∧ I (a + 2 * j + 1) = (l[j]).2) →
    Arr I a l := by
  induction l with
  | nil => intros; trivial
  | cons x l ih =>
    intro a h
    have h0 := h 0 (by simp)
    simp at h0
    refine ⟨h0.1, h0.2, ih _ (fun j hj => ?_)⟩
    have := h (j + 1) (by simpa using hj)
    have e : a + 2 * ((j + 1 : ℕ) : ℤ) = a + 2 + 2 * j := by push_cast; ring
    rw [e] at this
    simpa using this

lemma Arr_get (I : ℤ → ℤ) (l : List (ℤ × ℤ)) : ∀ a : ℤ, Arr I a l →
    ∀ j (h : j < l.length), I (a + 2 * j) = (l[j]).1 ∧ I (a + 2 * j + 1) = (l[j]).2 := by
  induction l with
  | nil => intro a _ j h; simp at h
  | cons x l ih =>
    intro a ⟨h1, h2, h3⟩ j hj
    cases j with
    | zero => simp [h1, h2]
    | succ j =>
      have := ih _ h3 j (by simpa using hj)
      have e : a + 2 * ((j + 1 : ℕ) : ℤ) = a + 2 + 2 * j := by push_cast; ring
      rw [e]
      simpa using this

/-! ### The registers -/

lemma Fr.refl (a : ℕ → ℤ) : Fr a a := fun _ _ => rfl
lemma Fr.trans {a b c : ℕ → ℤ} (h : Fr a b) (h' : Fr b c) : Fr a c :=
  fun r hr => (h' r hr).trans (h r hr)
lemma Fr.upd {a b : ℕ → ℤ} (h : Fr a b) {q : ℕ} (v : ℤ) (hq : q ∈ used) :
    Fr a (Function.update b q v) := by
  intro r hr
  have e : r ≠ q := by rintro rfl; exact hr hq
  rw [Function.update_of_ne e, h r hr]

/-! ### The code -/

variable {P : Program} {t : ℕ → unitInterval} {pc cur : ℕ} {R : ℕ → ℝ} {Pt : ℕ → ℤ}
  {M : ℤ → ℝ} {I : ℤ → ℤ}

/-! ### The sort -/

theorem sort_spec : type_of% @NodeStableProj.Main.prog_sort_spec := @NodeStableProj.Main.prog_sort_spec

end NodeStableProj.ReleaseProgG
end

section
/-! Lemma B.1 on an arbitrary encoding: normalise and sort the edge list, then run the program for
the sorted input. -/

set_option linter.unusedSimpArgs false

namespace NodeStableProj.ReleaseProgG
open NodeStableProj.Main SmaleNinth MeasureTheory
open NodeStableProj.ReleaseProg

variable {P : Program} {t : ℕ → unitInterval} {pc cur : ℕ} {R : ℕ → ℝ} {Pt : ℕ → ℤ}
  {M : ℤ → ℝ} {I : ℤ → ℤ}

/-! ### Normalising the pairs -/

lemma norm_spec (hP : At P pc (normB pc)) (l : List (ℤ × ℤ)) :
    ∀ (i o : ℤ) (Pt : ℕ → ℤ) (I : ℤ → ℤ), Pt 31 = 1 → Pt 32 = 2 → Pt 40 = i → Pt 45 = o →
      Pt 50 = i + 2 * l.length → i + 2 * l.length ≤ o → Arr I i l →
      To P t (14 * l.length + 1) (mk pc R Pt M I cur) (fun st => ∃ Pt' I',
        st = mk (pc + 14) R Pt' M I' cur ∧ Fr Pt Pt' ∧
        (∀ r, r < 40 ∨ (46 ≤ r ∧ r < 60) → Pt' r = Pt r) ∧ Arr I' o (l.map normZ) ∧
        (∀ z, z < o → I' z = I z)) := by
  induction l with
  | nil =>
    intro i o Pt I h31 h32 h40 h45 h50 ho _
    refine i_pjle_t (k := 0) (hP 0 (by simp [normB])) (by rw [h50, h40]; simp) (To.done ?_)
    exact ⟨Pt, I, rfl, Fr.refl _, fun _ _ => rfl, trivial, fun _ _ => rfl⟩
  | cons x l ih =>
    intro i o Pt I h31 h32 h40 h45 h50 ho ⟨hx1, hx2, harr⟩
    have lz : ((x :: l).length : ℤ) = l.length + 1 := by simp
    rw [lz] at h50 ho
    -- one iteration, up to the two increments
    have body : To P t 9 (mk pc R Pt M I cur) (fun st => ∃ Q I1,
        st = mk (pc + 11) R Q M I1 cur ∧ Fr Pt Q ∧ (∀ r, r < 60 → Q r = Pt r) ∧
        I1 o = (normZ x).1 ∧ I1 (o + 1) = (normZ x).2 ∧
        (∀ z, z ≠ o → z ≠ o + 1 → I1 z = I z)) := by
      refine i_pjle_f (hP 0 (by simp [normB])) (by rw [h50, h40]; omega) ?_
      refine i_iload (hP 1 (by simp [normB])) ?_
      refine i_padd (hP 2 (by simp [normB])) ?_
      refine i_iload (hP 3 (by simp [normB])) ?_
      refine i_padd (hP 4 (by simp [normB])) ?_
      generalize hQ : Function.update (Function.update (Function.update
        (Function.update Pt 60 (I (Pt 40))) 62 _) 61 _) 63 _ = Q
      have FQ : Fr Pt Q := by
        rw [← hQ]
        exact ((((Fr.refl _).upd _ (by decide)).upd _ (by decide)).upd _ (by decide)).upd _
          (by decide)
      have low : ∀ r, r < 60 → Q r = Pt r := by
        intro r hr
        rw [← hQ, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      have q60 : Q 60 = x.1 := by
        rw [← hQ]; simp [Function.update_apply, h40, hx1]
      have q61 : Q 61 = x.2 := by
        rw [← hQ]; simp [Function.update_apply, h40, h31, hx2]
      have q63 : Q 63 = o + 1 := by
        rw [← hQ]; simp [Function.update_apply, h45, h31]
      have q45 : Q 45 = o := (low 45 (by omega)).trans h45
      have ne : o ≠ o + 1 := by omega
      by_cases c : x.1 ≤ x.2
      · refine i_pjle_t (hP 5 (by simp [normB])) (by rw [q60, q61]; exact c) ?_
        refine i_istore (hP 9 (by simp [normB])) ?_
        refine i_istore (hP 10 (by simp [normB])) (To.done ?_)
        refine ⟨Q, _, rfl, FQ, low, ?_, ?_, ?_⟩
        · simp [Function.update_apply, q45, q63, ne, q60, normZ, min_eq_left c]
        · simp [Function.update_apply, q63, q61, normZ, max_eq_right c]
        · intro z h1 h2; simp [Function.update_apply, q45, q63, h1, h2]
      · refine To.mono (k := 0 + 1 + 1 + 1 + 1) ?_ (by omega)
        have c' : x.2 ≤ x.1 := by omega
        refine i_pjle_f (hP 5 (by simp [normB])) (by rw [q60, q61]; exact c) ?_
        refine i_istore (hP 6 (by simp [normB])) ?_
        refine i_istore (hP 7 (by simp [normB])) ?_
        refine i_pjle_t (hP 8 (by simp [normB])) le_rfl (To.done ?_)
        refine ⟨Q, _, rfl, FQ, low, ?_, ?_, ?_⟩
        · simp [Function.update_apply, q45, q63, ne, q61, normZ, min_eq_right c']
        · simp [Function.update_apply, q63, q60, normZ, max_eq_left c']
        · intro z h1 h2; simp [Function.update_apply, q45, q63, h1, h2]
    refine body.trans (k2 := (14 * l.length + 1) + 1 + 1 + 1) (fun st h => ?_)
      (by rw [List.length_cons]; omega)
    obtain ⟨Q, I1, rfl, FQ, low, o1, o2, keep⟩ := h
    refine i_padd (hP 11 (by simp [normB])) ?_
    refine i_padd (hP 12 (by simp [normB])) ?_
    refine i_pjle_t (hP 13 (by simp [normB])) le_rfl ?_
    generalize hQ2 : Function.update (Function.update Q 40 (Q 40 + Q 32)) 45
      (Function.update Q 40 (Q 40 + Q 32) 45 + Function.update Q 40 (Q 40 + Q 32) 32) = Q2
    have F2 : Fr Q Q2 := by
      rw [← hQ2]; exact ((Fr.refl _).upd _ (by decide)).upd _ (by decide)
    have low2 : ∀ r, r ≠ 40 → r ≠ 45 → r < 60 → Q2 r = Pt r := by
      intro r a b c
      rw [← hQ2, Function.update_of_ne b, Function.update_of_ne a, low r c]
    have w40 : Q2 40 = i + 2 := by
      rw [← hQ2]; simp [Function.update_apply, low 40, low 32, h40, h32]
    have w45 : Q2 45 = o + 2 := by
      rw [← hQ2]; simp [Function.update_apply, low 45, low 32, h45, h32]
    have harr1 : Arr I1 (i + 2) l :=
      Arr_congr _ _ (fun z _ h2 => keep z (by omega) (by omega)) harr
    refine (ih (i + 2) (o + 2) Q2 I1
      (by rw [low2 31 (by omega) (by omega) (by omega)]; exact h31)
      (by rw [low2 32 (by omega) (by omega) (by omega)]; exact h32) w40 w45
      (by rw [low2 50 (by omega) (by omega) (by omega), h50]; ring) (by omega) harr1).trans
      (k2 := 0) (fun st h => To.done ?_) (by omega)
    obtain ⟨Q3, I3, rfl, F3, k3, a3, keep3⟩ := h
    refine ⟨Q3, I3, rfl, FQ.trans (F2.trans F3), fun r hr => ?_, ⟨?_, ?_, a3⟩, fun z hz => ?_⟩
    · rw [k3 r hr, low2 r (by omega) (by omega) (by omega)]
    · rw [keep3 o (by omega)]; exact o1
    · rw [keep3 (o + 1) (by omega)]; exact o2
    · rw [keep3 z (by omega), keep z (by omega) (by omega)]

/-! ### Copying cells -/

lemma copy_spec (hP : At P pc (copyB pc)) (n : ℕ) :
    ∀ (i o : ℤ) (Pt : ℕ → ℤ) (I : ℤ → ℤ), Pt 31 = 1 → Pt 40 = i → Pt 45 = o →
      Pt 50 = o + n → o + n ≤ i →
      To P t (6 * n + 1) (mk pc R Pt M I cur) (fun st => ∃ Pt' I',
        st = mk (pc + 6) R Pt' M I' cur ∧ Fr Pt Pt' ∧
        (∀ k : ℤ, 0 ≤ k → k < n → I' (o + k) = I (i + k)) ∧
        (∀ z, z < o ∨ o + n ≤ z → I' z = I z)) := by
  induction n with
  | zero =>
    intro i o Pt I h31 h40 h45 h50 hio
    refine i_pjle_t (k := 0) (hP 0 (by simp [copyB])) (by rw [h50, h45]; simp) (To.done ?_)
    exact ⟨Pt, I, rfl, Fr.refl _, fun k h1 h2 => by omega, fun _ _ => rfl⟩
  | succ n ih =>
    intro i o Pt I h31 h40 h45 h50 hio
    push_cast at h50 hio
    refine To.mono (k := (6 * n + 1) + 1 + 1 + 1 + 1 + 1 + 1) ?_ (by omega)
    refine i_pjle_f (hP 0 (by simp [copyB])) (by rw [h50, h45]; omega) ?_
    refine i_iload (hP 1 (by simp [copyB])) ?_
    refine i_istore (hP 2 (by simp [copyB])) ?_
    refine i_padd (hP 3 (by simp [copyB])) ?_
    refine i_padd (hP 4 (by simp [copyB])) ?_
    refine i_pjle_t (hP 5 (by simp [copyB])) le_rfl ?_
    have e1 : Function.update Pt 60 (I (Pt 40)) 45 = o := by simp [Function.update_apply, h45]
    have e2 : Function.update Pt 60 (I (Pt 40)) 60 = I i := by simp [h40]
    rw [e1, e2]
    generalize hQ : Function.update (Function.update (Function.update Pt 60 (I (Pt 40))) 40 _)
      45 _ = Q
    have FQ : Fr Pt Q := by
      rw [← hQ]
      exact (((Fr.refl _).upd _ (by decide)).upd _ (by decide)).upd _ (by decide)
    have low : ∀ r, r ≠ 40 → r ≠ 45 → r ≠ 60 → Q r = Pt r := by
      intro r a b c
      rw [← hQ, Function.update_of_ne b, Function.update_of_ne a, Function.update_of_ne c]
    have w40 : Q 40 = i + 1 := by rw [← hQ]; simp [Function.update_apply, h40, h31]
    have w45 : Q 45 = o + 1 := by rw [← hQ]; simp [Function.update_apply, h45, h31]
    refine (ih (i + 1) (o + 1) Q (Function.update I o (I i))
      (by rw [low 31 (by omega) (by omega) (by omega)]; exact h31) w40 w45
      (by rw [low 50 (by omega) (by omega) (by omega), h50]; ring) (by omega)).trans
      (k2 := 0) (fun st h => To.done ?_) (by omega)
    obtain ⟨Q3, I3, rfl, F3, a3, keep3⟩ := h
    refine ⟨Q3, I3, rfl, FQ.trans F3, fun k h1 h2 => ?_, fun z hz => ?_⟩
    · by_cases hk : k = 0
      · subst hk
        rw [add_zero, add_zero, keep3 o (Or.inl (by omega)), Function.update_self]
      · have := a3 (k - 1) (by omega) (by push_cast at h2; omega)
        rw [show o + 1 + (k - 1) = o + k by ring, show i + 1 + (k - 1) = i + k by ring] at this
        rw [this, Function.update_of_ne (by omega)]
    · push_cast at hz
      rw [keep3 z (by omega), Function.update_of_ne (by omega)]

/-! ### Resetting registers -/

lemma reset_spec (rs : List ℕ) : ∀ (pc : ℕ) (Pt : ℕ → ℤ), At P pc (resetB rs) →
    To P t rs.length (mk pc R Pt M I cur) (fun st => ∃ Pt',
      st = mk (pc + rs.length) R Pt' M I cur ∧ ∀ r, Pt' r = if r ∈ rs then 0 else Pt r) := by
  induction rs with
  | nil => intro pc Pt _; exact To.done ⟨Pt, rfl, fun r => by simp⟩
  | cons a rs ih =>
    intro pc Pt hP
    have h1 : At P (pc + 1) (resetB rs) :=
      At.right (a := [c_ (.pset a 0)]) (b := resetB rs) hP rfl
    refine i_pset (hP 0 (by simp [resetB])) ?_
    refine (ih (pc + 1) _ h1).trans (k2 := 0) (fun st h => To.done ?_) (by omega)
    obtain ⟨Q, rfl, hQ⟩ := h
    refine ⟨Q, by rw [List.length_cons, Nat.add_assoc, Nat.add_comm 1], fun r => ?_⟩
    rw [hQ]
    by_cases h : r ∈ rs
    · simp [h]
    · by_cases h' : r = a
      · subst h'; simp [h]
      · simp [h, h']

/-! ### The preprocessing -/

lemma pre_spec (hP : At P 0 preB) (n : ℕ) (l : List (ℤ × ℤ)) (I : ℤ → ℤ) (h2 : I 2 = n)
    (h3 : I 3 = l.length) (harr : Arr I (4 + n) l) :
    To P t (41 + 26 * l.length + 47 * l.length * Nat.clog 2 l.length)
      (mk 0 (fun _ => 0) (fun _ => 0) M I 0)
      (fun st => ∃ I' L, st = mk 109 (fun _ => 0) (fun _ => 0) M I' 0 ∧
        L.Perm (l.map normZ) ∧ Srt L ∧ Arr I' (4 + n) L ∧
        (∀ z : ℤ, z < 4 + n ∨ z = 4 + n + 2 * l.length → I' z = I z)) := by
  have pH : At P 0 head := At.left hP
  have r1 := At.right (pc' := 12) hP rfl
  have pN : At P 12 (normB 12) := At.left r1
  have r2 := At.right (pc' := 26) r1 rfl
  have pW : At P 26 [c_ (.pset 35 2)] := At.left r2
  have r3 := At.right (pc' := 27) r2 rfl
  have pS : At P 27 (sortB 27) := At.left r3
  have r4 := At.right (pc' := 79) r3 rfl
  have pM : At P 79 [c_ (.pcopy 40 33), c_ (.pcopy 45 51)] := At.left r4
  have r5 := At.right (pc' := 81) r4 rfl
  have pC : At P 81 (copyB 81) := At.left r5
  have pR : At P 87 (resetB used) := At.right (pc' := 87) r5 rfl
  set m := l.length with hm
  set B : ℤ := 4 + n + 2 * m with hB
  have start : To P t 12 (mk 0 (fun _ => 0) (fun _ => 0) M I 0) (fun st => ∃ Q,
      st = mk 12 (fun _ => 0) Q M I 0 ∧ (∀ r, r ∉ used → Q r = 0) ∧ Q 31 = 1 ∧ Q 32 = 2 ∧
      Q 33 = B + 1 ∧ Q 34 = 2 * m ∧ Q 40 = 4 + n ∧ Q 45 = B + 1 ∧ Q 50 = B ∧
      Q 51 = 4 + n) := by
    refine i_pset (pH 0 (by simp [head])) ?_
    refine i_pset (pH 1 (by simp [head])) ?_
    refine i_iload (pH 2 (by simp [head])) ?_
    refine i_pset (pH 3 (by simp [head])) ?_
    refine i_iload (pH 4 (by simp [head])) ?_
    refine i_padd (pH 5 (by simp [head])) ?_
    refine i_pset (pH 6 (by simp [head])) ?_
    refine i_padd (pH 7 (by simp [head])) ?_
    refine i_pcopy (pH 8 (by simp [head])) ?_
    refine i_padd (pH 9 (by simp [head])) ?_
    refine i_padd (pH 10 (by simp [head])) ?_
    refine i_pcopy (pH 11 (by simp [head])) (To.done ?_)
    refine ⟨_, rfl, fun r hr => ?_, ?_⟩
    · simp only [used, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [Function.update_apply, hr, if_false]
    · have e : (m : ℤ) + m = 2 * m := by ring
      have e' : (4 : ℤ) + n + 2 * m = B := hB.symm
      simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, h2, h3, e, e',
        and_self]
  refine start.trans (k2 := (14 * m + 1) + ((47 * m * Nat.clog 2 m + 1) + (6 * (2 * m) + 1 + 2 +
    22) + 1)) (fun st h => ?_) (by omega)
  obtain ⟨Q, rfl, z0, q31, q32, q33, q34, q40, q45, q50, q51⟩ := h
  refine (norm_spec pN l (4 + n) (B + 1) Q I q31 q32 q40 q45 q50 (by omega) harr).trans
    (k2 := (47 * m * Nat.clog 2 m + 1) + (6 * (2 * m) + 1 + 2 + 22) + 1) (fun st h => ?_) le_rfl
  obtain ⟨Q1, I1, rfl, F1, k1, a1, keep1⟩ := h
  refine i_pset (pW 0 (by simp)) ?_
  have low2 : ∀ r, r ≠ 35 → r < 40 ∨ (46 ≤ r ∧ r < 60) → Function.update Q1 35 2 r = Q r := by
    intro r a b; rw [Function.update_of_ne a, k1 r b]
  have ml : (l.map normZ).length = m := by rw [List.length_map]
  have hs := sort_spec (t := t) (cur := 0) (R := fun _ => 0) (M := M)
    (Pt := Function.update Q1 35 2) (I := I1) pS (B + 1) (l.map normZ)
    (by rw [low2 31 (by omega) (by omega)]; exact q31)
    (by rw [low2 32 (by omega) (by omega)]; exact q32)
    (by rw [low2 33 (by omega) (by omega)]; exact q33)
    (by rw [low2 34 (by omega) (by omega), ml]; exact q34) (by rw [Function.update_self]) a1
  rw [ml] at hs
  refine hs.trans (k2 := 6 * (2 * m) + 1 + 2 + 22) (fun st h => ?_) le_rfl
  obtain ⟨Q2, I2, L, rfl, F2, k2, hS, perm, srt, aL, keep2⟩ := h
  have Lm : L.length = m := by rw [perm.length_eq, ml]
  refine To.mono (k := ((6 * (2 * m) + 1) + 22) + 1 + 1) ?_ (by omega)
  refine i_pcopy (pM 0 (by simp)) ?_
  refine i_pcopy (pM 1 (by simp)) ?_
  have e51 : Function.update Q2 40 (Q2 33) 51 = 4 + (n : ℤ) := by
    rw [Function.update_of_ne (by omega), k2 51 (by omega), low2 51 (by omega) (by omega)]
    exact q51
  rw [e51]
  generalize hQ3 : Function.update (Function.update Q2 40 (Q2 33)) 45 (4 + (n : ℤ)) = Q3
  have F3 : Fr Q2 Q3 := by
    rw [← hQ3]; exact ((Fr.refl _).upd _ (by decide)).upd _ (by decide)
  have low3 : ∀ r, r ≠ 40 → r ≠ 45 → Q3 r = Q2 r := by
    intro r a b; rw [← hQ3, Function.update_of_ne b, Function.update_of_ne a]
  have w40 : Q3 40 = Q2 33 := by rw [← hQ3]; simp [Function.update_apply]
  have w45 : Q3 45 = 4 + (n : ℤ) := by rw [← hQ3]; simp
  have w31 : Q3 31 = 1 := by
    rw [low3 31 (by omega) (by omega), k2 31 (by omega), low2 31 (by omega) (by omega)]
    exact q31
  have w50 : Q3 50 = 4 + (n : ℤ) + ((2 * m : ℕ) : ℤ) := by
    rw [low3 50 (by omega) (by omega), k2 50 (by omega), low2 50 (by omega) (by omega), q50, hB]
    push_cast; ring
  refine (copy_spec pC (2 * m) (Q2 33) (4 + n) Q3 I2 w31 w40 w45 w50
    (by push_cast; omega)).trans (k2 := 22) (fun st h => ?_) le_rfl
  obtain ⟨Q4, I4, rfl, F4, a4, keep4⟩ := h
  have hR := reset_spec (t := t) (cur := 0) (R := fun _ => 0) (M := M) (I := I4) used 87 Q4 pR
  refine hR.trans (k2 := 0) (fun st h => To.done ?_) (by decide)
  obtain ⟨Q5, rfl, h5⟩ := h
  have z5 : Q5 = fun _ => 0 := by
    funext r
    rw [h5]
    by_cases hr : r ∈ used
    · rw [if_pos hr]
    rw [if_neg hr]
    have F : Fr Q Q4 :=
      F1.trans ((Fr.upd (Fr.refl _) _ (by decide)).trans (F2.trans (F3.trans F4)))
    rw [F r hr, z0 r hr]
  refine ⟨I4, L, by rw [z5]; rfl, perm, srt, ?_, fun z hz => ?_⟩
  · refine Arr_of_get _ _ _ (fun j hj => ?_)
    have g := Arr_get _ _ _ aL j hj
    have c1 := a4 (2 * j) (by omega) (by push_cast; omega)
    have c2 := a4 (2 * j + 1) (by omega) (by push_cast; omega)
    rw [← add_assoc, ← add_assoc] at c2
    exact ⟨c1.trans g.1, c2.trans g.2⟩
  · have hz' : z < 4 + (n : ℤ) ∨ 4 + (n : ℤ) + ((2 * m : ℕ) : ℤ) ≤ z := by
      push_cast; omega
    rw [keep4 z hz', keep2 z (by omega), keep1 z (by omega)]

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

theorem solution : type_of% @NodeStableProj.ReleaseProgG.pre_spec := @NodeStableProj.ReleaseProgG.pre_spec
