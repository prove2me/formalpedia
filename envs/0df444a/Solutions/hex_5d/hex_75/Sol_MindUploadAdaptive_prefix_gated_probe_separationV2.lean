-- Prove2me | solution 1 for MindUploadAdaptive.prefix_gated_probe_separationV2
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-09T07:25:41.860439+00:00
-- url     : https://prove2.me/submissions/2b0193dd-d584-4059-8c14-b6ecaf7a0f43

import Definitions.hex_2b.hex_bd.Def_MindUploadAdaptive_prefixGatedProbeDecode
import Mathlib.Data.Set.Basic
import Mathlib.Data.List.Basic

lemma decode_probe : ∀ (d : ℕ) (xs : List Bool), xs.length = d → MindUploadAdaptive.decode d (MindUploadAdaptive.probe xs) = xs := by
  intro d
  induction d with
  | zero =>
    intro xs hlen
    have : xs = [] := List.length_eq_zero_iff.mp hlen
    subst this
    simp [MindUploadAdaptive.decode]
  | succ n ih =>
    intro xs hlen
    cases xs with
    | nil => simp at hlen
    | cons b xs' =>
      have hlen' : xs'.length = n := by
        simp at hlen
        exact hlen
      simp only [MindUploadAdaptive.decode, MindUploadAdaptive.probe]
      exact congrArg (b :: ·) (ih xs' hlen')

lemma probe_replicate_false : ∀ (n : ℕ) (q : List Bool),
    MindUploadAdaptive.probe (List.replicate n false) q = false := by
  intro n
  induction n with
  | zero => intro q; simp [MindUploadAdaptive.probe]
  | succ n ih =>
    intro q
    have hr : List.replicate (n + 1) false = false :: List.replicate n false := rfl
    rw [hr]
    cases q with
    | nil => simp [MindUploadAdaptive.probe]
    | cons a q' =>
      by_cases h : false = a
      · subst h; simp [MindUploadAdaptive.probe, ih]
      · simp [MindUploadAdaptive.probe, h]

lemma probe_append_ne (pad : List Bool) (hpad : ∀ r : List Bool, MindUploadAdaptive.probe pad r = false) :
    ∀ (p q : List Bool), q ≠ p →
      MindUploadAdaptive.probe (p ++ true :: pad) q = MindUploadAdaptive.probe (p ++ false :: pad) q := by
  intro p
  induction p with
  | nil =>
    intro q hq
    cases q with
    | nil => exact absurd rfl hq
    | cons a q' =>
      by_cases h : true = a <;> simp [MindUploadAdaptive.probe, h, hpad]
  | cons b p ih =>
    intro q hq
    cases q with
    | nil => simp [MindUploadAdaptive.probe]
    | cons a q' =>
      by_cases hab : b = a
      · subst hab
        have hne : q' ≠ p := by
          intro h
          apply hq
          rw [h]
        simp [MindUploadAdaptive.probe, ih q' hne]
      · simp [MindUploadAdaptive.probe, hab]

lemma eq_of_probe_eq_small : ∀ (d : ℕ) (xs ys : List Bool), xs.length = d → ys.length = d →
    (∀ q : List Bool, q.length < d → MindUploadAdaptive.probe xs q = MindUploadAdaptive.probe ys q) → xs = ys := by
  intro d
  induction d with
  | zero =>
    intro xs ys hx hy _
    have hxs : xs = [] := List.length_eq_zero_iff.mp hx
    have hys : ys = [] := List.length_eq_zero_iff.mp hy
    rw [hxs, hys]
  | succ n ih =>
    intro xs ys hx hy h
    cases xs with
    | nil => simp at hx
    | cons b xs' =>
      cases ys with
      | nil => simp at hy
      | cons c ys' =>
        have hx' : xs'.length = n := by simp at hx; exact hx
        have hy' : ys'.length = n := by simp at hy; exact hy
        have h0 := h [] (by simp)
        simp [MindUploadAdaptive.probe] at h0
        subst h0
        have htail : ∀ q : List Bool, q.length < n → MindUploadAdaptive.probe xs' q = MindUploadAdaptive.probe ys' q := by
          intro q hq
          have hq' : (b :: q).length < n + 1 := by simp; omega
          have := h (b :: q) hq'
          simpa [MindUploadAdaptive.probe] using this
        rw [ih xs' ys' hx' hy' htail]

theorem solution (d : ℕ) :
    (∀ xs : List Bool, xs.length = d → MindUploadAdaptive.decode d (MindUploadAdaptive.probe xs) = xs) ∧
    (∀ S : Set (List Bool),
      (∀ xs ys : List Bool, xs.length = d → ys.length = d →
        (∀ q ∈ S, MindUploadAdaptive.probe xs q = MindUploadAdaptive.probe ys q) → xs = ys) ↔
      (∀ p : List Bool, p.length < d → p ∈ S)) := by
  constructor
  · intro xs hlen
    exact decode_probe d xs hlen
  · intro S
    constructor
    · intro Hdist p hp
      by_contra hpS
      set pad : List Bool := List.replicate (d - p.length - 1) false with hpad_def
      set xs : List Bool := p ++ true :: pad with hxs_def
      set ys : List Bool := p ++ false :: pad with hys_def
      have hlenx : xs.length = d := by
        simp [hxs_def, hpad_def]
        omega
      have hleny : ys.length = d := by
        simp [hys_def, hpad_def]
        omega
      have hxy : xs = ys := by
        apply Hdist xs ys hlenx hleny
        intro q hqS
        have hne : q ≠ p := by
          intro h
          subst h
          exact hpS hqS
        exact probe_append_ne pad (probe_replicate_false (d - p.length - 1)) p q hne
      have hdrop := congrArg (List.drop p.length) hxy
      simp [hxs_def, hys_def] at hdrop
    · intro Hall xs ys hx hy hEq
      apply eq_of_probe_eq_small d xs ys hx hy
      intro q hq
      exact hEq q (Hall q hq)

