-- Prove2me | solution 1 for DynApproxIdx.Main.static_errata_descriptor_edits
-- status  : ACCEPTED   (prove)
-- author  : @pcharalampo
-- created : 2026-12-18T09:31:40.472126+00:00
-- url     : https://prove2.me/submissions/3f1cca30-7751-4f93-9003-2fc79c33d4dc

import Definitions.hex_40.hex_7c.Def_DynApproxIdx_Main_StaticCorrectionDescriptors
set_option autoImplicit false
namespace DynApproxIdx.Main.ErrataCosts

theorem Seg.word_cut (src : ℕ → List ℕ) (s : Seg) (d : ℕ) (h : d < s.len src) :
    (s.cut d).word src = (s.word src).take d := by
  cases s with
  | span g o l =>
    simp only [Seg.len, Seg.word, Seg.cut, List.length_take, List.length_drop] at h ⊢
    rw [List.take_take]
    congr 1
    omega
  | lit a =>
    simp only [Seg.len, Seg.word, List.length_singleton] at h
    have : d = 0 := by omega
    subst this
    simp [Seg.cut, Seg.word]

theorem Seg.word_rest (src : ℕ → List ℕ) (s : Seg) (d : ℕ) (h : d < s.len src) :
    (s.rest d).word src = (s.word src).drop d := by
  cases s with
  | span g o l =>
    simp only [Seg.len, Seg.word, Seg.rest, List.length_take, List.length_drop] at h ⊢
    rw [List.drop_take, List.drop_drop]
    all_goals (first | rfl | (congr 2; omega) | simp [Nat.add_comm])
  | lit a =>
    simp only [Seg.len, Seg.word, List.length_singleton] at h
    have : d = 0 := by omega
    subst this
    simp [Seg.rest, Seg.word]

theorem Desc.word_take (src : ℕ → List ℕ) (D : Desc) :
    ∀ d, (D.take src d).word src = (D.word src).take d := by
  induction D with
  | nil => intro d; simp [Desc.take, Desc.word]
  | cons s D ih =>
    intro d
    by_cases h0 : d = 0
    · subst h0; simp [Desc.take, Desc.word]
    · by_cases hl : d < s.len src
      · have h1 : (Desc.take src d (s :: D)) = [s.cut d] := by simp [Desc.take, h0, hl]
        rw [h1]
        simp only [Desc.word, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [Seg.word_cut src s d hl]
        have : d ≤ (s.word src).length := le_of_lt hl
        rw [List.take_append_of_le_length this]
      · have h1 : (Desc.take src d (s :: D)) = s :: Desc.take src (d - s.len src) D := by
          simp [Desc.take, h0, hl]
        rw [h1]
        have h2 := ih (d - s.len src)
        simp only [Desc.word, List.flatMap_cons] at h2 ⊢
        have hle : (s.word src).length ≤ d := by
          have := hl; simp only [Seg.len] at this; omega
        rw [h2, List.take_append, List.take_of_length_le hle]
        all_goals (first | rfl | simp [Seg.len])

theorem Desc.word_drop (src : ℕ → List ℕ) (D : Desc) :
    ∀ d, (D.drop src d).word src = (D.word src).drop d := by
  induction D with
  | nil => intro d; simp [Desc.drop, Desc.word]
  | cons s D ih =>
    intro d
    by_cases h0 : d = 0
    · subst h0; simp [Desc.drop]
    · by_cases hl : d < s.len src
      · have h1 : (Desc.drop src d (s :: D)) = s.rest d :: D := by simp [Desc.drop, h0, hl]
        rw [h1]
        simp only [Desc.word, List.flatMap_cons]
        rw [Seg.word_rest src s d hl, List.drop_append_of_le_length (le_of_lt hl)]
      · have h1 : (Desc.drop src d (s :: D)) = Desc.drop src (d - s.len src) D := by
          simp [Desc.drop, h0, hl]
        rw [h1, ih]
        simp only [Desc.word, List.flatMap_cons]
        have hle : (s.word src).length ≤ d := by
          have := hl; simp only [Seg.len] at this; omega
        rw [List.drop_append, List.drop_eq_nil_of_le hle, List.nil_append]
        rfl

theorem Desc.size_drop_le (src : ℕ → List ℕ) (D : Desc) :
    ∀ d, (D.drop src d).length ≤ D.length := by
  induction D with
  | nil => intro d; simp [Desc.drop]
  | cons s D ih =>
    intro d
    by_cases h0 : d = 0
    · subst h0; simp [Desc.drop]
    · by_cases hl : d < s.len src
      · simp [Desc.drop, h0, hl]
      · simp only [Desc.drop, h0, hl, if_false, List.length_cons]
        have := ih (d - s.len src)
        omega

theorem Desc.size_gap (src : ℕ → List ℕ) (D : Desc) :
    ∀ d e, (D.take src d).length + (D.drop src (d+e)).length ≤ D.length + 1 := by
  induction D with
  | nil => intro d e; simp [Desc.take, Desc.drop]
  | cons s D ih =>
    intro d e
    by_cases h0 : d = 0
    · subst h0
      have := Desc.size_drop_le src (s :: D) (0+e)
      simp only [Desc.take, if_true, List.length_nil, List.length_cons] at this ⊢
      omega
    · by_cases hl : d < s.len src
      · by_cases he : d + e < s.len src
        · have h0' : d + e ≠ 0 := by omega
          simp only [Desc.take, Desc.drop, h0, hl, h0', he, if_false, if_true,
            List.length_cons, List.length_nil, List.length_singleton]
          omega
        · have h0' : d + e ≠ 0 := by omega
          have := Desc.size_drop_le src D (d + e - s.len src)
          simp only [Desc.take, Desc.drop, h0, hl, h0', he, if_false, if_true,
            List.length_cons, List.length_nil, List.length_singleton] at this ⊢
          omega
      · have h0' : d + e ≠ 0 := by omega
        have he : ¬ d + e < s.len src := by omega
        have h2 := ih (d - s.len src) e
        have h3 : d + e - s.len src = (d - s.len src) + e := by omega
        simp only [Desc.take, Desc.drop, h0, hl, h0', he, if_false, List.length_cons]
        rw [h3]
        omega

theorem Desc.size_split (src : ℕ → List ℕ) (D : Desc) (d : ℕ) :
    (D.take src d).length + (D.drop src d).length ≤ D.length + 1 := by
  simpa using Desc.size_gap src D d 0

theorem Desc.word_insertAt (src : ℕ → List ℕ) (D : Desc) (d b : ℕ) :
    (D.insertAt src d b).word src = (D.word src).take d ++ b :: (D.word src).drop d := by
  simp only [Desc.insertAt, Desc.word, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, Seg.word] at *
  have h1 := Desc.word_take src D d
  have h2 := Desc.word_drop src D d
  simp only [Desc.word] at h1 h2
  rw [h1, h2]
  simp

theorem Desc.word_deleteAt (src : ℕ → List ℕ) (D : Desc) (d : ℕ) :
    (D.deleteAt src d).word src = (D.word src).take d ++ (D.word src).drop (d+1) := by
  simp only [Desc.deleteAt, Desc.word, List.flatMap_append] at *
  have h1 := Desc.word_take src D d
  have h2 := Desc.word_drop src D (d+1)
  simp only [Desc.word] at h1 h2
  rw [h1, h2]

theorem Desc.word_substAt (src : ℕ → List ℕ) (D : Desc) (d b : ℕ) :
    (D.substAt src d b).word src = (D.word src).take d ++ b :: (D.word src).drop (d+1) := by
  simp only [Desc.substAt, Desc.word, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, Seg.word] at *
  have h1 := Desc.word_take src D d
  have h2 := Desc.word_drop src D (d+1)
  simp only [Desc.word] at h1 h2
  rw [h1, h2]
  simp

theorem Desc.size_insertAt (src : ℕ → List ℕ) (D : Desc) (d b : ℕ) :
    (D.insertAt src d b).length ≤ D.length + 2 := by
  have := Desc.size_split src D d
  simp only [Desc.insertAt, List.length_append, List.length_cons, List.length_nil]
  omega

theorem Desc.size_deleteAt (src : ℕ → List ℕ) (D : Desc) (d : ℕ) :
    (D.deleteAt src d).length ≤ D.length + 1 := by
  have := Desc.size_gap src D d 1
  simp only [Desc.deleteAt, List.length_append]
  omega

theorem Desc.size_substAt (src : ℕ → List ℕ) (D : Desc) (d b : ℕ) :
    (D.substAt src d b).length ≤ D.length + 2 := by
  have := Desc.size_gap src D d 1
  simp only [Desc.substAt, List.length_append, List.length_cons, List.length_nil]
  omega

theorem Desc.size_iter (n j : ℕ) (D : Desc) (hD : D.length ≤ n)
    (f : Desc → Desc) (hf : ∀ E : Desc, (f E).length ≤ E.length + 2) :
    ((f^[j]) D).length ≤ n + 2*j := by
  induction j generalizing D n with
  | zero => simpa using hD
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    have h1 := hf D
    have := ih (n+2) (f D) (by omega)
    omega

end DynApproxIdx.Main.ErrataCosts

open DynApproxIdx.Main.ErrataCosts
theorem solution :
  ∀ (src : ℕ → List ℕ) (D : Desc) (d b : ℕ),
    (D.insertAt src d b).word src = (D.word src).take d ++ b :: (D.word src).drop d ∧
    (D.deleteAt src d).word src = (D.word src).take d ++ (D.word src).drop (d+1) ∧
    (D.substAt src d b).word src = (D.word src).take d ++ b :: (D.word src).drop (d+1) ∧
    (D.insertAt src d b).length ≤ D.length + 2 ∧
    (D.deleteAt src d).length ≤ D.length + 1 ∧
    (D.substAt src d b).length ≤ D.length + 2 := by
  intro src D d b
  exact ⟨Desc.word_insertAt src D d b, Desc.word_deleteAt src D d,
    Desc.word_substAt src D d b, Desc.size_insertAt src D d b,
    Desc.size_deleteAt src D d, Desc.size_substAt src D d b⟩
