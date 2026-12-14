-- Prove2me | solution 1 for InvMarketMaking.LOB.Supplement.theorem_5_1
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:47:39.132162+00:00
-- url     : https://prove2.me/submissions/f7f002e2-6f8b-4a62-ab19-f37f3918f2b7

import Mathlib
import Definitions.hex_ba.hex_e5.Def_InvMarketMaking_LOB_Supplement_twoBitMaker

open InvMarketMaking.LOB.Supplement

private def Admissible (b a : ℝ) : Prop := 0 ≤ b ∧ b < a ∧ a ≤ 1

private lemma afterHalt {b a : ℝ} (h : Admissible b a) (x y : Prop)
    [Decidable x] [Decidable y] :
    Admissible (if x then 0 else b) (if y then 1 else a) := by
  obtain ⟨hb, hba, ha⟩ := h
  split <;> split
  · exact ⟨le_rfl, zero_lt_one, le_rfl⟩
  · exact ⟨le_rfl, hb.trans_lt hba, ha⟩
  · exact ⟨hb, hba.trans_le ha, le_rfl⟩
  · exact ⟨hb, hba, ha⟩

private lemma call_valid (side : Bool) (n : ℕ) (u ψ hl p q : ℝ) (vs vb : ℕ → ℝ)
    (s : ℕ) (h : Admissible p q) :
    Admissible (callRun side n u ψ hl p q vs vb s).bid
      (callRun side n u ψ hl p q vs vb s).ask := by
  induction s with
  | zero => exact h
  | succ s ih =>
    rw [callRun]
    cases side <;> simp only [callStep, Bool.false_eq_true, ↓reduceIte] <;>
      exact afterHalt ih _ _

-- Active prices have partners, and every permitted pairing is admissible.
private def GoodBook (B A : Finset ℝ) (CB CA : ℝ → Finset ℝ) : Prop :=
  (∀ b ∈ B, 0 ≤ b ∧ (CB b).Nonempty ∧ ∀ a ∈ CB b, Admissible b a) ∧
  (∀ a ∈ A, a ≤ 1 ∧ (CA a).Nonempty ∧ ∀ b ∈ CA a, Admissible b a)

private lemma book_of_compat (β : TBBounds) (B A B' A' : Finset ℝ)
    (blo : ∀ b ∈ B, 0 ≤ b) (ahi : ∀ a ∈ A, a ≤ 1)
    (bkeep : ∀ b ∈ B', b ∈ B ∧ (compatB β B A b).Nonempty)
    (akeep : ∀ a ∈ A', a ∈ A ∧ (compatA β B A a).Nonempty) :
    GoodBook B' A' (compatB β B A) (compatA β B A) := by
  constructor
  · intro b hb
    obtain ⟨hb', hne⟩ := bkeep b hb
    refine ⟨blo b hb', hne, ?_⟩
    intro a ha
    obtain ⟨ha', _, hlt⟩ := Finset.mem_filter.mp ha
    exact ⟨blo b hb', hlt, ahi a ha'⟩
  · intro a ha
    obtain ⟨ha', hne⟩ := akeep a ha
    refine ⟨ahi a ha', hne, ?_⟩
    intro b hb
    obtain ⟨hb', _, hlt⟩ := Finset.mem_filter.mp hb
    exact ⟨blo b hb', hlt, ahi a ha'⟩

private def GoodState (st : TBState) : Prop :=
  GoodBook st.Bact st.Aact st.CB st.CA ∧ ∀ g, (st.post g).1 < (st.post g).2

private lemma init_valid (T : ℕ) (hT : 1 ≤ T) : GoodState (tbInit T) := by
  have hk : 0 < tbK T :=
    Nat.floor_pos.mpr (Real.one_le_rpow (by exact_mod_cast hT) (by norm_num))
  have hk' : 0 < (tbK T : ℝ) := by exact_mod_cast hk
  have hb : ∀ b ∈ tbBids T, 0 ≤ b ∧ b < 1 := by
    intro b h
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
    exact ⟨div_nonneg (Nat.cast_nonneg _) hk'.le,
      (div_lt_one hk').mpr (by exact_mod_cast Finset.mem_range.mp hi)⟩
  have ha : ∀ a ∈ tbAsks T, 0 < a ∧ a ≤ 1 := by
    intro a h
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hi
    exact ⟨div_pos (by exact_mod_cast (show 0 < i from hlo)) hk',
      (div_le_one hk').mpr (by exact_mod_cast hhi)⟩
  have h0 : 0 ∈ tbBids T :=
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hk, by simp⟩
  have h1 : 1 ∈ tbAsks T :=
    Finset.mem_image.mpr ⟨tbK T, Finset.mem_Icc.mpr ⟨hk, le_rfl⟩, div_self hk'.ne'⟩
  let β : TBBounds := ⟨fun _ => 1, fun _ => 0, fun _ => 1, fun _ => 0⟩
  have low : Jlowstar β (tbBids T) (tbAsks T) ≤ 0 := by
    unfold Jlowstar
    split
    · apply Finset.sup'_le
      intro p _
      simp [TBBounds.Jlow, β]
    · exact le_rfl
  have score : ∀ b a, b < a → Jlowstar β (tbBids T) (tbAsks T) ≤ β.Jup b a := by
    intro b a h
    apply low.trans
    simpa [TBBounds.Jup, β] using sub_nonneg.mpr h.le
  refine ⟨book_of_compat β (tbBids T) (tbAsks T) (tbBids T) (tbAsks T)
    (fun b h => (hb b h).1) (fun a h => (ha a h).2) ?_ ?_, fun _ => zero_lt_one⟩
  · intro b h
    have lt := (hb b h).2
    exact ⟨h, 1, Finset.mem_filter.mpr ⟨h1, score _ _ lt, lt⟩⟩
  · intro a h
    have lt := (ha a h).1
    exact ⟨h, 0, Finset.mem_filter.mpr ⟨h0, score _ _ lt, lt⟩⟩

private lemma scheduled_call (calls : List (Bool × ℝ)) {n clock g : ℕ}
    (hn : 0 < n) (hg : clock < g ∧ g ≤ clock + calls.length * n) :
    calls.getD ((g - clock - 1) / n) (true, 0) ∈ calls := by
  have hj : (g - clock - 1) / n < calls.length :=
    (Nat.div_lt_iff_lt_mul hn).mpr (by omega)
  rw [List.getD_eq_getElem _ _ hj]
  exact List.getElem_mem _

private lemma phase_valid (T : ℕ) (δ : ℝ) (sel : Finset ℝ → (ℝ → ℝ) → ℝ)
    (hsel : IsArgmaxRule sel) (vs vb : ℕ → ℝ) (ℓ : ℕ) (st : TBState)
    (h : GoodState st) : GoodState (phaseStep T δ sel vs vb ℓ st) := by
  unfold phaseStep
  split
  · exact h
  extract_lets n ψ calls partner hl off run newUp newLow bad phasePost len bnd' CB' CA' B' A'
  refine ⟨book_of_compat bnd' st.Bact st.Aact B' A'
    (fun b hb => (h.1.1 b hb).1) (fun a ha => (h.1.2 a ha).1)
    (fun _ hb => Finset.mem_filter.mp hb) (fun _ ha => Finset.mem_filter.mp ha), ?_⟩
  have runs : ∀ c ∈ calls, ∀ s, (run c s).bid < (run c s).ask := by
    intro c hc s
    refine (call_valid c.1 n (hl c + ψ) ψ (hl c) (if c.1 then c.2 else partner c)
      (if c.1 then partner c else c.2) (fun i => vs (off c + i))
      (fun i => vb (off c + i)) s ?_).2.1
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
      obtain ⟨_, hne, hpair⟩ := h.1.1 b ((Finset.mem_sort _).mp hb)
      exact hpair _ (hsel _ st.bnd.Sup hne).1
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
      obtain ⟨_, hne, hpair⟩ := h.1.2 a ((Finset.mem_sort _).mp ha)
      exact hpair _ (hsel _ st.bnd.Fup hne).1
  intro g
  let p := if st.clock < g ∧ g ≤ st.clock + len then phasePost g else st.post g
  change p.1 < p.2
  unfold p
  split
  · rename_i hg
    have hn : 0 < n := by unfold n tbBlock; positivity
    have hc := scheduled_call calls (clock := st.clock) (g := g) hn hg
    dsimp only [phasePost]
    split
    · exact zero_lt_one
    · exact runs _ hc _
  · exact h.2 g

theorem solution (T : ℕ) (hT : 1 ≤ T) (δ : ℝ) (hδ : δ ∈ Set.Ioo 0 1)
    (sel : Finset ℝ → (ℝ → ℝ) → ℝ) (hsel : IsArgmaxRule sel) (vs vb : ℕ → ℝ) :
    ∀ t ∈ Finset.Icc 1 T,
      (twoBitMaker T δ sel vs vb t).1 < (twoBitMaker T δ sel vs vb t).2 := by
  -- The compatibility filter enforces the spread for any confidence radius.
  clear hδ
  have hrun : ∀ ℓ, GoodState (tbRun T δ sel vs vb ℓ) := by
    intro ℓ
    induction ℓ with
    | zero => exact init_valid T hT
    | succ ℓ ih => exact phase_valid T δ sel hsel vs vb ℓ _ ih
  intro t _
  exact (hrun t).2 t
