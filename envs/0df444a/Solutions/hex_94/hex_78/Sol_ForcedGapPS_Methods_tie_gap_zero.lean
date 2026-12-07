-- Prove2me | solution 1 for ForcedGapPS.Methods.tie_gap_zero
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-07T15:20:17.589592+00:00
-- url     : https://prove2.me/submissions/fd62961a-80dc-4d10-9168-110f46926d96

import Mathlib
import Definitions.hex_44.hex_eb.Def_ForcedGapPS_Methods_DecodingProblem
import Definitions.hex_61.hex_61.Def_ForcedGapPS_Methods_ForcedGap

open Matrix

open ForcedGapPS.Methods in
theorem tg_part1 {M N K : ℕ} (dec : Decoder N K) (D : DecodingProblem M N K) (σ : Fin M → ZMod 2)
        (e e' : Fin N → ZMod 2)
        (he : e ∈ dec.found D σ) (he' : e' ∈ dec.found D σ) (hA : D.A *ᵥ e ≠ D.A *ᵥ e')
        (hp : D.prob e = D.prob e')
        (hmax : ∀ e'' ∈ dec.found D σ, D.prob e'' ≤ D.prob e) :
          dec.gap D σ = 0 := by
  classical
  have hc1 : D.A *ᵥ e ∈ dec.classes D σ := Finset.mem_image_of_mem _ he
  have hc2 : D.A *ᵥ e' ∈ dec.classes D σ := Finset.mem_image_of_mem _ he'
  have hle : ∀ l, dec.classLik D σ l ≤ ENNReal.ofReal (D.prob e) := by
    intro l; unfold Decoder.classLik
    exact Finset.sup_le fun x hx => ENNReal.ofReal_le_ofReal (hmax x (Finset.mem_filter.1 hx).1)
  have hl1 : dec.classLik D σ (D.A *ᵥ e) = ENNReal.ofReal (D.prob e) :=
    le_antisymm (hle _) (by
      unfold Decoder.classLik
      exact Finset.le_sup (f := fun x => ENNReal.ofReal (D.prob x)) (Finset.mem_filter.2 ⟨he, rfl⟩))
  have hl2 : dec.classLik D σ (D.A *ᵥ e') = ENNReal.ofReal (D.prob e) :=
    le_antisymm (hle _) (by
      unfold Decoder.classLik
      rw [hp]
      exact Finset.le_sup (f := fun x => ENNReal.ofReal (D.prob x)) (Finset.mem_filter.2 ⟨he', rfl⟩))
  have htop : dec.topLik D σ = ENNReal.ofReal (D.prob e) :=
    le_antisymm (Finset.sup_le fun l _ => hle l) (hl1 ▸ Finset.le_sup hc1)
  have hsec : dec.secondLik D σ = ENNReal.ofReal (D.prob e) := by
    apply le_antisymm
    · unfold Decoder.secondLik
      exact Finset.sup_le fun q _ => (min_le_left _ _).trans (hle _)
    · unfold Decoder.secondLik
      have hq : (D.A *ᵥ e, D.A *ᵥ e') ∈ ((dec.classes D σ) ×ˢ (dec.classes D σ)).filter
          (fun q => q.1 ≠ q.2) := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hc1, hc2⟩, hA⟩
      have := Finset.le_sup (f := fun q => min (dec.classLik D σ q.1) (dec.classLik D σ q.2)) hq
      simpa [hl1, hl2] using this
  have hne : dec.classes D σ ≠ ∅ := Finset.ne_empty_of_mem hc1
  have hcard : (dec.classes D σ).card ≠ 1 := by
    intro h
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h
    rw [ha] at hc1 hc2
    exact hA ((Finset.mem_singleton.1 hc1).trans (Finset.mem_singleton.1 hc2).symm)
  unfold Decoder.gap
  rw [if_neg hne, if_neg hcard]
  split_ifs with h0
  · rfl
  · rw [hsec, ← htop]
    have h1 : ENNReal.log (dec.topLik D σ) ≠ ⊤ := by
      rw [Ne, ENNReal.log_eq_top_iff, htop]; exact ENNReal.ofReal_ne_top
    have h2 : ENNReal.log (dec.topLik D σ) ≠ ⊥ := by
      rw [Ne, ENNReal.log_eq_bot_iff]; exact h0
    exact EReal.sub_self h1 h2

open ForcedGapPS.Methods in
theorem tg_key {M N K : ℕ} (D : DecodingProblem M N K) (i : Fin K) (e : Fin N → ZMod 2) :
    (D.modified i).H *ᵥ e = appendBit (D.H *ᵥ e) ((D.A *ᵥ e) i) := by
  funext r
  refine Fin.lastCases ?_ (fun r => ?_) r <;>
    simp [DecodingProblem.modified, appendBit, Matrix.mulVec, Matrix.of_apply]

open ForcedGapPS.Methods in
theorem solution :
    (∀ {M N K : ℕ} (dec : Decoder N K) (D : DecodingProblem M N K) (σ : Fin M → ZMod 2)
        (e e' : Fin N → ZMod 2),
        e ∈ dec.found D σ → e' ∈ dec.found D σ → D.A *ᵥ e ≠ D.A *ᵥ e' → D.prob e = D.prob e' →
        (∀ e'' ∈ dec.found D σ, D.prob e'' ≤ D.prob e) →
          dec.gap D σ = 0) ∧
    (∃ (M N K : ℕ) (dec : Decoder N K) (D : DecodingProblem M N K) (σ : Fin M → ZMod 2)
        (e0 e e' : Fin N → ZMod 2),
        dec.baseline D σ = some e0 ∧ e ∈ dec.found D σ ∧ e' ∈ dec.found D σ ∧
        D.A *ᵥ e ≠ D.A *ᵥ e' ∧ D.prob e = D.prob e' ∧ 0 < D.prob e ∧
        dec.gap D σ = 0) := by
  refine ⟨fun dec D σ e e' h1 h2 h3 h4 h5 => tg_part1 dec D σ e e' h1 h2 h3 h4 h5, ?_⟩
  let a : Fin 2 → ZMod 2 := ![1, 0]
  let b : Fin 2 → ZMod 2 := ![0, 1]
  let D : DecodingProblem 0 2 1 :=
    { H := 0, A := !![1, 0], p := fun _ => 1 / 4,
      p_nonneg := fun _ => by norm_num, p_lt_half := fun _ => by norm_num }
  let dec : Decoder 2 1 :=
    { run := fun {m} D σ => if D.H *ᵥ a = σ then some a else if D.H *ᵥ b = σ then some b else none
      valid := by
        intro m D σ e h
        split_ifs at h with h1 h2
        · cases h; exact h1
        · cases h; exact h2 }
  let σ : Fin 0 → ZMod 2 := fun i => i.elim0
  have hAa : D.A *ᵥ a = ![1] := by
    funext i; fin_cases i; simp [D, a, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hAb : D.A *ᵥ b = ![0] := by
    funext i; fin_cases i; simp [D, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hbase : dec.baseline D σ = some a := by
    simp only [Decoder.baseline, dec]
    rw [if_pos (funext fun i => i.elim0)]
  have hforced : ∀ i, dec.forcedRun D σ a i = some b := by
    intro i
    fin_cases i
    simp only [Decoder.forcedRun, dec]
    rw [tg_key, tg_key, hAa, hAb]
    have hne : appendBit (D.H *ᵥ a) ((![1] : Fin 1 → ZMod 2) 0) ≠
        appendBit σ (1 + (![1] : Fin 1 → ZMod 2) 0) := by
      intro h
      have := congrFun h (Fin.last 0)
      simp [appendBit] at this
      revert this; decide
    have heq : appendBit (D.H *ᵥ b) ((![0] : Fin 1 → ZMod 2) 0) =
        appendBit σ (1 + (![1] : Fin 1 → ZMod 2) 0) := by
      funext r
      refine Fin.lastCases ?_ (fun r => r.elim0) r
      simp [appendBit]; decide
    simp only [Fin.zero_eta, Fin.isValue] at hne heq ⊢
    rw [if_neg hne, if_pos heq]
  have ha : a ∈ dec.found D σ := by
    unfold Decoder.found; rw [hbase]; exact Finset.mem_insert_self _ _
  have hb : b ∈ dec.found D σ := by
    unfold Decoder.found; rw [hbase]
    refine Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨0, Finset.mem_univ _, ?_⟩)
    rw [hforced]; simp
  have hv : (1 : ZMod 2).val = 1 := rfl
  have hpa : D.prob a = 3 / 16 := by
    simp [DecodingProblem.prob, D, a, Fin.prod_univ_two, hv]; norm_num
  have hpb : D.prob b = 3 / 16 := by
    simp [DecodingProblem.prob, D, b, Fin.prod_univ_two, hv]; norm_num
  have hA : D.A *ᵥ a ≠ D.A *ᵥ b := by
    rw [hAa, hAb]; intro h; have := congrFun h 0; simp at this
  have hmax : ∀ e'' ∈ dec.found D σ, D.prob e'' ≤ D.prob a := by
    intro e'' he''
    unfold Decoder.found at he''; rw [hbase] at he''
    rcases Finset.mem_insert.1 he'' with rfl | h
    · exact le_rfl
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 h
      rw [hforced] at hi
      simp at hi; rw [hi, hpa, hpb]
  refine ⟨0, 2, 1, dec, D, σ, a, a, b, hbase, ha, hb, hA, by rw [hpa, hpb], by rw [hpa]; norm_num,
    tg_part1 dec D σ a b ha hb hA (by rw [hpa, hpb]) hmax⟩
