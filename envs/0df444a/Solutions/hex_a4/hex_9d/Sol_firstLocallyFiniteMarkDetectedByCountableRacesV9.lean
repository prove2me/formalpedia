-- Prove2me | solution 1 for firstLocallyFiniteMarkDetectedByCountableRacesV9
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T11:52:13.303211+00:00
-- url     : https://prove2.me/submissions/b21b6fd8-ad6c-4683-a2f0-8d7712896946

import Definitions.hex_c2.hex_31.Def_SurvivalLaw
import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
open MeasureTheory Set Filter Function Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {E : Type} (S : Set (NNReal × E))
    (hf : ∀ t : NNReal, {a ∈ S | a.1 ≤ t}.Finite)
    (hi : ∀ a ∈ S, ∀ b ∈ S, a.1 = b.1 → a = b)
    (a : NNReal × E) (ha : a ∈ S) (hmin : ∀ b ∈ S, a.1 ≤ b.1)
    (v : Nat → NNReal) (hv : ∀ t : NNReal, ∀ l : WithTop NNReal, (t : WithTop NNReal) < l →
      ∃ k : Nat, t ≤ v k ∧ (v k : WithTop NNReal) < l) (B : Set E) :
    a.2 ∈ B ↔ ∃ k : Nat,
      (∃ b ∈ S, b.1 ≤ v k ∧ b.2 ∈ B) ∧
      ¬ (∃ b ∈ S, b.1 ≤ v k ∧ b.2 ∉ B) := by
  classical
  constructor
  · intro haB
    by_cases h : ∃ b ∈ S, b.2 ∉ B
    · obtain ⟨p,hp,hpB⟩ := h
      let W : Set (NNReal × E) := {b ∈ S | b.1 ≤ p.1 ∧ b.2 ∉ B}
      have hfW : W.Finite := (hf p.1).subset (fun b hb => ⟨hb.1,hb.2.1⟩)
      have hn : W.Nonempty := ⟨p,hp,le_rfl,hpB⟩
      have ex : ∃ x ∈ W, ∀ y ∈ W, x.1 ≤ y.1 := by
        have nW : hfW.toFinset.Nonempty := ⟨p,hfW.mem_toFinset.mpr ⟨hp,le_rfl,hpB⟩⟩
        simpa only [hfW.mem_toFinset] using hfW.toFinset.exists_min_image Prod.fst nW
      obtain ⟨c,hc,hl⟩ := ex
      have hlt : a.1 < c.1 := lt_of_le_of_ne (hmin c hc.1) (by
        intro he
        have e := hi a ha c hc.1 he
        exact hc.2.2 (e ▸ haB))
      obtain ⟨k,hak,hkc⟩ := hv a.1 (c.1 : WithTop NNReal) (WithTop.coe_lt_coe.mpr hlt)
      refine ⟨k,⟨a,ha,hak,haB⟩,?_⟩
      rintro ⟨b,hb,hbk,hbB⟩
      have hbc : b.1 < c.1 := hbk.trans_lt (WithTop.coe_lt_coe.mp hkc)
      exact (not_le_of_gt hbc) (hl b ⟨hb,hbc.le.trans hc.2.1,hbB⟩)
    · obtain ⟨k,hk,_⟩ := hv a.1 ⊤ (WithTop.coe_lt_top _)
      exact ⟨k,⟨a,ha,hk,haB⟩, fun ⟨b,hb,_,hB⟩ => h ⟨b,hb,hB⟩⟩
  · rintro ⟨k,⟨b,hb,hbtime,_⟩,hn⟩
    by_contra haB
    exact hn ⟨a,ha,(hmin b hb).trans hbtime,haB⟩
