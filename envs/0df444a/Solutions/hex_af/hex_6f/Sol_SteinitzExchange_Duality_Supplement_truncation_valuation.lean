-- Prove2me | solution 1 for SteinitzExchange.Duality.Supplement.truncation_valuation
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:25:08.735979+00:00
-- url     : https://prove2.me/submissions/cc31d582-d2fa-4c1b-939f-df36c7cf0b46

import Mathlib
import Definitions.hex_a7.hex_fc.Def_SteinitzExchange_Duality_Supplement_ValuatedMatroid
import Definitions.hex_a8.hex_3a.Def_SteinitzExchange_Duality_Supplement_MatroidTruncation

open SteinitzExchange
open SteinitzExchange.Duality
open SteinitzExchange.Duality.Supplement

/-- Murota 1996, p. 307, Theorem 7.5. Let `M = (E, ℬ)` be a matroid with valuation `ω` and
`k ≤ rank M`. Then `ω_k(X) = max{ω(B) | X ⊆ B ∈ ℬ}` is a valuation of the truncation
`M_k = (E, ℬ_k)`, `ℬ_k = {X ⊆ E | |X| = k, ∃ B : X ⊆ B ∈ ℬ}`. -/
theorem solution {E : Type*} [Fintype E] [DecidableEq E]
    (ℬ : Finset (Finset E)) (ω : Finset E → ℝ) (h : IsValuatedMatroid ℬ ω) (k : ℕ)
    (hk : k ≤ matroidRank ℬ) :
    IsValuatedMatroid (truncBases ℬ k) (truncValue ℬ ω) := by
      obtain ⟨⟨hne, hexch⟩, hMV⟩ := h
      -- all bases have the same cardinality
      have key0 : ∀ B ∈ ℬ, ∀ C ∈ ℬ, B \ C = ∅ → B.card = C.card := by
        intro B hB C hC h1
        have hBC : B ⊆ C := Finset.sdiff_eq_empty_iff_subset.mp h1
        have hCB : C ⊆ B := by
          intro y hy
          by_contra hyB
          obtain ⟨v, hv, -⟩ := hexch C hC B hB y (Finset.mem_sdiff.mpr ⟨hy, hyB⟩)
          rw [h1] at hv
          simp at hv
        rw [Finset.Subset.antisymm hBC hCB]
      have hcard : ∀ B ∈ ℬ, ∀ C ∈ ℬ, B.card = C.card := by
        have key : ∀ n : ℕ, ∀ B ∈ ℬ, ∀ C ∈ ℬ, (B \ C).card ≤ n → B.card = C.card := by
          intro n
          induction n with
          | zero =>
            intro B hB C hC hn
            exact key0 B hB C hC (Finset.card_eq_zero.mp (Nat.le_zero.mp hn))
          | succ n ih =>
            intro B hB C hC hn
            by_cases h0 : (B \ C).Nonempty
            · obtain ⟨u, hu⟩ := h0
              obtain ⟨v, hv, hB'⟩ := hexch B hB C hC u hu
              have hu' := Finset.mem_sdiff.mp hu
              have hv' := Finset.mem_sdiff.mp hv
              have hc1 : (insert v (B.erase u)).card = B.card := by
                rw [Finset.card_insert_of_notMem (fun h => hv'.2 (Finset.mem_of_mem_erase h)),
                  Finset.card_erase_of_mem hu'.1]
                have := Finset.card_pos.mpr ⟨u, hu'.1⟩
                omega
              have hsub : insert v (B.erase u) \ C ⊆ (B \ C).erase u := by
                intro z hz
                simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase] at hz ⊢
                rcases hz with ⟨h1 | ⟨h2, h3⟩, h4⟩
                · exact absurd (h1 ▸ hv'.1) h4
                · exact ⟨h2, h3, h4⟩
              have := Finset.card_le_card hsub
              rw [Finset.card_erase_of_mem hu] at this
              rw [← hc1]
              exact ih _ hB' C hC (by omega)
            · rw [Finset.not_nonempty_iff_eq_empty] at h0
              exact key0 B hB C hC h0
        intro B hB C hC
        exact key _ B hB C hC le_rfl
      -- facts about truncValue
      have hle : ∀ Z B, B ∈ ℬ → Z ⊆ B → ω B ≤ truncValue ℬ ω Z := by
        intro Z B hB hZ
        unfold truncValue
        exact le_ciSup (f := fun B : {B : Finset E // B ∈ ℬ ∧ Z ⊆ B} => ω B.1)
          (Set.finite_range _).bddAbove ⟨B, hB, hZ⟩
      have hopt : ∀ Z, (∃ B ∈ ℬ, Z ⊆ B) → ∃ B ∈ ℬ, Z ⊆ B ∧ truncValue ℬ ω Z = ω B := by
        rintro Z ⟨B, hB, hZ⟩
        have : Nonempty {B : Finset E // B ∈ ℬ ∧ Z ⊆ B} := ⟨⟨B, hB, hZ⟩⟩
        obtain ⟨⟨B', hB', hZ'⟩, hh⟩ :=
          exists_eq_ciSup_of_finite (f := fun B : {B : Finset E // B ∈ ℬ ∧ Z ⊆ B} => ω B.1)
        exact ⟨B', hB', hZ', hh.symm⟩
      have hmemT : ∀ Z, Z ∈ truncBases ℬ k ↔ Z.card = k ∧ ∃ B ∈ ℬ, Z ⊆ B := by
        intro Z
        unfold truncBases
        simp
      have hval : IsValuation (truncBases ℬ k) (truncValue ℬ ω) := by
        intro X hX Y hY u hu
        obtain ⟨hXk, hXB⟩ := (hmemT X).mp hX
        obtain ⟨hYk, hYB⟩ := (hmemT Y).mp hY
        obtain ⟨BX, hBX, hXBX, hoX⟩ := hopt X hXB
        obtain ⟨CY, hCY, hYCY, hoY⟩ := hopt Y hYB
        have huX : u ∈ X := (Finset.mem_sdiff.mp hu).1
        have huY : u ∉ Y := (Finset.mem_sdiff.mp hu).2
        set Λ : Finset (Finset E × Finset E) := (ℬ ×ˢ ℬ).filter
          (fun p => X.erase u ⊆ p.1 ∧ Y ⊆ p.2 ∧ (u ∈ p.1 ∨ u ∈ p.2)) with hΛdef
        have hΛ : ∀ B C, (B, C) ∈ Λ ↔ (B ∈ ℬ ∧ C ∈ ℬ) ∧ X.erase u ⊆ B ∧ Y ⊆ C ∧ (u ∈ B ∨ u ∈ C) := by
          intro B C
          simp [hΛdef, Finset.mem_product]
        have hP0mem : (BX, CY) ∈ Λ :=
          (hΛ _ _).mpr ⟨⟨hBX, hCY⟩, (Finset.erase_subset _ _).trans hXBX, hYCY, Or.inl (hXBX huX)⟩
        obtain ⟨P0, hP0, hP0max⟩ := Λ.exists_max_image (fun p => ω p.1 + ω p.2) ⟨_, hP0mem⟩
        set M := ω P0.1 + ω P0.2 with hMdef
        have hmax : ∀ B C, (B, C) ∈ Λ → ω B + ω C ≤ M := fun B C hBC => hP0max (B, C) hBC
        set S := Λ.filter (fun q => M ≤ ω q.1 + ω q.2) with hSdef
        have hP0S : P0 ∈ S := Finset.mem_filter.mpr ⟨hP0, le_rfl⟩
        obtain ⟨P, hPS, hPmin⟩ := S.exists_max_image (fun q => (q.1 ∩ q.2).card) ⟨_, hP0S⟩
        set i0 := (P.1 ∩ P.2).card with hi0def
        have hmin : ∀ B C, (B, C) ∈ Λ → M ≤ ω B + ω C → (B ∩ C).card ≤ i0 :=
          fun B C hBC hM => hPmin (B, C) (Finset.mem_filter.mpr ⟨hBC, hM⟩)
        have hXY : (X \ Y).card = (Y \ X).card := by
          have h1 := Finset.card_sdiff_add_card_inter X Y
          have h2 := Finset.card_sdiff_add_card_inter Y X
          rw [Finset.inter_comm] at h2
          omega
        -- the goal statement
        let Good : Prop := ∃ v ∈ Y \ X, ∃ B' ∈ ℬ, ∃ C' ∈ ℬ, insert v (X.erase u) ⊆ B' ∧
          (insert u Y).erase v ⊆ C' ∧ M ≤ ω B' + ω C'
        have hClC : ∀ (B C : Finset E) (e : E), (B, C) ∈ Λ → M ≤ ω B + ω C → i0 ≤ (B ∩ C).card →
            u ∈ C → Good ∨ (u ∉ B ∧ ∃ x ∈ B \ C, x ∉ X ∧ x ≠ e ∧ insert u (B.erase x) ∈ ℬ ∧
              (insert x C).erase u ∈ ℬ ∧
              ω B + ω C ≤ ω (insert u (B.erase x)) + ω ((insert x C).erase u)) := by
          intro B C e hBC hM hi huC
          obtain ⟨⟨hB, hC⟩, hXB, hYC, -⟩ := (hΛ B C).mp hBC
          by_cases hYB : ∃ v ∈ Y \ X, v ∈ B
          · left
            obtain ⟨v, hv, hvB⟩ := hYB
            refine ⟨v, hv, B, hB, C, hC, Finset.insert_subset hvB hXB, ?_, hM⟩
            intro z hz
            rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase hz) with h | hz'
            · rw [h]; exact huC
            · exact hYC hz'
          push Not at hYB
          have hx : ∃ x ∈ B \ C, x ∉ X ∧ (u ∉ B → x ≠ e) := by
            set F1 := (B \ C).filter (fun z => z ∈ X) with hF1def
            set T := (B \ C).filter (fun z => ¬ z ∈ X) with hTdef
            have hsplit : F1.card + T.card = (B \ C).card :=
              Finset.card_filter_add_card_filter_not _
            have hF1 : F1 ⊆ (X \ Y).erase u := by
              intro z hz
              simp only [F1, Finset.mem_filter, Finset.mem_sdiff] at hz
              simp only [Finset.mem_erase, Finset.mem_sdiff]
              exact ⟨fun h => hz.1.2 (h ▸ huC), hz.2, fun h => hz.1.2 (hYC h)⟩
            have hF1c := Finset.card_le_card hF1
            rw [Finset.card_erase_of_mem hu] at hF1c
            have hBCc : (B \ C).card = (C \ B).card := by
              have h1 := Finset.card_sdiff_add_card_inter B C
              have h2 := Finset.card_sdiff_add_card_inter C B
              rw [Finset.inter_comm] at h2
              have := hcard B hB C hC
              omega
            have hYXsub : Y \ X ⊆ C \ B := by
              intro z hz
              exact Finset.mem_sdiff.mpr ⟨hYC (Finset.mem_sdiff.mp hz).1, hYB z hz⟩
            have hXYpos : 0 < (X \ Y).card := Finset.card_pos.mpr ⟨u, hu⟩
            by_cases huB : u ∈ B
            · have : 0 < T.card := by
                have := Finset.card_le_card hYXsub
                omega
              obtain ⟨x, hx⟩ := Finset.card_pos.mp this
              simp only [T, Finset.mem_filter] at hx
              exact ⟨x, hx.1, hx.2, fun h => absurd huB h⟩
            · have hsub2 : insert u (Y \ X) ⊆ C \ B :=
                Finset.insert_subset (Finset.mem_sdiff.mpr ⟨huC, huB⟩) hYXsub
              have h3 := Finset.card_le_card hsub2
              rw [Finset.card_insert_of_notMem (fun h => (Finset.mem_sdiff.mp h).2 huX)] at h3
              have : 1 < T.card := by omega
              obtain ⟨x, hx, hxe⟩ := Finset.exists_mem_ne this e
              simp only [T, Finset.mem_filter] at hx
              exact ⟨x, hx.1, hx.2, fun _ => hxe⟩
          obtain ⟨x, hxBC, hxX, hxe⟩ := hx
          have hxB := (Finset.mem_sdiff.mp hxBC).1
          have hxC := (Finset.mem_sdiff.mp hxBC).2
          obtain ⟨w, hw, hB1, hC1, hineq⟩ := hMV B hB C hC x hxBC
          have hwC := (Finset.mem_sdiff.mp hw).1
          have hwB := (Finset.mem_sdiff.mp hw).2
          have hXB1 : X.erase u ⊆ insert w (B.erase x) := by
            intro z hz
            exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
              ⟨fun h => hxX (h ▸ Finset.mem_of_mem_erase hz), hXB hz⟩)
          by_cases hwY : w ∈ Y
          · left
            have hwX : w ∉ X := by
              intro hwX
              by_cases hwu : w = u
              · exact huY (hwu ▸ hwY)
              · exact hwB (hXB (Finset.mem_erase.mpr ⟨hwu, hwX⟩))
            refine ⟨w, Finset.mem_sdiff.mpr ⟨hwY, hwX⟩, _, hB1, _, hC1,
              Finset.insert_subset (Finset.mem_insert_self _ _) hXB1, ?_, by linarith⟩
            apply Finset.erase_subset_erase w
            intro z hz
            rcases Finset.mem_insert.mp hz with h | h
            · rw [h]; exact Finset.mem_insert_of_mem huC
            · exact Finset.mem_insert_of_mem (hYC h)
          by_cases hwu : w = u
          · right
            have huB : u ∉ B := hwu ▸ hwB
            rw [hwu] at hB1 hC1 hineq
            exact ⟨huB, x, hxBC, hxX, hxe huB, hB1, hC1, hineq⟩
          · exfalso
            have hBC1 : (B, (insert x C).erase w) ∈ Λ := (hΛ _ _).mpr ⟨⟨hB, hC1⟩, hXB,
              fun z hz => Finset.mem_erase.mpr ⟨fun h => hwY (h ▸ hz), Finset.mem_insert_of_mem (hYC hz)⟩,
              Or.inr (Finset.mem_erase.mpr ⟨fun h => hwu h.symm, Finset.mem_insert_of_mem huC⟩)⟩
            have h1 := hmax _ _ hBC1
            have hB1C : (insert w (B.erase x), C) ∈ Λ :=
              (hΛ _ _).mpr ⟨⟨hB1, hC⟩, hXB1, hYC, Or.inr huC⟩
            have h2 := hmin _ _ hB1C (by linarith)
            have hss : B ∩ C ⊂ insert w (B ∩ C) :=
              Finset.ssubset_insert (fun h => hwB (Finset.mem_inter.mp h).1)
            have hsub : insert w (B ∩ C) ⊆ insert w (B.erase x) ∩ C := by
              intro z hz
              rcases Finset.mem_insert.mp hz with h | hz
              · rw [h]; exact Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hwC⟩
              · have := Finset.mem_inter.mp hz
                exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr
                  ⟨fun h => hxC (h ▸ this.2), this.1⟩), this.2⟩
            have := Finset.card_lt_card (hss.trans_subset hsub)
            omega
        have hClB : ∀ (B C : Finset E), (B, C) ∈ Λ → M ≤ ω B + ω C → i0 ≤ (B ∩ C).card →
            u ∈ B → u ∉ C → Good := by
          intro B C hBC hM hi huB huC
          obtain ⟨⟨hB, hC⟩, hXB, hYC, -⟩ := (hΛ B C).mp hBC
          obtain ⟨v, hv, hB1, hC1, hineq⟩ := hMV B hB C hC u (Finset.mem_sdiff.mpr ⟨huB, huC⟩)
          have hvC := (Finset.mem_sdiff.mp hv).1
          have hvB := (Finset.mem_sdiff.mp hv).2
          have hvu : v ≠ u := fun h => huC (h ▸ hvC)
          have hXB1 : X.erase u ⊆ insert v (B.erase u) := fun z hz =>
            Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hz).1, hXB hz⟩)
          by_cases hvY : v ∈ Y
          · have hvX : v ∉ X := fun hvX => hvB (hXB (Finset.mem_erase.mpr ⟨hvu, hvX⟩))
            exact ⟨v, Finset.mem_sdiff.mpr ⟨hvY, hvX⟩, _, hB1, _, hC1,
              Finset.insert_subset (Finset.mem_insert_self _ _) hXB1,
              Finset.erase_subset_erase v (Finset.insert_subset_insert u hYC), by linarith⟩
          set B1 := insert v (B.erase u) with hB1def
          set C1 := (insert u C).erase v with hC1def
          have hYC1 : Y ⊆ C1 := fun z hz =>
            Finset.mem_erase.mpr ⟨fun h => hvY (h ▸ hz), Finset.mem_insert_of_mem (hYC hz)⟩
          have huC1 : u ∈ C1 := Finset.mem_erase.mpr ⟨fun h => hvu h.symm, Finset.mem_insert_self _ _⟩
          have hBC1 : (B1, C1) ∈ Λ := (hΛ _ _).mpr ⟨⟨hB1, hC1⟩, hXB1, hYC1, Or.inr huC1⟩
          have hi1 : i0 ≤ (B1 ∩ C1).card := le_trans hi (Finset.card_le_card (by
            intro z hz
            have := Finset.mem_inter.mp hz
            exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr
              ⟨fun h => huC (h ▸ this.2), this.1⟩),
              Finset.mem_erase.mpr ⟨fun h => hvB (h ▸ this.1), Finset.mem_insert_of_mem this.2⟩⟩))
          rcases hClC B1 C1 v hBC1 (by linarith) hi1 huC1 with hG | ⟨-, x, hxBC, hxX, hxv, hB2, hC2, hineq2⟩
          · exact hG
          · exfalso
            have hx1 := Finset.mem_sdiff.mp hxBC
            have hxB : x ∈ B := by
              rcases Finset.mem_insert.mp hx1.1 with h | h
              · exact absurd h hxv
              · exact Finset.mem_of_mem_erase h
            have hxC : x ∉ C := fun h => hx1.2 (Finset.mem_erase.mpr ⟨hxv, Finset.mem_insert_of_mem h⟩)
            set B2 := insert u (B1.erase x) with hB2def
            set C2 := (insert x C1).erase u with hC2def
            have hBC2 : (B, C2) ∈ Λ := (hΛ _ _).mpr ⟨⟨hB, hC2⟩, hXB, fun z hz =>
              Finset.mem_erase.mpr ⟨fun h => huY (h ▸ hz), Finset.mem_insert_of_mem (hYC1 hz)⟩,
              Or.inl huB⟩
            have h1 := hmax _ _ hBC2
            have hXB2 : X.erase u ⊆ B2 := fun z hz => Finset.mem_insert_of_mem (Finset.mem_erase.mpr
              ⟨fun h => hxX (h ▸ Finset.mem_of_mem_erase hz), hXB1 hz⟩)
            have hB2C : (B2, C) ∈ Λ :=
              (hΛ _ _).mpr ⟨⟨hB2, hC⟩, hXB2, hYC, Or.inl (Finset.mem_insert_self _ _)⟩
            have h2 := hmin _ _ hB2C (by linarith)
            have hss : B ∩ C ⊂ insert v (B ∩ C) :=
              Finset.ssubset_insert (fun h => hvB (Finset.mem_inter.mp h).1)
            have hsub : insert v (B ∩ C) ⊆ B2 ∩ C := by
              intro z hz
              rcases Finset.mem_insert.mp hz with h | hz
              · rw [h]
                exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr
                  ⟨fun h => hxv h.symm, Finset.mem_insert_self _ _⟩), hvC⟩
              · have := Finset.mem_inter.mp hz
                exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr
                  ⟨fun h => hxC (h ▸ this.2), Finset.mem_insert_of_mem (Finset.mem_erase.mpr
                    ⟨fun h => huC (h ▸ this.2), this.1⟩)⟩), this.2⟩
            have := Finset.card_lt_card (hss.trans_subset hsub)
            omega
        have hGood : Good := by
          obtain ⟨hPΛ, hPM⟩ := Finset.mem_filter.mp hPS
          have hPΛ' : (P.1, P.2) ∈ Λ := hPΛ
          by_cases huC : u ∈ P.2
          · rcases hClC P.1 P.2 u hPΛ' hPM le_rfl huC with hG | ⟨huB, x, hxBC, hxX, -, hB2, hC2, hineq⟩
            · exact hG
            · have hxC := (Finset.mem_sdiff.mp hxBC).2
              obtain ⟨⟨hB, hC⟩, hXB, hYC, -⟩ := (hΛ _ _).mp hPΛ'
              refine hClB (insert u (P.1.erase x)) ((insert x P.2).erase u) ?_ (by linarith) ?_
                (Finset.mem_insert_self _ _) (fun h => (Finset.mem_erase.mp h).1 rfl)
              · refine (hΛ _ _).mpr ⟨⟨hB2, hC2⟩, fun z hz => Finset.mem_insert_of_mem
                  (Finset.mem_erase.mpr ⟨fun h => hxX (h ▸ Finset.mem_of_mem_erase hz), hXB hz⟩),
                  fun z hz => Finset.mem_erase.mpr ⟨fun h => huY (h ▸ hz), Finset.mem_insert_of_mem (hYC hz)⟩,
                  Or.inl (Finset.mem_insert_self _ _)⟩
              · refine le_trans (le_of_eq rfl) (Finset.card_le_card ?_)
                intro z hz
                have := Finset.mem_inter.mp hz
                exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr
                  ⟨fun h => hxC (h ▸ this.2), this.1⟩),
                  Finset.mem_erase.mpr ⟨fun h => huB (h ▸ this.1), Finset.mem_insert_of_mem this.2⟩⟩
          · have huB : u ∈ P.1 := by
              rcases ((hΛ _ _).mp hPΛ').2.2.2 with h | h
              · exact h
              · exact absurd h huC
            exact hClB P.1 P.2 hPΛ' hPM le_rfl huB huC
        obtain ⟨v, hv, B', hB', C', hC', hsB, hsC, hMle⟩ := hGood
        have hvY := (Finset.mem_sdiff.mp hv).1
        have hvX := (Finset.mem_sdiff.mp hv).2
        have hc1 : (insert v (X.erase u)).card = k := by
          rw [Finset.card_insert_of_notMem (fun h => hvX (Finset.mem_of_mem_erase h)),
            Finset.card_erase_of_mem huX]
          have := Finset.card_pos.mpr ⟨u, huX⟩
          omega
        have hc2 : ((insert u Y).erase v).card = k := by
          rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem hvY), Finset.card_insert_of_notMem huY]
          omega
        refine ⟨v, hv, (hmemT _).mpr ⟨hc1, B', hB', hsB⟩, (hmemT _).mpr ⟨hc2, C', hC', hsC⟩, ?_⟩
        have h1 := hle _ _ hB' hsB
        have h2 := hle _ _ hC' hsC
        have h3 := hmax BX CY hP0mem
        rw [hoX, hoY]
        linarith
      refine ⟨⟨?_, fun X hX Y hY u hu => ?_⟩, hval⟩
      · obtain ⟨B, hB, hBmax⟩ := ℬ.exists_max_image Finset.card hne
        have hr : matroidRank ℬ ≤ B.card := Finset.sup_le hBmax
        obtain ⟨X, hXB, hXc⟩ := Finset.exists_subset_card_eq (show k ≤ B.card by omega)
        exact ⟨X, (hmemT X).mpr ⟨hXc, B, hB, hXB⟩⟩
      · obtain ⟨v, hv, h1, -⟩ := hval X hX Y hY u hu
        exact ⟨v, hv, h1⟩
