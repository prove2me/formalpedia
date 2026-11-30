-- Prove2me | solution 1 for WhittFLT.TimeReversal.Supplement.theorem_3_3
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:37:35.713963+00:00
-- url     : https://prove2.me/submissions/cc896eef-06c9-4141-9159-07d72f06be13

import Mathlib
import Definitions.hex_0a.hex_93.Def_WhittFLT_TimeReversal_Supplement_Operations

open WhittFLT
open WhittFLT.TimeReversal
open WhittFLT.TimeReversal.Supplement

open Set Filter Topology MeasureTheory
open WhittFLT.Composition

theorem solution {S : Type*} [MetricSpace S] [CompleteSpace S] [TopologicalSpace.SeparableSpace S]
    (T₂ T₃ : Set ℝ) (hT₂ : T₂.OrdConnected) (hT₃ : T₃.OrdConnected) (h₂₃ : T₂ ⊆ T₃)
    (a b : ℝ) (hab : a ≤ b) (xs : ℕ → ℝ → S) (ys : ℕ → ℝ → ℝ)
    (y : ℝ → ℝ) (z : ℝ → S)
    (hxs : ∀ n, IsCadlagOn T₃ (xs n))
    (hys : ∀ n, ContinuousOn (ys n) (Icc a b) ∧ MonotoneOn (ys n) (Icc a b) ∧
      MapsTo (ys n) (Icc a b) T₂)
    (hy : ContinuousOn y (Icc a b) ∧ StrictMonoOn y (Icc a b) ∧ MapsTo y (Icc a b) T₂)
    (hyconv : J1Tendsto (Icc a b) ys y)
    (hcomp : J1Tendsto (Icc a b) (fun n => xs n ∘ ys n) z) :
    J1Tendsto (Ioo (y a) (y b)) xs (z ∘ inverseOn (Icc a b) y) ∧
    ((∀ᶠ n in atTop, ys n a = y a ∧ ys n b = y b) →
      J1Tendsto (Icc (y a) (y b)) xs (z ∘ inverseOn (Icc a b) y)) := by
        classical
        obtain ⟨hyc, hym, hyT⟩ := hy
        have haI : a ∈ Icc a b := ⟨le_rfl, hab⟩
        have hbI : b ∈ Icc a b := ⟨hab, le_rfl⟩
        have hyab : y a ≤ y b := hym.monotoneOn haI hbI hab
        have hIT₂ : Icc (y a) (y b) ⊆ T₂ := hT₂.out (hyT haI) (hyT hbI)
        have hIT₃ : Icc (y a) (y b) ⊆ T₃ := hIT₂.trans h₂₃
        set inv := inverseOn (Icc a b) y with hinvdef
        have hinv : ∀ u ∈ Icc (y a) (y b), inv u ∈ Icc a b ∧ y (inv u) = u := by
          intro u hu
          have hex : ∃ t ∈ Icc a b, y t = u := intermediate_value_Icc hab hyc hu
          have h1 : inv u = hex.choose := by
            simp only [hinvdef, inverseOn]
            rw [dif_pos hex]
          rw [h1]; exact hex.choose_spec
        have hinv_y : ∀ t ∈ Icc a b, inv (y t) = t := by
          intro t ht
          have h := hinv (y t) ⟨hym.monotoneOn haI ht ht.1, hym.monotoneOn ht hbI ht.2⟩
          exact hym.injOn h.1 ht h.2
        have hinv_mono : StrictMonoOn inv (Icc (y a) (y b)) := by
          intro u hu v hv huv
          rcases lt_or_ge (inv u) (inv v) with h | h
          · exact h
          · exfalso
            have := hym.monotoneOn (hinv v hv).1 (hinv u hu).1 h
            rw [(hinv u hu).2, (hinv v hv).2] at this
            linarith
        have hinv_img : ∀ u ∈ Icc (y a) (y b), ∀ v ∈ Icc (y a) (y b), u ≤ v →
            inv '' Icc u v = Icc (inv u) (inv v) := by
          intro u hu v hv huv
          ext t; constructor
          · rintro ⟨w, hw, rfl⟩
            have hwI : w ∈ Icc (y a) (y b) := ⟨hu.1.trans hw.1, hw.2.trans hv.2⟩
            exact ⟨hinv_mono.monotoneOn hu hwI hw.1, hinv_mono.monotoneOn hwI hv hw.2⟩
          · rintro ⟨h1, h2⟩
            have htI : t ∈ Icc a b := ⟨(hinv u hu).1.1.trans h1, h2.trans (hinv v hv).1.2⟩
            refine ⟨y t, ⟨?_, ?_⟩, hinv_y t htI⟩
            · have := hym.monotoneOn (hinv u hu).1 htI h1; rwa [(hinv u hu).2] at this
            · have := hym.monotoneOn htI (hinv v hv).1 h2; rwa [(hinv v hv).2] at this
        have hinv_cont : ContinuousOn inv (Icc (y a) (y b)) := by
          intro u hu
          have hR : ContinuousWithinAt inv (Icc (y a) (y b) ∩ Ici u) u := by
            rcases eq_or_lt_of_le hu.2 with h | h
            · have : Icc (y a) (y b) ∩ Ici u = {u} := by
                ext v; simp only [mem_inter_iff, mem_Icc, mem_Ici, mem_singleton_iff]
                constructor
                · rintro ⟨⟨_, h2⟩, h3⟩; linarith
                · rintro rfl; exact ⟨hu, le_rfl⟩
              rw [this]; exact continuousWithinAt_singleton
            · have hub : inv u < b := by
                have := hinv_mono hu ⟨hyab, le_rfl⟩ h
                rw [hinv_y b hbI] at this; exact this
              have hs : Icc u (y b) ∈ 𝓝[≥] u := Icc_mem_nhdsGE h
              have hm : MonotoneOn inv (Icc u (y b)) := hinv_mono.monotoneOn.mono
                (fun w hw => ⟨hu.1.trans hw.1, hw.2⟩)
              have hfs : inv '' Icc u (y b) ∈ 𝓝[≥] inv u := by
                rw [hinv_img u hu (y b) ⟨hyab, le_rfl⟩ hu.2, hinv_y b hbI]
                exact Icc_mem_nhdsGE hub
              exact (continuousWithinAt_right_of_monotoneOn_of_image_mem_nhdsWithin hm hs hfs).mono
                inter_subset_right
          have hL : ContinuousWithinAt inv (Icc (y a) (y b) ∩ Iic u) u := by
            rcases eq_or_lt_of_le hu.1 with h | h
            · have : Icc (y a) (y b) ∩ Iic u = {u} := by
                ext v; simp only [mem_inter_iff, mem_Icc, mem_Iic, mem_singleton_iff]
                constructor
                · rintro ⟨⟨h2, _⟩, h3⟩; linarith
                · rintro rfl; exact ⟨hu, le_rfl⟩
              rw [this]; exact continuousWithinAt_singleton
            · have hua : a < inv u := by
                have := hinv_mono ⟨le_rfl, hyab⟩ hu h
                rw [hinv_y a haI] at this; exact this
              have hs : Icc (y a) u ∈ 𝓝[≤] u := Icc_mem_nhdsLE h
              have hm : MonotoneOn inv (Icc (y a) u) := hinv_mono.monotoneOn.mono
                (fun w hw => ⟨hw.1, hw.2.trans hu.2⟩)
              have hfs : inv '' Icc (y a) u ∈ 𝓝[≤] inv u := by
                rw [hinv_img (y a) ⟨le_rfl, hyab⟩ u hu hu.1, hinv_y a haI]
                exact Icc_mem_nhdsLE hua
              exact (continuousWithinAt_left_of_monotoneOn_of_image_mem_nhdsWithin hm hs hfs).mono
                inter_subset_right
          have := hL.union hR
          refine this.mono ?_
          intro v hv
          rcases le_total v u with h | h
          · exact Or.inl ⟨hv, h⟩
          · exact Or.inr ⟨hv, h⟩
        have hzc : IsCadlagOn (Icc a b) z := hcomp.2.1
        have hcad : IsCadlagOn (Icc (y a) (y b)) (z ∘ inv) := by
          intro u hu
          obtain ⟨hz1, l, hz2⟩ := hzc (inv u) (hinv u hu).1
          refine ⟨?_, l, ?_⟩
          · refine ContinuousWithinAt.comp hz1 ((hinv_cont u hu).mono inter_subset_left) ?_
            intro v hv
            exact ⟨(hinv v hv.1).1, hinv_mono.monotoneOn hu hv.1 hv.2⟩
          · refine hz2.comp ?_
            rw [tendsto_nhdsWithin_iff]
            refine ⟨((hinv_cont u hu).mono inter_subset_left).tendsto, ?_⟩
            refine eventually_nhdsWithin_of_forall ?_
            intro v hv
            exact ⟨(hinv v hv.1).1, hinv_mono hv.1 hu hv.2⟩
        have hcadmono : ∀ T' ⊆ Icc (y a) (y b), ∀ (f : ℝ → S), IsCadlagOn (Icc (y a) (y b)) f → IsCadlagOn T' f := by
          intro T' hT' f hf t ht
          obtain ⟨h1, l, h2⟩ := hf t (hT' ht)
          exact ⟨h1.mono (inter_subset_inter_left _ hT'),
            l, h2.mono_left (nhdsWithin_mono _ (inter_subset_inter_left _ hT'))⟩
        have hxsI : ∀ n, IsCadlagOn (Icc (y a) (y b)) (xs n) := by
          intro n t ht
          obtain ⟨h1, l, h2⟩ := hxs n t (hIT₃ ht)
          exact ⟨h1.mono (inter_subset_inter_left _ hIT₃),
            l, h2.mono_left (nhdsWithin_mono _ (inter_subset_inter_left _ hIT₃))⟩
        have hlfix : ∀ l : ℝ → ℝ, IsTimeChange a b l → l a = a ∧ l b = b := by
          intro l hl
          have hmaps : ∀ t ∈ Icc a b, l t ∈ Icc a b := fun t ht => hl.2.2 ▸ mem_image_of_mem l ht
          obtain ⟨t, ht, hta⟩ := (hl.2.2.symm ▸ haI : a ∈ l '' Icc a b)
          obtain ⟨t', ht', htb⟩ := (hl.2.2.symm ▸ hbI : b ∈ l '' Icc a b)
          constructor
          · have := hl.1.monotoneOn haI ht ht.1
            exact le_antisymm (hta ▸ this) (hmaps a haI).1
          · have := hl.1.monotoneOn ht' hbI ht'.2
            exact le_antisymm (hmaps b hbI).2 (htb ▸ this)
        have hpart : ∀ (c d : ℝ), c ≤ d → ∀ (w : ℝ → S), IsCadlagOn (Icc c d) w → ∀ ε > 0,
            ∃ F : Finset ℝ, (∀ s ∈ F, c ≤ s ∧ s ≤ d) ∧ c ∈ F ∧ d ∈ F ∧
            (∀ x ∈ Icc c d, ∃ s ∈ F, s ≤ x ∧ x ≤ s + ε) ∧
            (∀ x ∈ Icc c d, ∃ s ∈ F, x ≤ s ∧ s ≤ x + ε) ∧
            (∀ p ∈ Icc c d, ∀ q ∈ Icc c d, p ≤ q → (∀ s ∈ F, ¬ (p < s ∧ s ≤ q)) →
              dist (w p) (w q) < ε) := by
          intro c d hcd w hw ε hε
          let P : ℝ → Prop := fun r => ∃ F : Finset ℝ, (∀ s ∈ F, c ≤ s ∧ s ≤ r) ∧ c ∈ F ∧ r ∈ F ∧
              (∀ x ∈ Icc c r, ∃ s ∈ F, s ≤ x ∧ x ≤ s + ε) ∧
              (∀ x ∈ Icc c r, ∃ s ∈ F, x ≤ s ∧ s ≤ x + ε) ∧
              (∀ p ∈ Icc c r, ∀ q ∈ Icc c r, p ≤ q → (∀ s ∈ F, ¬ (p < s ∧ s ≤ q)) →
                dist (w p) (w q) < ε)
          let R : Set ℝ := {r | r ∈ Icc c d ∧ P r}
          have hcR : c ∈ R := by
            refine ⟨⟨le_rfl, hcd⟩, {c}, ?_, by simp, by simp, ?_, ?_, ?_⟩
            · intro s hs; simp at hs; subst hs; exact ⟨le_rfl, le_rfl⟩
            · intro x hx; refine ⟨c, by simp, hx.1, ?_⟩; linarith [hx.2]
            · intro x hx; refine ⟨c, by simp, hx.2, ?_⟩; linarith [hx.1]
            · intro p hp q hq _ _
              have : p = q := by linarith [hp.1, hp.2, hq.1, hq.2]
              subst this; simpa using hε
          have hRne : R.Nonempty := ⟨c, hcR⟩
          have hRbdd : BddAbove R := ⟨d, fun r hr => hr.1.2⟩
          set σ := sSup R with hσ
          have hσc : c ≤ σ := le_csSup hRbdd hcR
          have hσd : σ ≤ d := csSup_le hRne (fun r hr => hr.1.2)
          have hσI : σ ∈ Icc c d := ⟨hσc, hσd⟩
          -- left part: some r ∈ R with r ≤ σ, σ - r < ε, and small oscillation on [r, σ)
          have hleft : ∃ r ∈ R, r ≤ σ ∧ σ - r < ε ∧
              ∀ p ∈ Ico r σ, ∀ q ∈ Ico r σ, dist (w p) (w q) < ε := by
            rcases eq_or_lt_of_le hσc with h | h
            · refine ⟨c, hcR, hσc, by rw [← h]; simpa using hε, ?_⟩
              intro p hp; rw [← h] at hp; exact absurd hp.2 (not_lt.2 hp.1)
            · obtain ⟨l, hl⟩ := (hw σ hσI).2
              obtain ⟨η, hη, hηl⟩ := Metric.tendsto_nhdsWithin_nhds.1 hl (ε / 2) (by linarith)
              obtain ⟨r, hrR, hr⟩ := exists_lt_of_lt_csSup hRne
                (show max c (σ - min η ε) < σ from max_lt h (by linarith [lt_min hη hε]))
              have hr1 : σ - min η ε < r := lt_of_le_of_lt (le_max_right _ _) hr
              refine ⟨r, hrR, le_csSup hRbdd hrR, by linarith [min_le_right η ε], ?_⟩
              have hclose : ∀ p ∈ Ico r σ, dist (w p) l < ε / 2 := by
                intro p hp
                refine hηl ⟨⟨hrR.1.1.trans hp.1, hp.2.le.trans hσd⟩, hp.2⟩ ?_
                rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hp.1, hp.2, min_le_left η ε]
              intro p hp q hq
              calc dist (w p) (w q) ≤ dist (w p) l + dist (w q) l := dist_triangle_right _ _ _
                _ < ε / 2 + ε / 2 := add_lt_add (hclose p hp) (hclose q hq)
                _ = ε := by ring
          obtain ⟨r, hrR, hrσ, hrε, hrosc⟩ := hleft
          obtain ⟨η', hη', hη'r⟩ := Metric.continuousWithinAt_iff.1 (hw σ hσI).1 (ε / 2) (by linarith)
          set σ' := min (σ + min η' ε / 2) d with hσ'
          have hm : 0 < min η' ε := lt_min hη' hε
          have hσσ' : σ ≤ σ' := le_min (by linarith) hσd
          have hσ'd : σ' ≤ d := min_le_right _ _
          have hσ'1 : σ' ≤ σ + min η' ε / 2 := min_le_left _ _
          obtain ⟨F, hF1, hF2, hF3, hF4, hF5, hF6⟩ := hrR.2
          have hrc : c ≤ r := hrR.1.1
          have hσ'R : σ' ∈ R := by
            refine ⟨⟨hσc.trans hσσ', hσ'd⟩, insert σ (insert σ' F), ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro s hs
              simp only [Finset.mem_insert] at hs
              rcases hs with rfl | rfl | hs
              · exact ⟨hσc, hσσ'⟩
              · exact ⟨hσc.trans hσσ', le_rfl⟩
              · exact ⟨(hF1 s hs).1, ((hF1 s hs).2.trans hrσ).trans hσσ'⟩
            · simp [hF2]
            · simp
            · intro x hx
              by_cases h1 : x ≤ r
              · obtain ⟨s, hs, h2, h3⟩ := hF4 x ⟨hx.1, h1⟩
                exact ⟨s, by simp [hs], h2, h3⟩
              · by_cases h4 : x < σ
                · refine ⟨r, by simp [hF3], by linarith, by linarith⟩
                · refine ⟨σ, by simp, by linarith, by linarith [hx.2, min_le_right η' ε]⟩
            · intro x hx
              by_cases h1 : x ≤ r
              · obtain ⟨s, hs, h2, h3⟩ := hF5 x ⟨hx.1, h1⟩
                exact ⟨s, by simp [hs], h2, h3⟩
              · by_cases h4 : x ≤ σ
                · refine ⟨σ, by simp, h4, by linarith⟩
                · refine ⟨σ', by simp, hx.2, by linarith [min_le_right η' ε]⟩
            · intro p hp q hq hpq hno
              have hnσ := hno σ (by simp)
              have hnr := hno r (by simp [hF3])
              by_cases hqr : q ≤ r
              · exact hF6 p ⟨hp.1, hpq.trans hqr⟩ q ⟨hq.1, hqr⟩ hpq
                  (fun s hs => hno s (by simp [hs]))
              · have hpr : r ≤ p := by
                  by_contra h; exact hnr ⟨lt_of_not_ge h, le_of_not_ge hqr⟩
                by_cases hqσ : q < σ
                · exact hrosc p ⟨hpr, lt_of_le_of_lt hpq hqσ⟩ q ⟨hpr.trans hpq, hqσ⟩
                · have hpσ : σ ≤ p := by
                    by_contra h; exact hnσ ⟨lt_of_not_ge h, le_of_not_gt hqσ⟩
                  have hcl : ∀ x, σ ≤ x → x ≤ σ' → dist (w x) (w σ) < ε / 2 := by
                    intro x h1 h2
                    refine hη'r ⟨⟨hσc.trans h1, h2.trans hσ'd⟩, h1⟩ ?_
                    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [min_le_left η' ε]
                  calc dist (w p) (w q) ≤ dist (w p) (w σ) + dist (w q) (w σ) := dist_triangle_right _ _ _
                    _ < ε / 2 + ε / 2 := add_lt_add (hcl p hpσ (hpq.trans hq.2)) (hcl q (hpσ.trans hpq) hq.2)
                    _ = ε := by ring
          have hle : σ' ≤ σ := le_csSup hRbdd hσ'R
          have hσ'eq : σ' = d := by
            by_contra hne
            have : σ' = σ + min η' ε / 2 := by
              rcases min_choice (σ + min η' ε / 2) d with h | h
              · exact h
              · exact absurd h hne
            linarith
          obtain ⟨-, G, hG1, hG2, hG3, hG4, hG5, hG6⟩ := hσ'R
          rw [hσ'eq] at hG1 hG3 hG4 hG5 hG6
          exact ⟨G, hG1, hG2, hG3, hG4, hG5, hG6⟩
        have hhomeo : ∀ F : Finset ℝ, ∀ θ : ℝ → ℝ, StrictMonoOn θ F →
            ∃ g : ℝ → ℝ, StrictMono g ∧ Continuous g ∧ ∀ x ∈ F, g (θ x) = x := by
          intro F
          induction F using Finset.induction_on_max with
          | empty => intro θ _; exact ⟨id, strictMono_id, continuous_id, by simp⟩
          | insert a F hlt ih =>
            intro θ hθ
            obtain ⟨g, hg1, hg2, hg3⟩ := ih θ (hθ.mono (by intro x hx; simp [hx]))
            rcases F.eq_empty_or_nonempty with hF | hF
            · subst hF
              refine ⟨fun t => t - θ a + a, ?_, by fun_prop, ?_⟩
              · intro s t h; simp only; linarith
              · intro x hx; simp at hx; subst hx; ring
            · set m := F.max' hF with hm
              have hmF : m ∈ F := F.max'_mem hF
              have hma : m < a := hlt m hmF
              have hθma : θ m < θ a := hθ (by simp [hmF]) (by simp) hma
              have hθle : ∀ x ∈ F, θ x ≤ θ m := fun x hx =>
                hθ.monotoneOn (by simp [hx]) (by simp [hmF]) (F.le_max' x hx)
              set k := (a - m) / (θ a - θ m) with hk
              have hkpos : 0 < k := div_pos (by linarith) (by linarith)
              refine ⟨fun t => if t ≤ θ m then g t else m + (t - θ m) * k, ?_, ?_, ?_⟩
              · intro s t hst
                simp only
                split_ifs with h1 h2 h2
                · exact hg1 hst
                · have : g s ≤ g (θ m) := hg1.monotone h1
                  rw [hg3 m hmF] at this
                  have : 0 < (t - θ m) * k := mul_pos (by linarith) hkpos
                  linarith
                · exact absurd (hst.le.trans h2) h1
                · have : (s - θ m) * k < (t - θ m) * k := mul_lt_mul_of_pos_right (by linarith) hkpos
                  linarith
              · refine Continuous.if_le hg2 (by fun_prop) continuous_id continuous_const ?_
                intro x hx; rw [hx, hg3 m hmF]; ring
              · intro x hx
                simp only [Finset.mem_insert] at hx
                rcases hx with rfl | hx
                · simp only [not_le.2 hθma, if_false]
                  rw [hk, mul_div_cancel₀ _ (sub_pos.2 hθma).ne']
                  ring
                · simp only [hθle x hx, if_true]; exact hg3 x hx
        have hymaps : MapsTo y (Icc a b) (Icc (y a) (y b)) :=
          fun t ht => ⟨hym.monotoneOn haI ht ht.1, hym.monotoneOn ht hbI ht.2⟩
        have core : ∀ c d, c ≤ d → Icc c d ⊆ Icc (y a) (y b) →
            (∀ᶠ n in atTop, Icc c d ⊆ ys n '' Icc a b) →
            (ContinuousWithinAt z (Icc a b) (inv c) ∨ c = d) →
            (ContinuousWithinAt z (Icc a b) (inv d) ∨ (d = y b ∧ ∀ᶠ n in atTop, ys n b = y b)) →
            J1TendstoOn c d xs (z ∘ inv) := by
          intro c d hcd hcdsub hrange hc hd
          have hJy : J1TendstoOn a b ys y := hyconv.2.2 a b hab subset_rfl
            (Or.inr (Or.inl (isLeast_Icc hab))) (Or.inr (Or.inr (isGreatest_Icc hab)))
          have hunif : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc a b, dist (ys n t) (y t) < ε := by
            intro ε hε
            obtain ⟨δ, hδ, hδy⟩ := Metric.uniformContinuousOn_iff.1
              (isCompact_Icc.uniformContinuousOn_of_continuous hyc) (ε / 2) (by linarith)
            have hpos : (0 : ENNReal) < ENNReal.ofReal (min δ (ε / 2)) :=
              ENNReal.ofReal_pos.2 (lt_min hδ (by linarith))
            filter_upwards [(tendsto_order.1 hJy).2 _ hpos] with n hn
            intro t ht
            obtain ⟨l, hl⟩ := iInf_lt_iff.1 hn
            obtain ⟨hlT, hl⟩ := iInf_lt_iff.1 hl
            have hmaps : l t ∈ Icc a b := hlT.2.2 ▸ mem_image_of_mem l ht
            have h1 : edist (ys n t) (y (l t)) < ENNReal.ofReal (min δ (ε / 2)) :=
              lt_of_le_of_lt (le_iSup₂_of_le (f := fun t _ => edist (ys n t) ((y ∘ l) t)) t ht le_rfl)
                (lt_of_le_of_lt (le_max_right _ _) hl)
            have h2 : edist (l t) t < ENNReal.ofReal (min δ (ε / 2)) :=
              lt_of_le_of_lt (le_iSup₂_of_le (f := fun t _ => edist (l t) (id t)) t ht le_rfl)
                (lt_of_le_of_lt (le_max_left _ _) hl)
            rw [edist_lt_ofReal] at h1 h2
            have h3 : dist (y (l t)) (y t) < ε / 2 := hδy _ hmaps _ ht (lt_of_lt_of_le h2 (min_le_left _ _))
            calc dist (ys n t) (y t) ≤ dist (ys n t) (y (l t)) + dist (y (l t)) (y t) := dist_triangle _ _ _
              _ < ε / 2 + ε / 2 := add_lt_add (lt_of_lt_of_le h1 (min_le_right _ _)) h3
              _ = ε := by ring
          have hJc : J1TendstoOn a b (fun n => xs n ∘ ys n) z := hcomp.2.2 a b hab subset_rfl
            (Or.inr (Or.inl (isLeast_Icc hab))) (Or.inr (Or.inr (isGreatest_Icc hab)))
          have hexS : ∀ ε > 0, ∀ δ > 0,
              ∀ᶠ n in atTop, ∃ l : ℝ → ℝ, IsTimeChange a b l ∧ (∀ t ∈ Icc a b, |l t - t| < δ) ∧
                ∀ t ∈ Icc a b, dist (xs n (ys n t)) (z (l t)) < ε := by
            intro ε hε δ hδ
            have hr : (0:ENNReal) < ENNReal.ofReal (min ε δ) := by
              simp only [ENNReal.ofReal_pos]; exact lt_min hε hδ
            filter_upwards [hJc.eventually (gt_mem_nhds hr)] with n hn
            unfold j1Dist at hn
            obtain ⟨l, hl⟩ := iInf_lt_iff.1 hn
            obtain ⟨hl1, hl2⟩ := iInf_lt_iff.1 hl
            refine ⟨l, hl1, fun t ht => ?_, fun t ht => ?_⟩
            · have h1 : edist (l t) (id t) ≤ supDist a b l id :=
                le_iSup₂ (f := fun t (_ : t ∈ Icc a b) => edist (l t) (id t)) t ht
              have h2 := lt_of_le_of_lt (h1.trans (le_max_left _ _)) hl2
              rw [edist_lt_ofReal, Real.dist_eq] at h2
              exact lt_of_lt_of_le h2 (min_le_right _ _)
            · have h1 : edist (xs n (ys n t)) (z (l t)) ≤ supDist a b (xs n ∘ ys n) (z ∘ l) :=
                le_iSup₂ (f := fun t (_ : t ∈ Icc a b) => edist ((xs n ∘ ys n) t) ((z ∘ l) t)) t ht
              have h2 := lt_of_le_of_lt (h1.trans (le_max_right _ _)) hl2
              rw [edist_lt_ofReal] at h2
              exact lt_of_lt_of_le h2 (min_le_left _ _)
          set w := z ∘ inv with hw
          have hwc : IsCadlagOn (Icc c d) w := hcadmono _ hcdsub _ hcad
          have hwcont : ∀ u ∈ Icc (y a) (y b), ContinuousWithinAt z (Icc a b) (inv u) →
              ContinuousWithinAt w (Icc (y a) (y b)) u := fun u hu h =>
            h.comp (hinv_cont u hu) (fun v hv => (hinv v hv).1)
          have hcdI : Icc c d ⊆ Icc (y a) (y b) := hcdsub
          unfold J1TendstoOn; rw [ENNReal.tendsto_nhds_zero]
          intro E hE
          obtain ⟨ε0, hε0, hε0E, hε0E2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hE
          have hε0pos : 0 < ε0 := ENNReal.ofReal_pos.1 hε0E
          set ε := ε0 / 8 with hεdef
          have hε : 0 < ε := by positivity
          obtain ⟨F, hF1, hFc, hFd, hFlo, hFhi, hFosc⟩ := hpart c d hcd w hwc ε hε
          obtain ⟨δ, hδ, hδF⟩ : ∃ δ > 0, ∀ p ∈ F, ∀ q ∈ F, p < q → δ ≤ q - p := by
            let D := ((F ×ˢ F).filter (fun pq : ℝ × ℝ => pq.1 < pq.2)).image (fun pq => pq.2 - pq.1)
            by_cases hD : D.Nonempty
            · refine ⟨D.min' hD, ?_, ?_⟩
              · obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 (D.min'_mem hD)
                simp only [Finset.mem_filter] at hx
                rw [← hxe]; linarith [hx.2]
              · intro p hp q hq hpq
                apply D.min'_le
                exact Finset.mem_image.2 ⟨(p, q), by simp [hp, hq, hpq], rfl⟩
            · exact ⟨1, one_pos, fun p hp q hq hpq =>
                absurd ⟨_, Finset.mem_image.2 ⟨(p, q), by simp [hp, hq, hpq], rfl⟩⟩ hD⟩
          obtain ⟨γc, hγc, hγc'⟩ : ∃ γ > 0, c < d → ∀ v ∈ Icc (y a) (y b), |v - c| < γ →
              dist (w v) (w c) < ε := by
            rcases hc with h | h
            · obtain ⟨γ, hγ, hh⟩ := Metric.continuousWithinAt_iff.1
                (hwcont c (hcdsub ⟨le_rfl, hcd⟩) h) ε hε
              exact ⟨γ, hγ, fun _ v hv hv' => hh hv (by rwa [Real.dist_eq])⟩
            · exact ⟨1, one_pos, fun h' => absurd h (ne_of_lt h')⟩
          obtain ⟨γd, hγd, hγd'⟩ : ∃ γ > 0, ContinuousWithinAt z (Icc a b) (inv d) →
              ∀ v ∈ Icc (y a) (y b), |v - d| < γ → dist (w v) (w d) < ε := by
            by_cases h : ContinuousWithinAt z (Icc a b) (inv d)
            · obtain ⟨γ, hγ, hh⟩ := Metric.continuousWithinAt_iff.1
                (hwcont d (hcdsub ⟨hcd, le_rfl⟩) h) ε hε
              exact ⟨γ, hγ, fun _ v hv hv' => hh hv (by rwa [Real.dist_eq])⟩
            · exact ⟨1, one_pos, fun h' => absurd h' h⟩
          set ρ := min (min (δ / 3) ε) (min γc γd) with hρdef
          have hρ : 0 < ρ := lt_min (lt_min (by linarith) hε) (lt_min hγc hγd)
          have hρδ : ρ ≤ δ / 3 := (min_le_left _ _).trans (min_le_left _ _)
          have hρε : ρ ≤ ε := (min_le_left _ _).trans (min_le_right _ _)
          have hργc : ρ ≤ γc := (min_le_right _ _).trans (min_le_left _ _)
          have hργd : ρ ≤ γd := (min_le_right _ _).trans (min_le_right _ _)
          obtain ⟨η, hη, hηy⟩ := Metric.uniformContinuousOn_iff.1
            (isCompact_Icc.uniformContinuousOn_of_continuous hyc) (ρ / 2) (by linarith)
          have hspec : ∀ᶠ n in atTop, ¬ ContinuousWithinAt z (Icc a b) (inv d) →
              d = y b ∧ ys n b = y b := by
            rcases hd with h | h
            · exact Eventually.of_forall (fun n h' => absurd h h')
            · exact h.2.mono (fun n hn _ => ⟨h.1, hn⟩)
          filter_upwards [hexS ε hε η hη, hunif (ρ / 2) (by linarith), hrange, hspec] with
            n hln hun hrn hspn
          obtain ⟨l, hl, hlη, hlval⟩ := hln
          have hlI : ∀ t ∈ Icc a b, l t ∈ Icc a b := fun t ht => hl.2.2 ▸ mem_image_of_mem l ht
          have hlb : l b = b := (hlfix l hl).2
          have hφ : ∀ t ∈ Icc a b, |ys n t - y (l t)| < ρ := by
            intro t ht
            have h1 := hun t ht
            have h2 := hηy t ht (l t) (hlI t ht) (by rw [Real.dist_eq, abs_sub_comm]; exact hlη t ht)
            rw [Real.dist_eq] at h1 h2
            calc |ys n t - y (l t)| ≤ |ys n t - y t| + |y t - y (l t)| := abs_sub_le _ _ _
              _ < ρ / 2 + ρ / 2 := add_lt_add h1 h2
              _ = ρ := by ring
          have hval : ∀ t ∈ Icc a b, dist (xs n (ys n t)) (w (y (l t))) < ε := by
            intro t ht
            have : w (y (l t)) = z (l t) := by simp only [hw, Function.comp, hinv_y _ (hlI t ht)]
            rw [this]; exact hlval t ht
          have hvI : ∀ t ∈ Icc a b, y (l t) ∈ Icc (y a) (y b) := fun t ht => hymaps (hlI t ht)
          -- node preimages
          let ts : ℝ → ℝ := fun s => if h : ∃ t ∈ Icc a b, l t = inv s then h.choose else a
          have hts : ∀ s ∈ Icc (y a) (y b), ts s ∈ Icc a b ∧ y (l (ts s)) = s := by
            intro s hs
            have hex : ∃ t ∈ Icc a b, l t = inv s := by
              have : inv s ∈ l '' Icc a b := hl.2.2.symm ▸ (hinv s hs).1
              obtain ⟨t, ht, h⟩ := this; exact ⟨t, ht, h⟩
            have h1 : ts s = hex.choose := by simp only [ts]; rw [dif_pos hex]
            rw [h1]; refine ⟨hex.choose_spec.1, ?_⟩
            rw [hex.choose_spec.2]; exact (hinv s hs).2
          let θ : ℝ → ℝ := fun s => if s = c then c else if s = d then d else ys n (ts s)
          have hFI : ∀ s ∈ F, s ∈ Icc (y a) (y b) := fun s hs => hcdsub (hF1 s hs)
          have hθint : ∀ s ∈ F, s ≠ c → s ≠ d → θ s = ys n (ts s) := by
            intro s _ h1 h2; simp only [θ, h1, h2, if_false]
          have hθc : θ c = c := by simp [θ]
          have hθd : θ d = d := by
            simp only [θ]; split_ifs with h
            · exact h.symm
            · rfl
          have hθnode : ∀ s ∈ F, s ≠ c → s ≠ d → |θ s - s| < ρ ∧ dist (xs n (θ s)) (w s) < ε := by
            intro s hs h1 h2
            rw [hθint s hs h1 h2]
            obtain ⟨hts1, hts2⟩ := hts s (hFI s hs)
            have e1 := hφ _ hts1
            have e2 := hval _ hts1
            rw [hts2] at e1 e2
            exact ⟨e1, e2⟩
          have hθρ : ∀ s ∈ F, |θ s - s| ≤ ρ := by
            intro s hs
            by_cases h1 : s = c
            · subst h1; rw [hθc]; simp [hρ.le]
            by_cases h2 : s = d
            · subst h2; rw [hθd]; simp [hρ.le]
            exact (hθnode s hs h1 h2).1.le
          have hθmono : StrictMonoOn θ F := by
            intro p hp q hq hpq
            have hpq' := hδF p hp q hq hpq
            have hp1 := hF1 p hp
            have hq1 := hF1 q hq
            by_cases hpc : p = c
            · subst hpc
              rw [hθc]
              by_cases hqd : q = d
              · subst hqd; rw [hθd]; exact hpq
              · have := (hθnode q hq (ne_of_gt hpq) hqd).1
                rw [abs_lt] at this; linarith
            · have hpd : p ≠ d := fun h => by subst h; linarith [hq1.2]
              have := (hθnode p hp hpc hpd).1
              rw [abs_lt] at this
              by_cases hqd : q = d
              · subst hqd; rw [hθd]; linarith
              · have := (hθnode q hq (fun h => by subst h; linarith [hp1.1]) hqd).1
                rw [abs_lt] at this; linarith
          obtain ⟨g, hg1, hg2, hg3⟩ := hhomeo F θ hθmono
          have hgc : g c = c := by have := hg3 c hFc; rwa [hθc] at this
          have hgd : g d = d := by have := hg3 d hFd; rwa [hθd] at this
          have hgI : ∀ u ∈ Icc c d, g u ∈ Icc c d := fun u hu =>
            ⟨hgc ▸ hg1.monotone hu.1, hgd ▸ hg1.monotone hu.2⟩
          have hgT : IsTimeChange c d g := by
            refine ⟨hg1.strictMonoOn _, hg2.continuousOn, ?_⟩
            apply Subset.antisymm
            · rintro _ ⟨u, hu, rfl⟩; exact hgI u hu
            · have := intermediate_value_Icc hcd hg2.continuousOn
              rwa [hgc, hgd] at this
          have hb1 : ∀ u ∈ Icc c d, |g u - u| ≤ ε + ρ := by
            intro u hu
            obtain ⟨s, hs, hs1, hs2⟩ := hFlo (g u) (hgI u hu)
            obtain ⟨s', hs', hs1', hs2'⟩ := hFhi (g u) (hgI u hu)
            have h1 : θ s ≤ u := by
              have : g (θ s) ≤ g u := by rw [hg3 s hs]; exact hs1
              exact hg1.le_iff_le.1 this
            have h2 : u ≤ θ s' := by
              have : g u ≤ g (θ s') := by rw [hg3 s' hs']; exact hs1'
              exact hg1.le_iff_le.1 this
            have e1 := hθρ s hs
            have e2 := hθρ s' hs'
            rw [abs_le] at e1 e2 ⊢
            constructor <;> linarith
          have hb2 : ∀ u ∈ Icc c d, dist (xs n u) (w (g u)) < 4 * ε := by
            intro u hu
            rcases eq_or_lt_of_le hu.2 with hud | hud
            · -- u = d
              subst hud
              rw [hgd]
              by_cases hcont : ContinuousWithinAt z (Icc a b) (inv u)
              · obtain ⟨t, ht, htu⟩ := hrn hu
                have e1 := hval t ht
                have e2 := hφ t ht
                rw [htu] at e1 e2
                have e3 := hγd' hcont _ (hvI t ht) (by rw [abs_sub_comm]; exact lt_of_lt_of_le e2 hργd)
                calc dist (xs n u) (w u) ≤ dist (xs n u) (w (y (l t))) + dist (w (y (l t))) (w u) :=
                      dist_triangle _ _ _
                  _ < ε + ε := add_lt_add e1 e3
                  _ ≤ 4 * ε := by linarith
              · obtain ⟨h1, h2⟩ := hspn hcont
                have e1 := hval b hbI
                rw [hlb, h2, ← h1] at e1
                linarith
            rcases eq_or_lt_of_le hu.1 with huc | huc
            · -- u = c < d
              subst huc
              rw [hgc]
              obtain ⟨t, ht, htu⟩ := hrn hu
              have e1 := hval t ht
              have e2 := hφ t ht
              rw [htu] at e1 e2
              have e3 := hγc' hud _ (hvI t ht) (by rw [abs_sub_comm]; exact lt_of_lt_of_le e2 hργc)
              calc dist (xs n c) (w c) ≤ dist (xs n c) (w (y (l t))) + dist (w (y (l t))) (w c) :=
                    dist_triangle _ _ _
                _ < ε + ε := add_lt_add e1 e3
                _ ≤ 4 * ε := by linarith
            -- interior
            have hgu1 : c < g u := by rw [← hgc]; exact hg1 huc
            have hgu2 : g u < d := by rw [← hgd]; exact hg1 hud
            by_cases hnode : ∃ s ∈ F, s ≠ c ∧ s ≠ d ∧ θ s = u
            · obtain ⟨s, hs, h1, h2, h3⟩ := hnode
              have := (hθnode s hs h1 h2).2
              rw [← h3, hg3 s hs]
              linarith
            push Not at hnode
            obtain ⟨t, ht, htu⟩ := hrn hu
            set v := y (l t) with hv
            have e1 : dist (xs n u) (w v) < ε := by have := hval t ht; rwa [htu] at this
            have e2 : |u - v| < ρ := by have := hφ t ht; rwa [htu] at this
            have hvI' : v ∈ Icc (y a) (y b) := hvI t ht
            have hsep : ∀ s ∈ F, s ≠ c → s ≠ d → (v < s ∧ g u < s) ∨ (s < v ∧ s < g u) := by
              intro s hs h1 h2
              obtain ⟨hts1, hts2⟩ := hts s (hFI s hs)
              have hne := hnode s hs h1 h2
              rw [hθint s hs h1 h2] at hne
              rcases lt_or_gt_of_ne hne.symm with hlt | hlt
              · left
                have htt : t < ts s := by
                  by_contra hh
                  have := (hys n).2.1 hts1 ht (not_lt.1 hh)
                  rw [htu] at this; linarith
                have hll : l t < l (ts s) := hl.1 ht hts1 htt
                have hyy : y (l t) < y (l (ts s)) := hym (hlI t ht) (hlI _ hts1) hll
                rw [hts2] at hyy
                refine ⟨hyy, ?_⟩
                have : g u < g (θ s) := hg1 (by rw [hθint s hs h1 h2]; exact hlt)
                rwa [hg3 s hs] at this
              · right
                have htt : ts s < t := by
                  by_contra hh
                  have := (hys n).2.1 ht hts1 (not_lt.1 hh)
                  rw [htu] at this; linarith
                have hll : l (ts s) < l t := hl.1 hts1 ht htt
                have hyy : y (l (ts s)) < y (l t) := hym (hlI _ hts1) (hlI t ht) hll
                rw [hts2] at hyy
                refine ⟨hyy, ?_⟩
                have : g (θ s) < g u := hg1 (by rw [hθint s hs h1 h2]; exact hlt)
                rwa [hg3 s hs] at this
            have hguI : g u ∈ Icc c d := ⟨hgu1.le, hgu2.le⟩
            rw [abs_lt] at e2
            rcases lt_or_ge v c with hvc | hvc
            · have e3 := hγc' (huc.trans hud) v hvI' (by rw [abs_lt]; constructor <;> linarith)
              have e4 : dist (w c) (w (g u)) < ε := by
                refine hFosc c ⟨le_rfl, hcd⟩ (g u) hguI hgu1.le ?_
                intro s hs ⟨hs1, hs2⟩
                by_cases h2 : s = d
                · subst h2; linarith
                rcases hsep s hs (ne_of_gt hs1) h2 with h | h
                · linarith [h.2]
                · linarith [h.1]
              calc dist (xs n u) (w (g u)) ≤ dist (xs n u) (w v) + dist (w v) (w c) + dist (w c) (w (g u)) :=
                    dist_triangle4 _ _ _ _ |>.trans (by rw [add_assoc])
                _ < ε + ε + ε := by linarith
                _ ≤ 4 * ε := by linarith
            rcases lt_or_ge v d with hvd | hvd
            · have hvcd : v ∈ Icc c d := ⟨hvc, hvd.le⟩
              have e3 : dist (w v) (w (g u)) < ε := by
                rcases le_total v (g u) with h | h
                · refine hFosc v hvcd (g u) hguI h ?_
                  intro s hs ⟨hs1, hs2⟩
                  by_cases h1 : s = c
                  · subst h1; linarith
                  by_cases h2 : s = d
                  · subst h2; linarith
                  rcases hsep s hs h1 h2 with h' | h'
                  · linarith [h'.2]
                  · linarith [h'.1]
                · rw [dist_comm]
                  refine hFosc (g u) hguI v hvcd h ?_
                  intro s hs ⟨hs1, hs2⟩
                  by_cases h1 : s = c
                  · subst h1; linarith
                  by_cases h2 : s = d
                  · subst h2; linarith
                  rcases hsep s hs h1 h2 with h' | h'
                  · linarith [h'.1]
                  · linarith [h'.2]
              calc dist (xs n u) (w (g u)) ≤ dist (xs n u) (w v) + dist (w v) (w (g u)) := dist_triangle _ _ _
                _ < ε + ε := add_lt_add e1 e3
                _ ≤ 4 * ε := by linarith
            · by_cases hcont : ContinuousWithinAt z (Icc a b) (inv d)
              · have e3 := hγd' hcont v hvI' (by rw [abs_lt]; constructor <;> linarith)
                set q := max (g u) (d - γd / 2) with hq
                have hq1 : g u ≤ q := le_max_left _ _
                have hq2 : q < d := max_lt hgu2 (by linarith)
                have hqI : q ∈ Icc c d := ⟨hgu1.le.trans hq1, hq2.le⟩
                have e4 : dist (w (g u)) (w q) < ε := by
                  refine hFosc (g u) hguI q hqI hq1 ?_
                  intro s hs ⟨hs1, hs2⟩
                  by_cases h1 : s = c
                  · subst h1; linarith
                  by_cases h2 : s = d
                  · subst h2; linarith
                  rcases hsep s hs h1 h2 with h' | h'
                  · linarith [h'.1, (hF1 s hs).2]
                  · linarith [h'.2]
                have e5 : dist (w q) (w d) < ε := by
                  refine hγd' hcont q (hcdsub hqI) ?_
                  rw [abs_lt]; constructor <;> linarith [le_max_right (g u) (d - γd / 2)]
                calc dist (xs n u) (w (g u)) ≤ dist (xs n u) (w v) + dist (w v) (w d) +
                      dist (w d) (w q) + dist (w q) (w (g u)) := by
                      have := dist_triangle4 (xs n u) (w v) (w d) (w q)
                      have := dist_triangle (xs n u) (w q) (w (g u))
                      linarith
                  _ < ε + ε + ε + ε := by
                      rw [dist_comm (w d), dist_comm (w q) (w (g u))]; linarith
                  _ = 4 * ε := by ring
              · exfalso
                obtain ⟨h1, h2⟩ := hspn hcont
                have hvb : v ≤ y b := hvI'.2
                have hveq : y (l t) = y b := by rw [← hv]; linarith
                have hlt : l t = b := hym.injOn (hlI t ht) hbI hveq
                have htb : t = b := hl.1.injOn ht hbI (by rw [hlt, hlb])
                rw [htb, h2, ← h1] at htu
                linarith
          -- conclude
          have hsup1 : supDist c d g id ≤ ENNReal.ofReal (ε + ρ) := by
            refine iSup₂_le (fun u hu => ?_)
            rw [edist_le_ofReal (by linarith), Real.dist_eq]; exact hb1 u hu
          have hsup2 : supDist c d (xs n) (w ∘ g) ≤ ENNReal.ofReal (4 * ε) := by
            refine iSup₂_le (fun u hu => ?_)
            rw [edist_le_ofReal (by linarith)]; exact (hb2 u hu).le
          calc j1Dist c d (xs n) w ≤ max (supDist c d g id) (supDist c d (xs n) (w ∘ g)) :=
                iInf₂_le g hgT
            _ ≤ ENNReal.ofReal ε0 := by
                refine max_le (hsup1.trans (ENNReal.ofReal_le_ofReal (by linarith)))
                  (hsup2.trans (ENNReal.ofReal_le_ofReal (by linarith)))
            _ ≤ E := hε0E2.le
        have hend : ∀ n, edist (ys n a) (y a) ≤ j1Dist a b (ys n) y ∧
            edist (ys n b) (y b) ≤ j1Dist a b (ys n) y := by
          intro n
          constructor <;> refine le_iInf₂ (fun l hl => ?_) <;> refine le_trans ?_ (le_max_right _ _)
          · refine le_trans ?_ (le_iSup₂_of_le a haI le_rfl)
            simp [Function.comp, (hlfix l hl).1]
          · refine le_trans ?_ (le_iSup₂_of_le b hbI le_rfl)
            simp [Function.comp, (hlfix l hl).2]
        have hJy : J1TendstoOn a b ys y := hyconv.2.2 a b hab subset_rfl
          (Or.inr (Or.inl (isLeast_Icc hab))) (Or.inr (Or.inr (isGreatest_Icc hab)))
        have hya : Tendsto (fun n => ys n a) atTop (𝓝 (y a)) := by
          rw [tendsto_iff_edist_tendsto_0]
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hJy
            (fun _ => zero_le) (fun n => (hend n).1)
        have hyb : Tendsto (fun n => ys n b) atTop (𝓝 (y b)) := by
          rw [tendsto_iff_edist_tendsto_0]
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hJy
            (fun _ => zero_le) (fun n => (hend n).2)
        have hcont2 : ∀ u ∈ Icc (y a) (y b), ContinuousWithinAt (z ∘ inv) (Icc (y a) (y b)) u →
            ContinuousWithinAt z (Icc a b) (inv u) := by
          intro u hu h1
          have h2 : ContinuousWithinAt ((z ∘ inv) ∘ y) (Icc a b) (inv u) :=
            ContinuousWithinAt.comp_of_eq h1 (hyc _ (hinv u hu).1) hymaps (hinv u hu).2
          exact h2.congr (fun t ht => by simp [Function.comp, hinv_y t ht])
            (by simp [Function.comp, hinv_y _ (hinv u hu).1])
        have hza : ContinuousWithinAt z (Icc a b) (inv (y a)) := by
          rw [hinv_y a haI]
          exact (hzc a haI).1.mono (fun t ht => ⟨ht, ht.1⟩)
        refine ⟨⟨fun n => hcadmono _ Ioo_subset_Icc_self _ (hxsI n),
          hcadmono _ Ioo_subset_Icc_self _ hcad, ?_⟩, ?_⟩
        · intro c d hcd hsub hc hd
          have hcI : c ∈ Ioo (y a) (y b) := hsub ⟨le_rfl, hcd⟩
          have hdI : d ∈ Ioo (y a) (y b) := hsub ⟨hcd, le_rfl⟩
          have hcont : ∀ u ∈ Ioo (y a) (y b), (ContinuousWithinAt (z ∘ inv) (Ioo (y a) (y b)) u ∨
              IsEndpoint (Ioo (y a) (y b)) u) → ContinuousWithinAt z (Icc a b) (inv u) := by
            intro u hu h
            rcases h with h | h
            · exact hcont2 u (Ioo_subset_Icc_self hu) (h.mono_of_mem_nhdsWithin
                (mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hu)))
            · exfalso
              rcases h with h | h
              · obtain ⟨w, hw1, hw2⟩ := exists_between h.1.1
                exact absurd (h.2 ⟨hw1, hw2.trans h.1.2⟩) (not_le.2 hw2)
              · obtain ⟨w, hw1, hw2⟩ := exists_between h.1.2
                exact absurd (h.2 ⟨h.1.1.trans hw1, hw2⟩) (not_le.2 hw1)
          refine core c d hcd (hsub.trans Ioo_subset_Icc_self) ?_ (Or.inl (hcont c hcI hc))
            (Or.inl (hcont d hdI hd))
          have h1 : ∀ᶠ n in atTop, ys n a < c := (tendsto_order.1 hya).2 c hcI.1
          have h2 : ∀ᶠ n in atTop, d < ys n b := (tendsto_order.1 hyb).1 d hdI.2
          filter_upwards [h1, h2] with n h1 h2
          exact (Icc_subset_Icc h1.le h2.le).trans (intermediate_value_Icc hab (hys n).1)
        · intro hev
          refine ⟨hxsI, hcad, ?_⟩
          intro c d hcd hsub hc hd
          have hrange : ∀ᶠ n in atTop, Icc c d ⊆ ys n '' Icc a b := by
            filter_upwards [hev] with n hn
            refine hsub.trans ?_
            have := intermediate_value_Icc hab (hys n).1
            rwa [hn.1, hn.2] at this
          have hcc : ContinuousWithinAt z (Icc a b) (inv c) ∨ c = d := by
            rcases hc with h | h | h
            · exact Or.inl (hcont2 c (hsub ⟨le_rfl, hcd⟩) h)
            · left; rw [h.unique (isLeast_Icc hyab)]; exact hza
            · right
              exact le_antisymm hcd ((hsub ⟨hcd, le_rfl⟩).2.trans (h.unique (isGreatest_Icc hyab)).ge)
          have hdd : ContinuousWithinAt z (Icc a b) (inv d) ∨
              (d = y b ∧ ∀ᶠ n in atTop, ys n b = y b) := by
            rcases hd with h | h | h
            · exact Or.inl (hcont2 d (hsub ⟨hcd, le_rfl⟩) h)
            · left; rw [h.unique (isLeast_Icc hyab)]; exact hza
            · exact Or.inr ⟨h.unique (isGreatest_Icc hyab), hev.mono fun n hn => hn.2⟩
          exact core c d hcd hsub hrange hcc hdd
