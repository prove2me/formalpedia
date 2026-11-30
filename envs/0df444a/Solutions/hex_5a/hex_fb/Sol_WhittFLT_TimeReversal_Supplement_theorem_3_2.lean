-- Prove2me | solution 1 for WhittFLT.TimeReversal.Supplement.theorem_3_2
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:37:18.976909+00:00
-- url     : https://prove2.me/submissions/d14946a4-7253-47d5-9f6f-f85fbac66d11

import Mathlib
import Definitions.hex_0a.hex_93.Def_WhittFLT_TimeReversal_Supplement_Operations

open WhittFLT
open WhittFLT.TimeReversal
open WhittFLT.TimeReversal.Supplement

open Set Filter Topology MeasureTheory
open WhittFLT.Composition

theorem solution {S : Type*} [MetricSpace S] [CompleteSpace S] [TopologicalSpace.SeparableSpace S]
    (T₁ T₂ T₃ : Set ℝ) (hT₁ : T₁.OrdConnected) (hT₂ : T₂.OrdConnected)
    (hT₃ : T₃.OrdConnected) (h₂₃ : T₂ ⊆ T₃)
    (xs : ℕ → ℝ → S) (x : ℝ → S) (ys : ℕ → ℝ → ℝ) (y : ℝ → ℝ)
    (hxs : ∀ n, InF T₃ (xs n)) (hx : InF T₃ x)
    (hys : ∀ n, InG T₁ T₂ (ys n)) (hy : InG T₁ T₂ y)
    (hxconv : J1Tendsto T₃ xs x) (hyconv : J1Tendsto T₁ ys y) :
    J1Tendsto T₁ (fun n => xs n ∘ ys n) (x ∘ y) := by
      have hint : ∀ u v : ℝ, (∃ k : ℤ, u = k) → (∃ k : ℤ, v = k) → |u - v| < 1 → u = v := by
        rintro u v ⟨k, rfl⟩ ⟨m, rfl⟩ h
        have h' : |((k - m : ℤ) : ℝ)| < 1 := by push_cast; exact h
        have h'' : |k - m| < 1 := by
          rw [← Int.cast_abs] at h'; exact_mod_cast h'
        have := Int.abs_lt_one_iff.1 h''
        have : k = m := by omega
        rw [this]
      have hright : ∀ g : ℝ → ℝ, InG T₁ T₂ g → ∀ t ∈ T₁, ∃ η > 0, ∀ s ∈ T₁, t ≤ s → s < t + η → g s = g t := by
        intro g hg t ht
        obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.1 (hg.1 t ht).1 1 one_pos
        refine ⟨δ, hδ, fun s hs h1 h2 => ?_⟩
        have := h ⟨hs, h1⟩ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
        exact hint _ _ (hg.2.2.2 s hs) (hg.2.2.2 t ht) (by rwa [Real.dist_eq] at this)
      have hleft : ∀ g : ℝ → ℝ, InG T₁ T₂ g → ∀ t ∈ T₁, ∃ c < t, ∃ L : ℝ, ∀ s ∈ T₁, c < s → s < t → g s = L := by
        intro g hg t ht
        obtain ⟨l, hl⟩ := (hg.1 t ht).2
        obtain ⟨δ, hδ, h⟩ := Metric.tendsto_nhdsWithin_nhds.1 hl (1/2) (by norm_num)
        by_cases hex : ∃ s0 ∈ T₁, t - δ < s0 ∧ s0 < t
        · obtain ⟨s0, hs0, h1, h2⟩ := hex
          refine ⟨t - δ, by linarith, g s0, fun s hs hc ht' => ?_⟩
          have e1 := h ⟨hs, ht'⟩ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
          have e2 := h ⟨hs0, h2⟩ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
          rw [Real.dist_eq] at e1 e2
          apply hint _ _ (hg.2.2.2 s hs) (hg.2.2.2 s0 hs0)
          rw [abs_lt] at e1 e2 ⊢; constructor <;> linarith
        · refine ⟨t - δ, by linarith, 0, fun s hs hc ht' => ?_⟩
          exact absurd ⟨s, hs, hc, ht'⟩ hex
      have hcad : ∀ (g : ℝ → S) (h : ℝ → ℝ), InG T₁ T₂ h → IsCadlagOn T₁ (g ∘ h) := by
        intro g h hh t ht
        constructor
        · obtain ⟨η, hη, hc⟩ := hright h hh t ht
          refine ContinuousWithinAt.congr_of_eventuallyEq (f := fun _ => g (h t)) continuousWithinAt_const ?_ rfl
          apply Filter.eventually_of_mem (inter_mem_nhdsWithin _ (Ioo_mem_nhds (show t - η < t by linarith) (show t < t + η by linarith)))
          rintro s ⟨⟨hs1, hs2⟩, hs3, hs4⟩
          simp only [Function.comp]
          rw [hc s hs1 hs2 hs4]
        · obtain ⟨c, hc, L, hL⟩ := hleft h hh t ht
          refine ⟨g L, tendsto_const_nhds.congr' ?_⟩
          apply Filter.eventually_of_mem (inter_mem_nhdsWithin _ (Ioi_mem_nhds hc))
          rintro s ⟨⟨hs1, hs2⟩, hs3⟩
          simp only [Function.comp]
          rw [hL s hs1 hs3 hs2]
      have hexS : ∀ (a b : ℝ) (fs : ℕ → ℝ → S) (f : ℝ → S), J1TendstoOn a b fs f → ∀ ε > 0, ∀ δ > 0,
          ∀ᶠ n in atTop, ∃ l : ℝ → ℝ, IsTimeChange a b l ∧ (∀ t ∈ Icc a b, |l t - t| < δ) ∧
            ∀ t ∈ Icc a b, dist (fs n t) (f (l t)) < ε := by
        intro a b fs f hc ε hε δ hδ
        have hr : (0:ENNReal) < ENNReal.ofReal (min ε δ) := by
          simp only [ENNReal.ofReal_pos]; exact lt_min hε hδ
        filter_upwards [hc.eventually (gt_mem_nhds hr)] with n hn
        unfold j1Dist at hn
        obtain ⟨l, hl⟩ := iInf_lt_iff.1 hn
        obtain ⟨hl1, hl2⟩ := iInf_lt_iff.1 hl
        refine ⟨l, hl1, fun t ht => ?_, fun t ht => ?_⟩
        · have h1 : edist (l t) (id t) ≤ supDist a b l id :=
            le_iSup₂ (f := fun t (_ : t ∈ Icc a b) => edist (l t) (id t)) t ht
          have h2 := lt_of_le_of_lt (h1.trans (le_max_left _ _)) hl2
          rw [edist_lt_ofReal, Real.dist_eq] at h2
          exact lt_of_lt_of_le h2 (min_le_right _ _)
        · have h1 : edist (fs n t) ((f ∘ l) t) ≤ supDist a b (fs n) (f ∘ l) :=
            le_iSup₂ (f := fun t (_ : t ∈ Icc a b) => edist (fs n t) ((f ∘ l) t)) t ht
          have h2 := lt_of_le_of_lt (h1.trans (le_max_right _ _)) hl2
          rw [edist_lt_ofReal] at h2
          exact lt_of_lt_of_le h2 (min_le_left _ _)
      have hexR : ∀ (a b : ℝ) (fs : ℕ → ℝ → ℝ) (f : ℝ → ℝ), J1TendstoOn a b fs f → ∀ ε > 0, ∀ δ > 0,
          ∀ᶠ n in atTop, ∃ l : ℝ → ℝ, IsTimeChange a b l ∧ (∀ t ∈ Icc a b, |l t - t| < δ) ∧
            ∀ t ∈ Icc a b, dist (fs n t) (f (l t)) < ε := by
        intro a b fs f hc ε hε δ hδ
        have hr : (0:ENNReal) < ENNReal.ofReal (min ε δ) := by
          simp only [ENNReal.ofReal_pos]; exact lt_min hε hδ
        filter_upwards [hc.eventually (gt_mem_nhds hr)] with n hn
        unfold j1Dist at hn
        obtain ⟨l, hl⟩ := iInf_lt_iff.1 hn
        obtain ⟨hl1, hl2⟩ := iInf_lt_iff.1 hl
        refine ⟨l, hl1, fun t ht => ?_, fun t ht => ?_⟩
        · have h1 : edist (l t) (id t) ≤ supDist a b l id :=
            le_iSup₂ (f := fun t (_ : t ∈ Icc a b) => edist (l t) (id t)) t ht
          have h2 := lt_of_le_of_lt (h1.trans (le_max_left _ _)) hl2
          rw [edist_lt_ofReal, Real.dist_eq] at h2
          exact lt_of_lt_of_le h2 (min_le_right _ _)
        · have h1 : edist (fs n t) ((f ∘ l) t) ≤ supDist a b (fs n) (f ∘ l) :=
            le_iSup₂ (f := fun t (_ : t ∈ Icc a b) => edist (fs n t) ((f ∘ l) t)) t ht
          have h2 := lt_of_le_of_lt (h1.trans (le_max_right _ _)) hl2
          rw [edist_lt_ofReal] at h2
          exact lt_of_lt_of_le h2 (min_le_left _ _)
      have hmapsI : ∀ a b l, IsTimeChange a b l → ∀ t ∈ Icc a b, l t ∈ Icc a b := by
        intro a b l hl t ht
        rw [← hl.2.2]; exact mem_image_of_mem l ht
      have hlb : ∀ a b l, a ≤ b → IsTimeChange a b l → l b = b := by
        intro a b l hab hl
        have hb : b ∈ l '' Icc a b := by rw [hl.2.2]; exact ⟨hab, le_rfl⟩
        obtain ⟨u, hu, hlu⟩ := hb
        rcases eq_or_lt_of_le hu.2 with h | h
        · subst h; exact hlu
        · have h1 := hl.1 hu ⟨hab, le_rfl⟩ h
          have h2 := (hmapsI a b l hl b ⟨hab, le_rfl⟩).2
          linarith
      have hnonint : ∀ (k : ℤ) (t : ℝ), (k:ℝ) < t → t < k + 1 → ¬ ∃ m : ℤ, t = m := by
        rintro k t h1 h2 ⟨m, rfl⟩
        have : k < m := by exact_mod_cast h1
        have : m < k + 1 := by exact_mod_cast h2
        omega
      have hcontF : ∀ g : ℝ → S, InF T₃ g → ∀ (k : ℤ) (t : ℝ), t ∈ T₃ → (k:ℝ) < t → t < k + 1 →
          ContinuousWithinAt g T₃ t := by
        intro g hg k t ht h1 h2
        by_contra hc
        exact hnonint k t h1 h2 (hg.2 t ⟨ht, hc⟩)
      have hxk : ∀ k : ℤ, (k:ℝ) ∈ T₃ → Tendsto (fun n => xs n k) atTop (𝓝 (x k)) := by
        intro k hk
        rw [Metric.tendsto_nhds]
        intro ε hε
        set e := ε / 6 with he
        have hepos : 0 < e := by positivity
        by_cases hg : IsGreatest T₃ k
        · have hJ := hxconv.2.2 k k le_rfl (by intro u hu; rw [Icc_self] at hu; rw [hu]; exact hk)
            (Or.inr (Or.inr hg)) (Or.inr (Or.inr hg))
          filter_upwards [hexS k k xs x hJ e hepos 1 one_pos] with n hn
          obtain ⟨l, hl, -, hd⟩ := hn
          have hlk := hlb k k l le_rfl hl
          have := hd k ⟨le_rfl, le_rfl⟩
          rw [hlk] at this; linarith
        · obtain ⟨s, hs, hks⟩ : ∃ s ∈ T₃, (k:ℝ) < s := by
            by_contra hc; push_neg at hc; exact hg ⟨hk, fun s hs => hc s hs⟩
          set b₀ := min s ((k:ℝ) + 1/2) with hb₀
          have hkb : (k:ℝ) < b₀ := lt_min hks (by linarith)
          have hb₀s : b₀ ≤ s := min_le_left _ _
          have hb₀k : b₀ ≤ (k:ℝ) + 1/2 := min_le_right _ _
          have hb₀T : b₀ ∈ T₃ := hT₃.out hk hs ⟨hkb.le, hb₀s⟩
          have hb₀c : ContinuousWithinAt x T₃ b₀ := hcontF x hx k b₀ hb₀T hkb (by linarith)
          obtain ⟨a₀, ha₀k, ha₀T, ha₀c⟩ : ∃ a₀ ≤ (k:ℝ), a₀ ∈ T₃ ∧
              (ContinuousWithinAt x T₃ a₀ ∨ IsEndpoint T₃ a₀) := by
            by_cases hl : IsLeast T₃ k
            · exact ⟨k, le_rfl, hk, Or.inr (Or.inl hl)⟩
            · obtain ⟨s', hs', hks'⟩ : ∃ s ∈ T₃, s < (k:ℝ) := by
                by_contra hc; push_neg at hc; exact hl ⟨hk, fun s hs => hc s hs⟩
              refine ⟨max s' ((k:ℝ) - 1/2), max_le hks'.le (by linarith),
                hT₃.out hs' hk ⟨le_max_left _ _, max_le hks'.le (by linarith)⟩, Or.inl ?_⟩
              refine hcontF x hx (k - 1) _ (hT₃.out hs' hk ⟨le_max_left _ _, max_le hks'.le (by linarith)⟩) ?_ ?_
              · push_cast; exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
              · push_cast; exact max_lt (by linarith) (by linarith)
          have hIT : Icc a₀ b₀ ⊆ T₃ := hT₃.out ha₀T hb₀T
          have hJ := hxconv.2.2 a₀ b₀ (by linarith) hIT ha₀c (Or.inl hb₀c)
          obtain ⟨lv, hlv⟩ := (hx.1 k hk).2
          obtain ⟨δ1, hδ1, h1⟩ := Metric.tendsto_nhdsWithin_nhds.1 hlv e hepos
          obtain ⟨δ2, hδ2, h2⟩ := Metric.continuousWithinAt_iff.1 (hx.1 k hk).1 e hepos
          set d := min (min δ1 δ2) (b₀ - k) with hd
          have hdpos : 0 < d := lt_min (lt_min hδ1 hδ2) (by linarith)
          have hd1 : d ≤ δ1 := (min_le_left _ _).trans (min_le_left _ _)
          have hd2 : d ≤ δ2 := (min_le_left _ _).trans (min_le_right _ _)
          have hd3 : d ≤ b₀ - k := min_le_right _ _
          filter_upwards [hexS a₀ b₀ xs x hJ e hepos (d/2) (by positivity)] with n hn
          obtain ⟨l, hl, hlt, hdl⟩ := hn
          -- key: for t ∈ [k, k + d/2], x (l t) is near lv or near x k
          have hkey : ∀ t ∈ Icc (k:ℝ) (k + d/2), (l t < k ∧ dist (x (l t)) lv < e) ∨
              (k ≤ l t ∧ dist (x (l t)) (x k) < e) := by
            intro t ht
            have htI : t ∈ Icc a₀ b₀ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
            have hlT : l t ∈ T₃ := hIT (hmapsI _ _ _ hl t htI)
            have hlt' := hlt t htI
            rw [abs_lt] at hlt'
            rcases lt_or_ge (l t) k with hlk | hlk
            · left; refine ⟨hlk, h1 ⟨hlT, hlk⟩ ?_⟩
              rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1]
            · right; refine ⟨hlk, h2 ⟨hlT, hlk⟩ ?_⟩
              rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.2]
          have hkI : (k:ℝ) ∈ Icc a₀ b₀ := ⟨ha₀k, hkb.le⟩
          by_cases hsep : dist lv (x k) < 4 * e
          · have hA := hdl k hkI
            rcases hkey k ⟨le_rfl, by linarith⟩ with ⟨-, hB⟩ | ⟨-, hB⟩
            · calc dist (xs n k) (x k) ≤ dist (xs n k) (x (l k)) + dist (x (l k)) lv + dist lv (x k) :=
                    dist_triangle4 _ _ _ _
                _ < e + e + 4 * e := by linarith
                _ = ε := by rw [he]; ring
            · calc dist (xs n k) (x k) ≤ dist (xs n k) (x (l k)) + dist (x (l k)) (x k) :=
                    dist_triangle _ _ _
                _ < e + e := by linarith
                _ < ε := by rw [he]; linarith
          · push_neg at hsep
            have hcont : ContinuousOn (xs n) (Icc (k:ℝ) (k + d/2)) := by
              intro t ht
              have htT : t ∈ T₃ := hIT ⟨by linarith [ht.1], by linarith [ht.2]⟩
              rcases eq_or_lt_of_le ht.1 with h | h
              · rw [← h]
                exact ((hxs n).1 k hk).1.mono (fun u hu =>
                  ⟨hIT ⟨by linarith [hu.1], by linarith [hu.2]⟩, hu.1⟩)
              · exact (hcontF (xs n) (hxs n) k t htT h (by linarith [ht.2])).mono
                  (fun u hu => hIT ⟨by linarith [hu.1], by linarith [hu.2]⟩)
            have hpre := isPreconnected_Icc.image _ hcont
            have hsub : xs n '' Icc (k:ℝ) (k + d/2) ⊆ Metric.ball lv (2 * e) ∪ Metric.ball (x k) (2 * e) := by
              rintro _ ⟨t, ht, rfl⟩
              have htI : t ∈ Icc a₀ b₀ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
              have hA := hdl t htI
              rcases hkey t ht with ⟨-, hB⟩ | ⟨-, hB⟩
              · left; rw [Metric.mem_ball]
                calc dist (xs n t) lv ≤ dist (xs n t) (x (l t)) + dist (x (l t)) lv := dist_triangle _ _ _
                  _ < 2 * e := by linarith
              · right; rw [Metric.mem_ball]
                calc dist (xs n t) (x k) ≤ dist (xs n t) (x (l t)) + dist (x (l t)) (x k) := dist_triangle _ _ _
                  _ < 2 * e := by linarith
            have hdisj : Disjoint (Metric.ball lv (2 * e)) (Metric.ball (x k) (2 * e)) :=
              Metric.ball_disjoint_ball (by linarith)
            have hne : (xs n '' Icc (k:ℝ) (k + d/2) ∩ Metric.ball (x k) (2 * e)).Nonempty := by
              have htI : (k:ℝ) + d/2 ∈ Icc (k:ℝ) (k + d/2) := ⟨by linarith, le_rfl⟩
              refine ⟨xs n (k + d/2), mem_image_of_mem _ htI, ?_⟩
              have htI' : (k:ℝ) + d/2 ∈ Icc a₀ b₀ := ⟨by linarith, by linarith⟩
              have hA := hdl _ htI'
              have hlt' := hlt _ htI'
              rw [abs_lt] at hlt'
              rcases hkey _ htI with ⟨hB1, -⟩ | ⟨-, hB⟩
              · exfalso; linarith
              · rw [Metric.mem_ball]
                calc dist (xs n (k + d/2)) (x k) ≤ dist (xs n (k + d/2)) (x (l (k + d/2))) +
                      dist (x (l (k + d/2))) (x k) := dist_triangle _ _ _
                  _ < 2 * e := by linarith
            have hfin := hpre.subset_right_of_subset_union Metric.isOpen_ball Metric.isOpen_ball hdisj hsub hne
              (mem_image_of_mem _ (show (k:ℝ) ∈ Icc (k:ℝ) (k + d/2) from ⟨le_rfl, by linarith⟩))
            rw [Metric.mem_ball] at hfin
            linarith
      have hloc : ∀ t ∈ T₁, ContinuousWithinAt (x ∘ y) T₁ t →
          ∃ η > 0, ∀ s ∈ T₁, |s - t| < η → x (y s) = x (y t) := by
        intro t ht hc
        obtain ⟨η1, hη1, hr⟩ := hright y hy t ht
        obtain ⟨c, hct, L, hL⟩ := hleft y hy t ht
        refine ⟨min η1 (t - c), lt_min hη1 (by linarith), fun s hs hst => ?_⟩
        have hst1 := lt_of_lt_of_le hst (min_le_left _ _)
        have hst2 := lt_of_lt_of_le hst (min_le_right _ _)
        rw [abs_lt] at hst1 hst2
        rcases le_or_gt t s with h | h
        · rw [hr s hs h (by linarith)]
        · rw [hL s hs (by linarith) h]
          apply eq_of_forall_dist_le
          intro ε hε
          obtain ⟨δ, hδ, hd⟩ := Metric.continuousWithinAt_iff.1 hc ε hε
          set s' := max s (t - δ/2)
          have hs'T : s' ∈ T₁ := hT₁.out hs ht ⟨le_max_left _ _, max_le h.le (by linarith)⟩
          have h1 : s < s' ∨ s = s' := (le_max_left s (t - δ/2)).lt_or_eq
          have hs'c : c < s' := lt_of_lt_of_le (by linarith) (le_max_left _ _)
          have hs't : s' < t := max_lt h (by linarith)
          have := hd hs'T (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [le_max_right s (t - δ/2)])
          simp only [Function.comp] at this
          rw [hL s' hs'T hs'c hs't] at this
          exact this.le
      refine ⟨fun n => hcad (xs n) (ys n) (hys n), hcad x y hy, ?_⟩
      intro a b hab hsub ha hb
      have haT : a ∈ T₁ := hsub ⟨le_rfl, hab⟩
      have hbT : b ∈ T₁ := hsub ⟨hab, le_rfl⟩
      -- a-side
      obtain ⟨a', ha'a, ha'T, ha'c, ηa, hηa, hPa⟩ : ∃ a' ≤ a, a' ∈ T₁ ∧
          (ContinuousWithinAt y T₁ a' ∨ IsEndpoint T₁ a') ∧
          ∃ ηa > 0, ∀ s ∈ T₁, a' ≤ s → |s - a| < ηa → x (y s) = x (y a) := by
        by_cases hae : IsEndpoint T₁ a
        · obtain ⟨η1, hη1, hr⟩ := hright y hy a haT
          refine ⟨a, le_rfl, haT, Or.inr hae, η1, hη1, fun s hs has hsa => ?_⟩
          rw [abs_lt] at hsa
          rw [hr s hs has (by linarith)]
        · have hfc := ha.resolve_right hae
          obtain ⟨η, hη, hl⟩ := hloc a haT hfc
          obtain ⟨s0, hs0, hs0a⟩ : ∃ s ∈ T₁, s < a := by
            by_contra hc; push_neg at hc; exact hae (Or.inl ⟨haT, fun s hs => hc s hs⟩)
          obtain ⟨c, hca, L, hL⟩ := hleft y hy a haT
          set a' := (max s0 c + a) / 2 with ha'
          have hm : max s0 c < a := max_lt hs0a hca
          have h1 : a' < a := by rw [ha']; linarith
          have h2 : max s0 c < a' := by rw [ha']; linarith
          have h3 : a' ∈ T₁ := hT₁.out hs0 haT ⟨by linarith [le_max_left s0 c], h1.le⟩
          refine ⟨a', h1.le, h3, Or.inl ?_, η, hη, fun s hs _ hsa => hl s hs hsa⟩
          refine ContinuousWithinAt.congr_of_eventuallyEq (f := fun _ => L) continuousWithinAt_const ?_
            (hL a' h3 (by linarith [le_max_right s0 c]) h1)
          apply Filter.eventually_of_mem (inter_mem_nhdsWithin _ (Ioo_mem_nhds
            (show max s0 c < a' from h2) h1))
          rintro s ⟨hs1, hs2, hs3⟩
          exact hL s hs1 (by linarith [le_max_right s0 c]) hs3
      -- b-side
      obtain ⟨b', hbb', hb'T, hb'c, ηb, hηb, hPb⟩ : ∃ b', b ≤ b' ∧ b' ∈ T₁ ∧
          (ContinuousWithinAt y T₁ b' ∨ IsEndpoint T₁ b') ∧
          ∃ ηb > 0, ∀ s1 ∈ T₁, ∀ s2 ∈ T₁, s1 ≤ b' → s2 ≤ b' → |s1 - b| < ηb → |s2 - b| < ηb →
            (s1 = b' ↔ s2 = b') → x (y s1) = x (y s2) := by
        by_cases hbe : IsEndpoint T₁ b
        · obtain ⟨c, hcb, L, hL⟩ := hleft y hy b hbT
          refine ⟨b, le_rfl, hbT, Or.inr hbe, b - c, by linarith, fun s1 hs1 s2 hs2 h1 h2 h3 h4 hiff => ?_⟩
          rcases eq_or_lt_of_le h1 with e1 | e1
          · rw [e1, hiff.1 e1]
          · have e2 : s2 < b := lt_of_le_of_ne h2 (fun h => e1.ne (hiff.2 h))
            rw [abs_lt] at h3 h4
            rw [hL s1 hs1 (by linarith) e1, hL s2 hs2 (by linarith) e2]
        · have hfc := hb.resolve_right hbe
          obtain ⟨η, hη, hl⟩ := hloc b hbT hfc
          obtain ⟨s0, hs0, hs0b⟩ : ∃ s ∈ T₁, b < s := by
            by_contra hc; push_neg at hc; exact hbe (Or.inr ⟨hbT, fun s hs => hc s hs⟩)
          obtain ⟨η1, hη1, hr⟩ := hright y hy b hbT
          set m := min (min η1 η) (s0 - b) with hm
          have hmpos : 0 < m := lt_min (lt_min hη1 hη) (by linarith)
          have hm1 : m ≤ η1 := (min_le_left _ _).trans (min_le_left _ _)
          have hm2 : m ≤ η := (min_le_left _ _).trans (min_le_right _ _)
          have hm3 : m ≤ s0 - b := min_le_right _ _
          have h3 : b + m/2 ∈ T₁ := hT₁.out hbT hs0 ⟨by linarith, by linarith⟩
          refine ⟨b + m/2, by linarith, h3, Or.inl ?_, m/2, by linarith,
            fun s1 hs1 s2 hs2 _ _ h3' h4' _ => ?_⟩
          · refine ContinuousWithinAt.congr_of_eventuallyEq (f := fun _ => y b) continuousWithinAt_const ?_
              (hr _ h3 (by linarith) (by linarith))
            apply Filter.eventually_of_mem (inter_mem_nhdsWithin _ (Ioo_mem_nhds
              (show b < b + m/2 by linarith) (show b + m/2 < b + η1 by linarith)))
            rintro s ⟨hs1, hs2, hs3⟩
            exact hr s hs1 hs2.le hs3
          · rw [hl s1 hs1 (by rw [abs_lt] at h3' ⊢; constructor <;> linarith),
              hl s2 hs2 (by rw [abs_lt] at h4' ⊢; constructor <;> linarith)]
      have ha'b' : a' ≤ b' := by linarith
      have hIT : Icc a' b' ⊆ T₁ := hT₁.out ha'T hb'T
      have hJy := hyconv.2.2 a' b' ha'b' hIT ha'c hb'c
      -- uniform convergence of xs n ∘ y on [a', b']
      have hH : ∀ ε > 0, ∀ᶠ n in atTop, ∀ s ∈ Icc a' b', dist (xs n (y s)) (x (y s)) < ε := by
        intro ε hε
        obtain ⟨ka, hka⟩ := hy.2.2.2 a' ha'T
        obtain ⟨kb, hkb⟩ := hy.2.2.2 b' hb'T
        have hall : ∀ m ∈ Finset.Icc ka kb, ∀ᶠ n in atTop, dist (xs n m) (x m) < ε := by
          intro m hm
          rw [Finset.mem_Icc] at hm
          have h1 : (ka:ℝ) ≤ m := by exact_mod_cast hm.1
          have h2 : (m:ℝ) ≤ kb := by exact_mod_cast hm.2
          have hmT : (m:ℝ) ∈ T₂ := hT₂.out (hka ▸ hy.2.2.1 ha'T) (hkb ▸ hy.2.2.1 hb'T)
            ⟨hka ▸ h1, hkb ▸ h2⟩
          exact (Metric.tendsto_nhds.1 (hxk m (h₂₃ hmT))) ε hε
        filter_upwards [(Filter.eventually_all_finset _).2 hall] with n hn
        intro s hs
        obtain ⟨m, hm⟩ := hy.2.2.2 s (hIT hs)
        have h1 : y a' ≤ y s := hy.2.1 ha'T (hIT hs) hs.1
        have h2 : y s ≤ y b' := hy.2.1 (hIT hs) hb'T hs.2
        rw [hm, hka] at h1; rw [hm, hkb] at h2
        rw [hm]
        exact hn m (Finset.mem_Icc.2 ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩)
      rw [J1TendstoOn, ENNReal.tendsto_nhds_zero]
      intro ε hε
      obtain ⟨r, hr0, hr1, hr2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
      have hr : 0 < r := by simpa using hr1
      set η := min ηa ηb with hη
      have hηpos : 0 < η := lt_min hηa hηb
      set δ := min (η / 3) r with hδ
      have hδpos : 0 < δ := lt_min (by linarith) hr
      have hδη : δ ≤ η / 3 := min_le_left _ _
      have hδr : δ ≤ r := min_le_right _ _
      have hηa' : η ≤ ηa := min_le_left _ _
      have hηb' : η ≤ ηb := min_le_right _ _
      filter_upwards [hexR a' b' ys y hJy 1 one_pos δ hδpos, hH (r/2) (by linarith)] with n hn hHn
      obtain ⟨l, hl, hlt, hld⟩ := hn
      have hsubI : Icc a b ⊆ Icc a' b' := Icc_subset_Icc ha'a hbb'
      set μ : ℝ → ℝ := fun t => max (max (a + (t - a)/2) (b + 2*(t - b)))
        (min (min (a + 2*(t - a)) (b + (t - b)/2)) (l t)) with hμdef
      have hμa : μ a = a := by
        simp only [hμdef]
        apply le_antisymm
        · exact max_le (max_le (by linarith) (by linarith)) ((min_le_left _ _).trans (min_le_left _ _) |>.trans (by linarith))
        · exact (le_max_left _ _).trans' (le_max_left _ _) |>.trans' (by linarith)
      have hμb : μ b = b := by
        simp only [hμdef]
        apply le_antisymm
        · exact max_le (max_le (by linarith) (by linarith)) ((min_le_left _ _).trans (min_le_right _ _) |>.trans (by linarith))
        · exact (le_max_left _ _).trans' (le_max_right _ _) |>.trans' (by linarith)
      have hμmono : StrictMonoOn μ (Icc a b) := by
        intro s hs t ht hst
        simp only [hμdef]
        exact max_lt_max (max_lt_max (by linarith) (by linarith))
          (min_lt_min (min_lt_min (by linarith) (by linarith)) (hl.1 (hsubI hs) (hsubI ht) hst))
      have hμcont : ContinuousOn μ (Icc a b) := by
        simp only [hμdef]
        exact ContinuousOn.sup (ContinuousOn.sup (by fun_prop) (by fun_prop))
          (ContinuousOn.inf (by fun_prop) (hl.2.1.mono hsubI))
      have hμmaps : ∀ t ∈ Icc a b, μ t ∈ Icc a b := by
        intro t ht
        refine ⟨?_, ?_⟩
        · rw [← hμa]; exact hμmono.monotoneOn ⟨le_rfl, hab⟩ ht ht.1
        · rw [← hμb]; exact hμmono.monotoneOn ht ⟨hab, le_rfl⟩ ht.2
      have hμtc : IsTimeChange a b μ := by
        refine ⟨hμmono, hμcont, ?_⟩
        apply Subset.antisymm
        · rintro _ ⟨t, ht, rfl⟩; exact hμmaps t ht
        · have := intermediate_value_Icc hab hμcont
          rwa [hμa, hμb] at this
      have hμt : ∀ t ∈ Icc a b, |μ t - t| < δ := by
        intro t ht
        have hl1 := hlt t (hsubI ht)
        rw [abs_lt] at hl1 ⊢
        have ht1 := ht.1; have ht2 := ht.2
        constructor
        · have : t - δ < min (min (a + 2*(t - a)) (b + (t - b)/2)) (l t) :=
            lt_min (lt_min (by linarith) (by linarith)) (by linarith)
          have h2 : min (min (a + 2*(t - a)) (b + (t - b)/2)) (l t) ≤ μ t := le_max_right _ _
          linarith
        · have : max (max (a + (t - a)/2) (b + 2*(t - b))) (l t) < t + δ :=
            max_lt (max_lt (by linarith) (by linarith)) (by linarith)
          have h2 : μ t ≤ max (max (a + (t - a)/2) (b + 2*(t - b))) (l t) :=
            max_le_max le_rfl (min_le_right _ _)
          linarith
      have hcase : ∀ t ∈ Icc a b, (t < a + 2*δ ∨ b - 2*δ < t) ∨ μ t = l t := by
        intro t ht
        by_contra hc
        push_neg at hc
        obtain ⟨⟨h1, h2⟩, h3⟩ := hc
        apply h3
        have hl1 := hlt t (hsubI ht)
        rw [abs_lt] at hl1
        simp only [hμdef]
        rw [min_eq_right (le_min (by linarith) (by linarith)), max_eq_right (max_le (by linarith) (by linarith))]
      have hlb' : ∀ t ∈ Icc a' b', (l t = b' ↔ t = b') := by
        intro t ht
        have e := hlb a' b' l ha'b' hl
        constructor
        · intro h
          by_contra hne
          have := hl.1 ht ⟨ha'b', le_rfl⟩ (lt_of_le_of_ne ht.2 hne)
          linarith
        · intro h; rw [h, e]
      have hμb' : ∀ t ∈ Icc a b, (μ t = b' ↔ t = b') := by
        intro t ht
        constructor
        · intro h
          have h1 := (hμmaps t ht).2
          have hbb : b = b' := le_antisymm hbb' (h ▸ h1)
          subst hbb
          by_contra hne
          have := hμmono ht ⟨hab, le_rfl⟩ (lt_of_le_of_ne ht.2 hne)
          linarith
        · intro h
          have hbb : b = b' := le_antisymm hbb' (h ▸ ht.2)
          rw [h, ← hbb, hμb]
      have hval : ∀ t ∈ Icc a b, x (y (μ t)) = x (y (l t)) := by
        intro t ht
        have hμ1 := hμt t ht
        have hl1 := hlt t (hsubI ht)
        have hμI := hsubI (hμmaps t ht)
        have hlI := hmapsI _ _ _ hl t (hsubI ht)
        rw [abs_lt] at hμ1 hl1
        rcases hcase t ht with (h | h) | h
        · rw [hPa _ (hIT hμI) hμI.1 (by rw [abs_lt]; constructor <;> linarith [ht.1, (hμmaps t ht).1]),
            hPa _ (hIT hlI) hlI.1 (by rw [abs_lt]; constructor <;> linarith [ht.1])]
        · exact hPb _ (hIT hμI) _ (hIT hlI) hμI.2 hlI.2
            (by rw [abs_lt]; constructor <;> linarith [ht.2, (hμmaps t ht).2])
            (by rw [abs_lt]; constructor <;> linarith [ht.2])
            ((hμb' t ht).trans (hlb' t (hsubI ht)).symm)
        · rw [h]
      have hfin : max (supDist a b μ id) (supDist a b (fun t => xs n (ys n t)) ((x ∘ y) ∘ μ)) ≤
          ENNReal.ofReal r := by
        apply max_le
        · apply iSup₂_le
          intro t ht
          rw [edist_le_ofReal hr.le, Real.dist_eq]
          exact (hμt t ht).le.trans hδr
        · apply iSup₂_le
          intro t ht
          rw [edist_le_ofReal hr.le]
          have hyeq : ys n t = y (l t) := by
            apply hint _ _ ((hys n).2.2.2 t (hsub ht)) (hy.2.2.2 _ (hIT (hmapsI _ _ _ hl t (hsubI ht))))
            have := hld t (hsubI ht)
            rwa [Real.dist_eq] at this
          simp only [Function.comp]
          rw [hyeq, hval t ht]
          have := hHn (l t) (hmapsI _ _ _ hl t (hsubI ht))
          linarith
      calc j1Dist a b ((fun n => xs n ∘ ys n) n) (x ∘ y)
          ≤ max (supDist a b μ id) (supDist a b (fun t => xs n (ys n t)) ((x ∘ y) ∘ μ)) :=
            iInf₂_le μ hμtc
        _ ≤ ENNReal.ofReal r := hfin
        _ ≤ ε := hr2.le
