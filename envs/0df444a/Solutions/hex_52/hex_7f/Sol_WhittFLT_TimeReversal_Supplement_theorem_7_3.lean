-- Prove2me | solution 1 for WhittFLT.TimeReversal.Supplement.theorem_7_3
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:39:48.668825+00:00
-- url     : https://prove2.me/submissions/cc0649a7-1d43-4567-acef-e419c1d56cf6

import Mathlib
import Definitions.hex_75.hex_c1.Def_WhittFLT_FirstPassage_FirstPassage

open WhittFLT

open Set Filter Topology MeasureTheory
open WhittFLT.Composition

theorem solution (xs : ℕ → ℝ → ℝ) (x : ℝ → ℝ) (cs : ℕ → ℝ)
    (hc : Tendsto cs atTop atTop) (hxs : ∀ n, WhittFLT.FirstPassage.InE (xs n))
    (hjump : WhittFLT.Reflection.NoPosJump (Ici 0) x) (hzero : x 0 = 0)
    (hconv : J1Tendsto (Ici 0) (fun n t => cs n * (xs n t - t)) x) :
    J1Tendsto (Ici 0)
      (fun n t => cs n * (WhittFLT.FirstPassage.firstPassage (xs n) t - t)) (fun t => -x t) := by
        have hne : ∀ n (t : ℝ), ({s | 0 ≤ s ∧ t < xs n s} : Set ℝ).Nonempty := by
          intro n t
          have h := (hxs n).2.1
          rw [not_bddAbove_iff] at h
          obtain ⟨_, ⟨s, hs, rfl⟩, hlt⟩ := h t
          exact ⟨s, hs, hlt⟩
        have hbdd : ∀ n (t : ℝ), BddBelow ({s | 0 ≤ s ∧ t < xs n s} : Set ℝ) :=
          fun n t => ⟨0, fun s hs => hs.1⟩
        have hmono : ∀ n, Monotone (WhittFLT.FirstPassage.firstPassage (xs n)) := by
          intro n t t' htt'
          unfold WhittFLT.FirstPassage.firstPassage
          apply csInf_le_csInf (hbdd n t) (hne n t')
          intro s hs
          exact ⟨hs.1, lt_of_le_of_lt htt' hs.2⟩
        have hright : ∀ n (t : ℝ), ContinuousWithinAt (WhittFLT.FirstPassage.firstPassage (xs n)) (Ici t) t := by
          intro n t
          rw [Metric.continuousWithinAt_iff]
          intro ε hε
          obtain ⟨s, hs, hslt⟩ := exists_lt_of_csInf_lt (hne n t)
            (show sInf {s | 0 ≤ s ∧ t < xs n s} < sInf {s | 0 ≤ s ∧ t < xs n s} + ε by linarith)
          refine ⟨xs n s - t, by linarith [hs.2], ?_⟩
          intro t' ht' hdist
          have h1 : WhittFLT.FirstPassage.firstPassage (xs n) t ≤ WhittFLT.FirstPassage.firstPassage (xs n) t' :=
            hmono n ht'
          have h2 : WhittFLT.FirstPassage.firstPassage (xs n) t' ≤ s := by
            unfold WhittFLT.FirstPassage.firstPassage
            apply csInf_le (hbdd n t')
            rw [Real.dist_eq, abs_lt] at hdist
            exact ⟨hs.1, by linarith⟩
          unfold WhittFLT.FirstPassage.firstPassage at h1 h2 ⊢
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith
        have hcad : ∀ n, IsCadlagOn (Ici 0)
            (fun t => cs n * (WhittFLT.FirstPassage.firstPassage (xs n) t - t)) := by
          intro n t _
          constructor
          · apply ContinuousWithinAt.mul continuousWithinAt_const
            apply ContinuousWithinAt.sub _ continuousWithinAt_id
            exact (hright n t).mono inter_subset_right
          · refine ⟨cs n * (sSup (WhittFLT.FirstPassage.firstPassage (xs n) '' Iio t) - t), ?_⟩
            have := (hmono n).tendsto_nhdsLT t
            have h2 : Tendsto (fun s => cs n * (WhittFLT.FirstPassage.firstPassage (xs n) s - s)) (𝓝[<] t)
                (𝓝 (cs n * (sSup (WhittFLT.FirstPassage.firstPassage (xs n) '' Iio t) - t))) :=
              (this.sub (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)).const_mul _
            exact h2.mono_left (nhdsWithin_mono _ inter_subset_right)
        have hcadx : IsCadlagOn (Ici 0) (fun t => -x t) := by
          intro t ht
          obtain ⟨h1, l, hl⟩ := hconv.2.1 t ht
          exact ⟨h1.neg, -l, hl.neg⟩
        have hfp0 : ∀ n (t : ℝ), 0 ≤ WhittFLT.FirstPassage.firstPassage (xs n) t :=
          fun n t => le_csInf (hne n t) (fun s hs => hs.1)
        have hbefore : ∀ n (t s : ℝ), 0 ≤ s → s < WhittFLT.FirstPassage.firstPassage (xs n) t →
            xs n s ≤ t := by
          intro n t s hs hlt
          by_contra h
          push Not at h
          exact absurd (csInf_le (hbdd n t) ⟨hs, h⟩) (not_le.mpr hlt)
        have hat : ∀ n (t : ℝ), t ≤ xs n (WhittFLT.FirstPassage.firstPassage (xs n) t) := by
          intro n t
          set s0 := WhittFLT.FirstPassage.firstPassage (xs n) t with hs0
          by_contra h
          push Not at h
          have hc := ((hxs n).1 s0 (hfp0 n t)).1
          rw [Metric.continuousWithinAt_iff] at hc
          obtain ⟨δ, hδ, hδ'⟩ := hc (t - xs n s0) (by linarith)
          obtain ⟨s, hs, hslt⟩ := exists_lt_of_csInf_lt (hne n t)
            (show sInf {s | 0 ≤ s ∧ t < xs n s} < sInf {s | 0 ≤ s ∧ t < xs n s} + δ by linarith)
          have hs0le : s0 ≤ s := csInf_le (hbdd n t) hs
          have hs0eq : s0 = sInf {s | 0 ≤ s ∧ t < xs n s} := rfl
          have := hδ' (x := s) ⟨hs.1, hs0le⟩ (by
            rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
          rw [Real.dist_eq, abs_lt] at this
          linarith [hs.2, this.2]
        have hsuff : ∀ (a b : ℝ) (ys : ℕ → ℝ → ℝ) (y : ℝ → ℝ),
            (∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∃ l, IsTimeChange a b l ∧
              ∀ t ∈ Icc a b, |l t - t| ≤ ε ∧ |ys n t - y (l t)| ≤ ε) → J1TendstoOn a b ys y := by
          intro a b ys y h
          unfold J1TendstoOn
          rw [ENNReal.tendsto_nhds_zero]
          intro ε hε
          obtain ⟨r, hr0, hr1, hr2⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
          have hrpos : 0 < r := by
            rcases hr0.lt_or_eq with h' | h'
            · exact h'
            · subst h'; simp at hr1
          filter_upwards [h r hrpos] with n ⟨l, hl, hlt⟩
          refine le_trans ?_ hr2.le
          unfold j1Dist
          refine (iInf₂_le l hl).trans ?_
          refine max_le ?_ ?_
          · unfold supDist
            refine iSup₂_le fun t ht => ?_
            rw [edist_dist, Real.dist_eq]
            exact ENNReal.ofReal_le_ofReal (hlt t ht).1
          · unfold supDist
            refine iSup₂_le fun t ht => ?_
            rw [edist_dist, Real.dist_eq]
            exact ENNReal.ofReal_le_ofReal (hlt t ht).2
        have hext : ∀ (a b : ℝ) (ys : ℕ → ℝ → ℝ) (y : ℝ → ℝ), J1TendstoOn a b ys y →
            (∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∃ l, IsTimeChange a b l ∧
              ∀ t ∈ Icc a b, |l t - t| < ε ∧ |ys n t - y (l t)| < ε) := by
          intro a b ys y h ε hε
          unfold J1TendstoOn at h
          have := (ENNReal.tendsto_nhds_zero.mp h) (ENNReal.ofReal (ε/2)) (by simp; linarith)
          filter_upwards [this] with n hn
          have hlt : j1Dist a b (ys n) y < ENNReal.ofReal ε :=
            lt_of_le_of_lt hn (ENNReal.ofReal_lt_ofReal_iff'.mpr ⟨by linarith, hε⟩)
          unfold j1Dist at hlt
          obtain ⟨l, hl⟩ := iInf_lt_iff.mp hlt
          obtain ⟨hl, hl2⟩ := iInf_lt_iff.mp hl
          refine ⟨l, hl, fun t ht => ?_⟩
          have h1 : supDist a b l id < ENNReal.ofReal ε := lt_of_le_of_lt (le_max_left _ _) hl2
          have h2 : supDist a b (ys n) (y ∘ l) < ENNReal.ofReal ε := lt_of_le_of_lt (le_max_right _ _) hl2
          have e1 : edist (l t) t < ENNReal.ofReal ε :=
            lt_of_le_of_lt (le_iSup₂ (f := fun t (_ : t ∈ Icc a b) => edist (l t) (id t)) t ht) h1
          have e2 : edist (ys n t) (y (l t)) < ENNReal.ofReal ε :=
            lt_of_le_of_lt (le_iSup₂ (f := fun t (_ : t ∈ Icc a b) => edist (ys n t) ((y ∘ l) t)) t ht) h2
          rw [edist_dist, Real.dist_eq, ENNReal.ofReal_lt_ofReal_iff hε] at e1 e2
          exact ⟨e1, e2⟩
        have hcadx' : IsCadlagOn (Ici 0) x := hconv.2.1
        have hdense : ∀ p q : ℝ, 0 ≤ p → p < q → ∃ s ∈ Ioo p q, ContinuousWithinAt x (Ici 0) s := by
          intro p q hp hpq
          let U : ℕ → Set ℝ := fun k => Iio 0 ∪ {s | ∃ δ > 0, ∀ u ∈ Metric.ball s δ,
            ∀ v ∈ Metric.ball s δ, |x u - x v| < 1 / ((k:ℝ) + 1)}
          have hUo : ∀ k, IsOpen (U k) := by
            intro k
            refine IsOpen.union isOpen_Iio ?_
            rw [Metric.isOpen_iff]
            rintro s ⟨δ, hδ, hs⟩
            refine ⟨δ / 2, by linarith, fun s' hs' => ⟨δ / 2, by linarith, fun u hu v hv => ?_⟩⟩
            rw [Metric.mem_ball, Real.dist_eq] at hs' hu hv
            apply hs <;> rw [Metric.mem_ball, Real.dist_eq] <;>
              [exact lt_of_le_of_lt (abs_sub_le u s' s) (by linarith);
               exact lt_of_le_of_lt (abs_sub_le v s' s) (by linarith)]
          have hUd : ∀ k, Dense (U k) := by
            intro k
            rw [Metric.dense_iff]
            intro c r hr
            by_cases hc : c < 0
            · exact ⟨c, Metric.mem_ball_self hr, Or.inl hc⟩
            push Not at hc
            have hrc := (hcadx' c hc).1
            rw [Metric.continuousWithinAt_iff] at hrc
            have hk : (0:ℝ) < 1 / ((k:ℝ) + 1) / 2 := by positivity
            obtain ⟨η, hη, hη'⟩ := hrc _ hk
            set m := min η r with hm
            have hm0 : 0 < m := lt_min hη hr
            refine ⟨c + m / 2, ?_, Or.inr ⟨m / 2, by linarith, fun u hu v hv => ?_⟩⟩
            · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
              constructor <;> linarith [min_le_right η r]
            · rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hu hv
              have hmη : m ≤ η := min_le_left η r
              have h1 := hη' (x := u) ⟨show (0:ℝ) ≤ u by linarith, show c ≤ u by linarith⟩
                (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
              have h2 := hη' (x := v) ⟨show (0:ℝ) ≤ v by linarith, show c ≤ v by linarith⟩
                (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
              rw [Real.dist_eq] at h1 h2
              calc |x u - x v| ≤ |x u - x c| + |x v - x c| := by
                    rw [← abs_neg (x v - x c)]
                    exact le_trans (le_of_eq (by ring_nf)) (abs_add_le _ _)
                _ < _ := by linarith
          have hD := dense_iInter_of_isOpen_nat hUo hUd
          obtain ⟨s, hsI, hsU⟩ := hD.inter_open_nonempty (Ioo p q) isOpen_Ioo (nonempty_Ioo.mpr hpq)
          refine ⟨s, hsI, ContinuousAt.continuousWithinAt ?_⟩
          rw [Metric.continuousAt_iff]
          intro ε hε
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
          have hsk := mem_iInter.mp hsU k
          rcases hsk with hneg | ⟨δ, hδ, hδ'⟩
          · exact absurd (mem_Iio.mp hneg) (by linarith [hsI.1])
          refine ⟨δ, hδ, fun u hu => ?_⟩
          rw [Real.dist_eq]
          exact lt_trans (hδ' u hu s (Metric.mem_ball_self hδ)) hk
        have hbound : ∀ f : ℝ → ℝ, IsCadlagOn (Ici 0) f → ∀ B : ℝ, ∃ K, ∀ s ∈ Icc 0 B, |f s| ≤ K := by
          intro f hf B
          have := (isCompact_Icc (a := (0:ℝ)) (b := B)).induction_on
            (p := fun S => ∃ K, ∀ s ∈ S, |f s| ≤ K) ⟨0, fun s hs => absurd hs (notMem_empty s)⟩
            (fun S T hST ⟨K, hK⟩ => ⟨K, fun s hs => hK s (hST hs)⟩)
            (fun S T ⟨K, hK⟩ ⟨K', hK'⟩ => ⟨max K K', fun s hs => by
              rcases hs with hs | hs
              · exact le_trans (hK s hs) (le_max_left _ _)
              · exact le_trans (hK' s hs) (le_max_right _ _)⟩)
            (by
              intro t ht
              obtain ⟨h1, l, h2⟩ := hf t ht.1
              have e1 : {s | |f s - f t| < 1} ∈ 𝓝[Ici 0 ∩ Ici t] t := by
                have := h1.preimage_mem_nhdsWithin (Metric.ball_mem_nhds (f t) one_pos)
                simpa [Metric.ball, Real.dist_eq] using this
              have e2 : {s | |f s - l| < 1} ∈ 𝓝[Ici 0 ∩ Iio t] t := by
                have := h2 (Metric.ball_mem_nhds l one_pos)
                simpa [Metric.ball, Real.dist_eq] using this
              refine ⟨{s | |f s - f t| < 1} ∪ {s | |f s - l| < 1}, ?_, ⟨max (|f t| + 1) (|l| + 1), ?_⟩⟩
              · have hU : Ici (0:ℝ) = (Ici 0 ∩ Ici t) ∪ (Ici 0 ∩ Iio t) := by
                  ext s; simp only [mem_union, mem_inter_iff, mem_Ici, mem_Iio]; constructor
                  · intro hs; by_cases h : t ≤ s
                    · exact Or.inl ⟨hs, h⟩
                    · exact Or.inr ⟨hs, lt_of_not_ge h⟩
                  · rintro (⟨hs, _⟩ | ⟨hs, _⟩) <;> exact hs
                have : {s | |f s - f t| < 1} ∪ {s | |f s - l| < 1} ∈ 𝓝[Ici 0] t := by
                  rw [hU, nhdsWithin_union]
                  exact ⟨mem_of_superset e1 subset_union_left, mem_of_superset e2 subset_union_right⟩
                exact nhdsWithin_mono _ (fun s hs => hs.1) this
              · intro s hs
                rcases hs with hs | hs
                · have := abs_sub_abs_le_abs_sub (f s) (f t)
                  simp only [mem_setOf_eq] at hs
                  exact le_trans (by linarith) (le_max_left _ _)
                · have := abs_sub_abs_le_abs_sub (f s) l
                  simp only [mem_setOf_eq] at hs
                  exact le_trans (by linarith) (le_max_right _ _))
          exact this
        have hpart : ∀ f : ℝ → ℝ, IsCadlagOn (Ici 0) f → ∀ a b ε : ℝ, 0 ≤ a → a ≤ b → 0 < ε →
            ∃ (m : ℕ) (r : ℕ → ℝ), r 0 = a ∧ r m = b ∧ (∀ i < m, r i < r (i+1)) ∧
              ∀ i < m, ∀ u ∈ Ico (r i) (r (i+1)), ∀ v ∈ Ico (r i) (r (i+1)), |f u - f v| < ε := by
          intro f hf a b ε ha hab hε
          let G : ℝ → Prop := fun t => ∃ (m : ℕ) (r : ℕ → ℝ), r 0 = a ∧ r m = t ∧
            (∀ i < m, r i < r (i+1)) ∧
              ∀ i < m, ∀ u ∈ Ico (r i) (r (i+1)), ∀ v ∈ Ico (r i) (r (i+1)), |f u - f v| < ε
          -- extending a good partition of [a,t] by a block [t,t') of small oscillation
          have hext : ∀ t t', G t → t < t' →
              (∀ u ∈ Ico t t', ∀ v ∈ Ico t t', |f u - f v| < ε) → G t' := by
            rintro t t' ⟨m, r, h0, hm, hmono, hosc⟩ htt' hblk
            refine ⟨m + 1, fun i => if i ≤ m then r i else t', ?_, ?_, ?_, ?_⟩
            · simp [h0]
            · simp
            · intro i hi
              by_cases h : i + 1 ≤ m
              · simp only [show i ≤ m by omega, h, if_true]; exact hmono i (by omega)
              · have hi' : i = m := by omega
                subst hi'
                simp [hm, htt']
            · intro i hi u hu v hv
              by_cases h : i + 1 ≤ m
              · simp only [show i ≤ m by omega, h, if_true] at hu hv
                exact hosc i (by omega) u hu v hv
              · have hi' : i = m := by omega
                subst hi'
                simp only [le_refl, if_true, show ¬ (i + 1 ≤ i) by omega, if_false, hm] at hu hv
                exact hblk u hu v hv
          let S : Set ℝ := {t | a ≤ t ∧ t ≤ b ∧ G t}
          have haS : a ∈ S := ⟨le_refl a, hab, 0, fun _ => a, rfl, rfl, fun i hi => absurd hi (by omega),
            fun i hi => absurd hi (by omega)⟩
          have hSb : BddAbove S := ⟨b, fun t ht => ht.2.1⟩
          set c := sSup S with hcdef
          have hac : a ≤ c := le_csSup hSb haS
          have hcb : c ≤ b := csSup_le ⟨a, haS⟩ (fun t ht => ht.2.1)
          have hcS : G c := by
            rcases hac.lt_or_eq with hlt | heq
            · obtain ⟨_, l, hl⟩ := hf c (mem_Ici.mpr (by linarith))
              have := hl (Metric.ball_mem_nhds l (half_pos hε))
              rw [Filter.mem_map, Metric.mem_nhdsWithin_iff] at this
              obtain ⟨η, hη, hη'⟩ := this
              obtain ⟨t, htS, htlt⟩ := exists_lt_of_lt_csSup ⟨a, haS⟩
                (show max (c - η) a < c from max_lt (by linarith) hlt)
              have htc : t ≤ c := le_csSup hSb htS
              rcases htc.lt_or_eq with htc' | htc'
              · apply hext t c htS.2.2 htc'
                have hb : ∀ u ∈ Ico t c, |f u - l| < ε / 2 := by
                  intro u hu
                  have hmem : u ∈ Metric.ball c η ∩ (Ici 0 ∩ Iio c) := by
                    refine ⟨?_, ?_, hu.2⟩
                    · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
                      constructor <;> linarith [le_max_left (c - η) a, hu.1, hu.2]
                    · show (0:ℝ) ≤ u
                      linarith [le_max_right (c - η) a, hu.1]
                  have := hη' hmem
                  rw [mem_preimage, Metric.mem_ball, Real.dist_eq] at this
                  exact this
                intro u hu v hv
                have h1 := hb u hu
                have h2 := hb v hv
                have : |f u - f v| ≤ |f u - l| + |f v - l| := by
                  rw [← abs_neg (f v - l)]
                  exact le_trans (le_of_eq (by ring_nf)) (abs_add_le _ _)
                linarith
              · rw [← htc']; exact htS.2.2
            · rw [← heq]; exact haS.2.2
          have hcb' : c = b := by
            by_contra hne
            have hlt : c < b := lt_of_le_of_ne hcb hne
            have hrc := (hf c (mem_Ici.mpr (by linarith))).1
            rw [Metric.continuousWithinAt_iff] at hrc
            obtain ⟨η, hη, hη'⟩ := hrc (ε / 2) (half_pos hε)
            set c' := min (c + η / 2) b
            have hcc' : c < c' := lt_min (by linarith) hlt
            have hGc' : G c' := by
              apply hext c c' hcS hcc'
              have hb : ∀ u ∈ Ico c c', |f u - f c| < ε / 2 := by
                intro u hu
                have := hη' (x := u) ⟨show (0:ℝ) ≤ u by linarith [hu.1], hu.1⟩ (by
                  rw [Real.dist_eq, abs_lt]
                  constructor <;> linarith [hu.1, hu.2, min_le_left (c + η / 2) b])
                rw [Real.dist_eq] at this
                exact this
              intro u hu v hv
              have h1 := hb u hu
              have h2 := hb v hv
              have : |f u - f v| ≤ |f u - f c| + |f v - f c| := by
                rw [← abs_neg (f v - f c)]
                exact le_trans (le_of_eq (by ring_nf)) (abs_add_le _ _)
              linarith
            have : c' ≤ c := le_csSup hSb ⟨by linarith, min_le_right _ _, hGc'⟩
            linarith
          rw [← hcb']
          exact hcS
        have hcore : ∀ a b ε : ℝ, 0 ≤ a → a < b → 0 < ε →
            (ContinuousWithinAt x (Ici 0) a ∨ a = 0) → ContinuousWithinAt x (Ici 0) b →
            ∃ η > 0, ∀ g : ℝ → ℝ, MonotoneOn g (Icc a b) →
              (∀ t ∈ Icc a b, ContinuousWithinAt g (Icc t b) t) →
              (∀ t ∈ Icc a b, 0 ≤ g t ∧ |g t - t| < η) →
              ∃ l, IsTimeChange a b l ∧ ∀ t ∈ Icc a b, |l t - t| ≤ ε ∧ |x (g t) - x (l t)| ≤ ε := by
          intro a b ε ha hab hε hca hcb
          clear hsuff hext hbound hne hbdd hmono hright hcad hcadx hfp0 hbefore hat hdense hjump hzero hc hxs hconv
          have hε8 : 0 < ε / 8 := by linarith
          obtain ⟨ρb, hρb, hρb'⟩ := Metric.continuousWithinAt_iff.mp hcb (ε / 8) hε8
          obtain ⟨ρa, hρa, hPa⟩ : ∃ ρ > 0, ∀ u, 0 ≤ u → u < a → a - u < ρ → |x u - x a| < ε / 8 := by
            rcases hca with hca | hca
            · obtain ⟨ρ, hρ, hρ'⟩ := Metric.continuousWithinAt_iff.mp hca (ε / 8) hε8
              refine ⟨ρ, hρ, fun u hu hua hρu => ?_⟩
              have := hρ' (x := u) hu (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
              rwa [Real.dist_eq] at this
            · exact ⟨1, one_pos, fun u hu hua _ => absurd hua (by linarith)⟩
          obtain ⟨m, r, hr0, hrm, hrlt, hrosc⟩ := hpart x hcadx' a b (ε / 8) ha hab.le hε8
          have hm1 : 1 ≤ m := by
            rcases Nat.eq_zero_or_pos m with h | h
            · subst h; rw [hr0] at hrm; linarith
            · exact h
          obtain ⟨γ, hγ, hγ'⟩ : ∃ γ > 0, ∀ i < m, γ ≤ r (i+1) - r i := by
            obtain ⟨i0, hi0, hi0'⟩ := (Finset.range m).exists_min_image (fun i => r (i+1) - r i)
              ⟨0, Finset.mem_range.mpr (by omega)⟩
            refine ⟨r (i0+1) - r i0, by linarith [hrlt i0 (Finset.mem_range.mp hi0)], fun i hi => ?_⟩
            exact hi0' i (Finset.mem_range.mpr hi)
          have hrmono : ∀ i k, i ≤ k → k ≤ m → r i ≤ r k := by
            intro i k hik hkm
            induction k with
            | zero => have : i = 0 := by omega
                      subst this; exact le_refl _
            | succ k ih =>
              rcases Nat.lt_or_ge i (k+1) with h | h
              · exact le_trans (ih (by omega) (by omega)) (hrlt k (by omega)).le
              · have : i = k + 1 := by omega
                subst this; exact le_refl _
          have hrlo : ∀ i, 1 ≤ i → i ≤ m → a + γ ≤ r i := by
            intro i hi him
            have := hγ' 0 (by omega)
            have := hrmono 1 i hi him
            rw [hr0] at *; simp at *; linarith
          have hrhi : ∀ i, i + 1 ≤ m → r i ≤ b - γ := by
            intro i hi
            have := hγ' (m-1) (by omega)
            have := hrmono i (m-1) (by omega) (by omega)
            rw [show m - 1 + 1 = m by omega, hrm] at *; linarith
          have hra : ∀ i, i ≤ m → a ≤ r i := fun i hi => by
            have := hrmono 0 i (by omega) hi; rwa [hr0] at this
          have hrb : ∀ i, i ≤ m → r i ≤ b := fun i hi => by
            have := hrmono i m hi le_rfl; rwa [hrm] at this
          -- oscillation on extended blocks
          have hblk : ∀ j < m, ∀ u, 0 ≤ u → (j = 0 ∨ r j ≤ u) → (j + 1 = m ∨ u < r (j+1)) →
              a - min ρa ρb < u → u < b + ρb → |x u - x (r j)| < 3 * ε / 8 := by
            intro j hj u hu0 hlo hhi hua hub
            by_cases h1 : r j ≤ u
            · by_cases h2 : u < r (j+1)
              · have := hrosc j hj u ⟨h1, h2⟩ (r j) ⟨le_rfl, hrlt j hj⟩; linarith
              · have hjm : j + 1 = m := hhi.resolve_right h2
                push Not at h2
                have hbu : b ≤ u := by rw [← hrm, ← hjm]; exact h2
                have e1 := hρb' (x := u) hu0 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
                set u' := max (r j) (b - ρb / 2)
                have hu'lo : r j ≤ u' := le_max_left _ _
                have hrjb : r j < b := by rw [← hrm, ← hjm]; exact hrlt j hj
                have hu'hi : u' < r (j+1) := by
                  rw [hjm, hrm]; exact max_lt hrjb (by linarith)
                have e2 := hρb' (x := u') (show (0:ℝ) ≤ u' by linarith [hra j hj.le])
                  (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [le_max_right (r j) (b - ρb/2), hu'hi, hjm ▸ hrm])
                have e3 := hrosc j hj u' ⟨hu'lo, hu'hi⟩ (r j) ⟨le_rfl, hrlt j hj⟩
                rw [Real.dist_eq] at e1 e2
                have := abs_sub_lt_iff.mp e1; have := abs_sub_lt_iff.mp e2; have := abs_sub_lt_iff.mp e3
                rw [abs_sub_lt_iff]; constructor <;> linarith
            · push Not at h1
              have hj0 : j = 0 := hlo.resolve_right (not_le.mpr h1)
              subst hj0
              rw [hr0] at h1 ⊢
              have := hPa u hu0 h1 (by linarith [min_le_left ρa ρb])
              linarith
          set η := min (min (γ / 4) ε) (min (ρa / 2) (ρb / 2)) with hηdef
          have hη0 : 0 < η := lt_min (lt_min (by linarith) hε) (lt_min (by linarith) (by linarith))
          have hηγ : η ≤ γ / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
          have hηε : η ≤ ε := le_trans (min_le_left _ _) (min_le_right _ _)
          have hηa : η < min ρa ρb := by
            rw [lt_min_iff]; constructor
            · exact lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (by linarith)
            · exact lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (by linarith)
          have hηb : η < ρb := lt_of_lt_of_le hηa (min_le_right _ _)
          refine ⟨η, hη0, ?_⟩
          intro g hgmono hgright hgb
          obtain ⟨A, hAdef⟩ : ∃ A : ℕ → Set ℝ, A = fun i => {t | t ∈ Icc a b ∧ r i ≤ g t} := ⟨_, rfl⟩
          have hAmem : ∀ i t, t ∈ A i ↔ t ∈ Icc a b ∧ r i ≤ g t := by
            intro i t; rw [hAdef]; rfl
          obtain ⟨s, hsdef⟩ : ∃ s : ℕ → ℝ, s = fun i => if i = 0 then a else if m ≤ i then b else sInf (A i) :=
            ⟨_, rfl⟩
          have hsmid : ∀ i, 0 < i → i < m → s i = sInf (A i) := by
            intro i h0 hm; rw [hsdef]; simp only [if_neg (show i ≠ 0 by omega), if_neg (show ¬ m ≤ i by omega)]
          have hs0 : s 0 = a := by rw [hsdef]; simp
          have hsm : s m = b := by rw [hsdef]; simp [show m ≠ 0 by omega]
          have hmidprop : ∀ i, 0 < i → i < m → |s i - r i| ≤ η ∧ s i ∈ Icc a b ∧
              (∀ t ∈ Icc a b, t < s i → g t < r i) ∧ (∀ t ∈ Icc a b, s i ≤ t → r i ≤ g t) := by
            intro i h0 hm
            rw [hsmid i h0 hm]
            have hlo := hrlo i (by omega) hm.le
            have hhi := hrhi i (by omega)
            have ht0 : r i + η ∈ A i := by
              rw [hAmem]
              refine ⟨⟨by linarith, by linarith⟩, ?_⟩
              have := (abs_lt.mp (hgb (r i + η) ⟨by linarith, by linarith⟩).2).1
              linarith
            have hbdd : BddBelow (A i) := ⟨a, fun t ht => ((hAmem i t).mp ht).1.1⟩
            have hup : sInf (A i) ≤ r i + η := csInf_le hbdd ht0
            have hdown : r i - η ≤ sInf (A i) := by
              apply le_csInf ⟨_, ht0⟩
              intro t ht
              rw [hAmem] at ht
              have := (abs_lt.mp (hgb t ht.1).2).2
              linarith [ht.2]
            have hmem : sInf (A i) ∈ Icc a b := ⟨by linarith, by linarith⟩
            have hP2 : ∀ t ∈ Icc a b, t < sInf (A i) → g t < r i := by
              intro t ht hlt
              by_contra hcon
              push Not at hcon
              exact absurd (csInf_le hbdd ((hAmem i t).mpr ⟨ht, hcon⟩)) (not_le.mpr hlt)
            refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, hmem, hP2, ?_⟩
            have hgs : r i ≤ g (sInf (A i)) := by
              by_contra hcon
              push Not at hcon
              obtain ⟨κ, hκ, hκ'⟩ := Metric.continuousWithinAt_iff.mp (hgright _ hmem)
                (r i - g (sInf (A i))) (by linarith)
              obtain ⟨t, htA, htlt⟩ := exists_lt_of_csInf_lt ⟨_, ht0⟩
                (show sInf (A i) < sInf (A i) + κ by linarith)
              have hts : sInf (A i) ≤ t := csInf_le hbdd htA
              rw [hAmem] at htA
              have := hκ' (x := t) ⟨hts, htA.1.2⟩ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
              rw [Real.dist_eq] at this
              have := (abs_lt.mp this).2
              linarith [htA.2]
            intro t ht hst
            exact le_trans hgs (hgmono hmem ht hst)
          have hsr : ∀ i ≤ m, |s i - r i| ≤ η ∧ s i ∈ Icc a b := by
            intro i him
            rcases Nat.eq_zero_or_pos i with h | h
            · subst h; rw [hs0, hr0]; simp [hη0.le, hab.le]
            · rcases Nat.lt_or_ge i m with h' | h'
              · exact ⟨(hmidprop i h h').1, (hmidprop i h h').2.1⟩
              · have : i = m := by omega
                subst this; rw [hsm, hrm]; simp [hη0.le, hab.le]
          have hsstep : ∀ i < m, s i < s (i+1) := by
            intro i hi
            have h1 := abs_le.mp (hsr i hi.le).1
            have h2 := abs_le.mp (hsr (i+1) hi).1
            have := hγ' i hi
            linarith
          have hsmono : ∀ i k, i ≤ k → k ≤ m → s i ≤ s k := by
            intro i k hik hkm
            induction k with
            | zero => have : i = 0 := by omega
                      subst this; exact le_refl _
            | succ k ih =>
              rcases Nat.lt_or_ge i (k+1) with h | h
              · exact le_trans (ih (by omega) (by omega)) (hsstep k (by omega)).le
              · have : i = k + 1 := by omega
                subst this; exact le_refl _
          obtain ⟨l, hldef⟩ : ∃ l : ℝ → ℝ, l = fun t => a + ∑ i ∈ Finset.range m,
            (r (i+1) - r i) * max 0 (min 1 ((t - s i) / (s (i+1) - s i))) := ⟨_, rfl⟩
          have hform : ∀ j < m, ∀ t, s j ≤ t → t ≤ s (j+1) →
              l t = r j + (r (j+1) - r j) * ((t - s j) / (s (j+1) - s j)) := by
            intro j hj t htj htj1
            have hpos : 0 < s (j+1) - s j := by linarith [hsstep j hj]
            rw [hldef]; dsimp only
            rw [← Finset.sum_range_add_sum_Ico _ (show j + 1 ≤ m by omega), Finset.sum_range_succ]
            have hlow : ∑ i ∈ Finset.range j, (r (i+1) - r i) * max 0 (min 1 ((t - s i) / (s (i+1) - s i)))
                = ∑ i ∈ Finset.range j, (r (i+1) - r i) := by
              apply Finset.sum_congr rfl
              intro i hi
              have hi' := Finset.mem_range.mp hi
              have hp : 0 < s (i+1) - s i := by linarith [hsstep i (by omega)]
              have : 1 ≤ (t - s i) / (s (i+1) - s i) := by
                rw [le_div_iff₀ hp]; linarith [hsmono (i+1) j (by omega) (by omega)]
              rw [min_eq_left this, max_eq_right zero_le_one, mul_one]
            have hhigh : ∑ i ∈ Finset.Ico (j+1) m, (r (i+1) - r i) * max 0 (min 1 ((t - s i) / (s (i+1) - s i)))
                = 0 := by
              apply Finset.sum_eq_zero
              intro i hi
              have hi' := Finset.mem_Ico.mp hi
              have hp : 0 < s (i+1) - s i := by linarith [hsstep i (by omega)]
              have : (t - s i) / (s (i+1) - s i) ≤ 0 := by
                apply div_nonpos_of_nonpos_of_nonneg _ hp.le
                linarith [hsmono (j+1) i (by omega) (by omega)]
              rw [max_eq_left (le_trans (min_le_right _ _) this), mul_zero]
            have hmid : max 0 (min 1 ((t - s j) / (s (j+1) - s j))) = (t - s j) / (s (j+1) - s j) := by
              have h0 : 0 ≤ (t - s j) / (s (j+1) - s j) := div_nonneg (by linarith) hpos.le
              have h1 : (t - s j) / (s (j+1) - s j) ≤ 1 := by rw [div_le_one hpos]; linarith
              rw [min_eq_right h1, max_eq_right h0]
            rw [hlow, hhigh, hmid, Finset.sum_range_sub (fun i => r i), hr0]
            ring
          have hfind : ∀ t ∈ Icc a b, ∃ j < m, s j ≤ t ∧ t ≤ s (j+1) ∧ (t < s (j+1) ∨ j + 1 = m) := by
            intro t ht
            classical
            set j := Nat.findGreatest (fun j => s j ≤ t) (m - 1) with hjdef
            have hjle : j ≤ m - 1 := Nat.findGreatest_le _
            have hjspec : s j ≤ t := Nat.findGreatest_spec (P := fun j => s j ≤ t) (Nat.zero_le _)
              (show s 0 ≤ t by rw [hs0]; exact ht.1)
            refine ⟨j, by omega, hjspec, ?_⟩
            by_cases hjm : j + 1 ≤ m - 1
            · have := Nat.findGreatest_is_greatest (P := fun j => s j ≤ t) (show j < j + 1 by omega) hjm
              simp only [not_le] at this
              exact ⟨this.le, Or.inl this⟩
            · have : j + 1 = m := by omega
              rw [this, hsm]; exact ⟨ht.2, Or.inr rfl⟩
          have hlmono : Monotone l := by
            intro t t' htt'
            rw [hldef]; dsimp only
            apply add_le_add le_rfl
            apply Finset.sum_le_sum
            intro i hi
            have hi' := Finset.mem_range.mp hi
            have hp : 0 < s (i+1) - s i := by linarith [hsstep i hi']
            apply mul_le_mul_of_nonneg_left _ (by linarith [hrlt i hi'])
            exact max_le_max le_rfl (min_le_min le_rfl (div_le_div_of_nonneg_right (by linarith) hp.le))
          have hlcont : Continuous l := by
            rw [hldef]
            fun_prop
          have hla : l a = a := by
            have := hform 0 (by omega) a (by rw [hs0]) (by rw [← hs0]; exact (hsstep 0 (by omega)).le)
            rw [this, hs0, hr0]; simp
          have hlb : l b = b := by
            have hs1 : s (m - 1 + 1) = b := by rw [show m - 1 + 1 = m by omega, hsm]
            have hpos := hsstep (m-1) (by omega)
            rw [show m - 1 + 1 = m by omega] at hpos
            have := hform (m-1) (by omega) b (by rw [hsm] at hpos; linarith) (by rw [hs1])
            rw [this, hs1, show m - 1 + 1 = m by omega, hrm]
            rw [hsm] at hpos
            rw [div_self (by linarith)]
            ring
          -- estimates within a block
          have hblock : ∀ t ∈ Icc a b, ∀ j < m, s j ≤ t → t ≤ s (j+1) →
              |l t - t| ≤ η ∧ r j ≤ l t ∧ l t ≤ r (j+1) ∧ (t < s (j+1) → l t < r (j+1)) := by
            intro t ht j hj htj htj1
            have hpos : 0 < s (j+1) - s j := by linarith [hsstep j hj]
            rw [hform j hj t htj htj1]
            obtain ⟨θ, hθ⟩ : ∃ θ, θ = (t - s j) / (s (j+1) - s j) := ⟨_, rfl⟩
            rw [← hθ]
            have hθ0 : 0 ≤ θ := by rw [hθ]; exact div_nonneg (by linarith) hpos.le
            have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one hpos]; linarith
            have htθ : t = s j + (s (j+1) - s j) * θ := by rw [hθ]; field_simp; ring
            have hΔr : 0 < r (j+1) - r j := by linarith [hrlt j hj]
            have e1 := abs_le.mp (hsr j hj.le).1
            have e2 := abs_le.mp (hsr (j+1) hj).1
            have m1 : 0 ≤ (r (j+1) - r j) * θ := mul_nonneg hΔr.le hθ0
            have m2 : (r (j+1) - r j) * θ ≤ (r (j+1) - r j) := mul_le_of_le_one_right hΔr.le hθ1
            refine ⟨?_, by linarith, by linarith, fun hlt => ?_⟩
            · have key : r j + (r (j+1) - r j) * θ - t
                  = (1 - θ) * (r j - s j) + θ * (r (j+1) - s (j+1)) := by rw [htθ]; ring
              have k1 : (1 - θ) * (r j - s j) ≤ (1 - θ) * η :=
                mul_le_mul_of_nonneg_left (by linarith) (by linarith)
              have k2 : (1 - θ) * (-η) ≤ (1 - θ) * (r j - s j) :=
                mul_le_mul_of_nonneg_left (by linarith) (by linarith)
              have k3 : θ * (r (j+1) - s (j+1)) ≤ θ * η := mul_le_mul_of_nonneg_left (by linarith) hθ0
              have k4 : θ * (-η) ≤ θ * (r (j+1) - s (j+1)) := mul_le_mul_of_nonneg_left (by linarith) hθ0
              rw [key, abs_le]
              constructor <;> linarith
            · have : θ < 1 := by rw [hθ, div_lt_one hpos]; linarith
              have := mul_lt_of_lt_one_right hΔr this
              linarith
          refine ⟨l, ⟨?_, hlcont.continuousOn, ?_⟩, ?_⟩
          · intro t ht t' ht' htt'
            obtain ⟨j, hj, htj, htj1, hor⟩ := hfind t ht
            have hlt : t < s (j+1) := by
              rcases hor with h | h
              · exact h
              · rw [h, hsm]; exact lt_of_lt_of_le htt' ht'.2
            set t'' := min t' (s (j+1))
            have h1 : l t < l t'' := by
              have hpos : 0 < s (j+1) - s j := by linarith [hsstep j hj]
              rw [hform j hj t htj hlt.le, hform j hj t'' (le_trans htj (le_min htt'.le hlt.le))
                (min_le_right _ _)]
              have hΔr : 0 < r (j+1) - r j := by linarith [hrlt j hj]
              have : (t - s j) / (s (j+1) - s j) < (t'' - s j) / (s (j+1) - s j) :=
                div_lt_div_of_pos_right (by linarith [lt_min htt' hlt]) hpos
              have := mul_lt_mul_of_pos_left this hΔr
              linarith
            exact lt_of_lt_of_le h1 (hlmono (min_le_left _ _))
          · apply Subset.antisymm
            · rintro _ ⟨t, ht, rfl⟩
              exact ⟨hla ▸ hlmono ht.1, hlb ▸ hlmono ht.2⟩
            · have := intermediate_value_Icc hab.le hlcont.continuousOn
              rwa [hla, hlb] at this
          · intro t ht
            obtain ⟨j, hj, htj, htj1, hor⟩ := hfind t ht
            obtain ⟨hl1, hl2, hl3, hl4⟩ := hblock t ht j hj htj htj1
            refine ⟨le_trans hl1 hηε, ?_⟩
            have hgt := hgb t ht
            have hgt' := abs_lt.mp hgt.2
            have hG : |x (g t) - x (r j)| < 3 * ε / 8 := by
              apply hblk j hj (g t) hgt.1
              · rcases Nat.eq_zero_or_pos j with h | h
                · exact Or.inl h
                · exact Or.inr ((hmidprop j h hj).2.2.2 t ht htj)
              · rcases hor with h | h
                · by_cases hjm : j + 1 = m
                  · exact Or.inl hjm
                  · exact Or.inr ((hmidprop (j+1) (by omega) (by omega)).2.2.1 t ht h)
                · exact Or.inl h
              · linarith [ht.1]
              · linarith [ht.2]
            have hL : |x (l t) - x (r j)| < 3 * ε / 8 := by
              apply hblk j hj (l t) (by linarith [hra j hj.le]) (Or.inr hl2)
              · rcases hor with h | h
                · by_cases hjm : j + 1 = m
                  · exact Or.inl hjm
                  · exact Or.inr (hl4 h)
                · exact Or.inl h
              · linarith [hra j hj.le, min_le_left ρa ρb, hρa]
              · linarith [hrb (j+1) hj]
            have := abs_sub_lt_iff.mp hG; have := abs_sub_lt_iff.mp hL
            rw [abs_le]; constructor <;> linarith
        refine ⟨hcad, hcadx, ?_⟩
        intro a b hab hsub ha hb
        have ha0 : 0 ≤ a := hsub ⟨le_refl a, hab⟩
        have hcx : ∀ u, ContinuousWithinAt (fun t => -x t) (Ici 0) u → ContinuousWithinAt x (Ici 0) u :=
          fun u h => h.neg.congr (fun y _ => by simp) (by simp)
        have hend : ∀ u, IsEndpoint (Ici (0:ℝ)) u → u = 0 := by
          intro u hu
          rcases hu with hu | hu
          · exact le_antisymm (hu.2 (le_refl (0:ℝ))) hu.1
          · have := hu.2 (show u + 1 ∈ Ici (0:ℝ) from by have := hu.1; simp only [mem_Ici] at this ⊢; linarith)
            linarith
        have ha' : ContinuousWithinAt x (Ici 0) a ∨ a = 0 := by
          rcases ha with h | h
          · exact Or.inl (hcx a h)
          · exact Or.inr (hend a h)
        have hb' : ContinuousWithinAt x (Ici 0) b ∨ b = 0 := by
          rcases hb with h | h
          · exact Or.inl (hcx b h)
          · exact Or.inr (hend b h)
        -- pointwise approximation by x ∘ g
        have hP : ∀ δ > (0:ℝ), ∀ᶠ n in atTop, ∃ g : ℝ → ℝ, MonotoneOn g (Icc a b) ∧
            (∀ t ∈ Icc a b, ContinuousWithinAt g (Icc t b) t) ∧
            (∀ t ∈ Icc a b, 0 ≤ g t ∧ |g t - t| < δ ∧
              |cs n * (WhittFLT.FirstPassage.firstPassage (xs n) t - t) + x (g t)| ≤ δ) := by
          intro δ hδ
          clear hcore hpart hsuff hcad hcadx hne ha hb hcx hend
          obtain ⟨B, ⟨hbB, hB1⟩, hBc⟩ := hdense b (b + 1) (le_trans ha0 hab) (by linarith)
          obtain ⟨K, hK⟩ := hbound x hcadx' B
          have hK0 : 0 ≤ K := le_trans (abs_nonneg _) (hK 0 ⟨le_refl _, by linarith⟩)
          have hJ := hconv.2.2 0 B (by linarith) (fun u hu => hu.1) (Or.inr (Or.inl isLeast_Ici))
            (Or.inl hBc)
          obtain ⟨δ1, hδ1⟩ : ∃ δ1 : ℝ, δ1 = min (δ / 2) 1 := ⟨_, rfl⟩
          have hδ1p : 0 < δ1 := hδ1 ▸ lt_min (by linarith) one_pos
          have hδ1a : δ1 ≤ δ / 2 := hδ1 ▸ min_le_left _ _
          have hδ1b : δ1 ≤ 1 := hδ1 ▸ min_le_right _ _
          obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 4 * (K + 1) / min (δ / 2) (B - b) + 1 := ⟨_, rfl⟩
          have hmpos : 0 < min (δ / 2) (B - b) := lt_min (by linarith) (by linarith)
          filter_upwards [hext 0 B _ x hJ δ1 hδ1p, hc.eventually (eventually_ge_atTop C)] with n hn hcn
          obtain ⟨lam, ⟨hlmono, hlcont, hlimg⟩, hlb⟩ := hn
          beta_reduce at hlb
          have hB0 : (0:ℝ) ≤ B := by linarith
          have hC1 : 1 ≤ C := by rw [hC]; have : 0 ≤ 4 * (K + 1) / min (δ / 2) (B - b) := by positivity
                                 linarith
          have hcpos : 0 < cs n := by linarith
          have hlmaps : ∀ s ∈ Icc 0 B, lam s ∈ Icc 0 B := fun s hs => hlimg ▸ mem_image_of_mem lam hs
          have hl0 : lam 0 = 0 := by
            have h0 : (0:ℝ) ∈ lam '' Icc 0 B := by rw [hlimg]; exact ⟨le_refl _, hB0⟩
            obtain ⟨s0, hs0, hs0'⟩ := h0
            have := hlmono.monotoneOn ⟨le_refl (0:ℝ), by linarith⟩ hs0 hs0.1
            have := (hlmaps 0 ⟨le_refl _, by linarith⟩).1
            linarith
          obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (K + 1) / cs n := ⟨_, rfl⟩
          have hρpos : 0 < ρ := by rw [hρ]; positivity
          have hρsmall : 2 * ρ ≤ min (δ / 2) (B - b) / 2 := by
            have h1 : 4 * (K + 1) / min (δ / 2) (B - b) ≤ cs n := by linarith
            rw [div_le_iff₀ hmpos] at h1
            by_contra hcon
            push Not at hcon
            have h2 : cs n * min (δ / 2) (B - b) < cs n * (4 * ρ) := mul_lt_mul_of_pos_left (by linarith) hcpos
            have h3 : cs n * (4 * ρ) = 4 * (K + 1) := by rw [hρ]; field_simp
            linarith
          have hρa : 2 * ρ ≤ δ / 4 := by linarith [min_le_left (δ / 2) (B - b)]
          have hρb : 2 * ρ < B - b := by linarith [min_le_right (δ / 2) (B - b)]
          -- |x_n s - s| ≤ ρ on [0,B]
          have hxn : ∀ s ∈ Icc 0 B, |xs n s - s| ≤ ρ := by
            intro s hs
            have h1 := (hlb s hs).2
            have h2 := hK (lam s) (hlmaps s hs)
            have h3 : |cs n * (xs n s - s)| ≤ K + 1 := by
              have := abs_sub_abs_le_abs_sub (cs n * (xs n s - s)) (x (lam s))
              linarith
            rw [abs_mul, abs_of_pos hcpos] at h3
            rw [hρ, le_div_iff₀ hcpos, mul_comm]; exact h3
          have hτ : ∀ t ∈ Icc a b, WhittFLT.FirstPassage.firstPassage (xs n) t ∈ Icc 0 B ∧
              |WhittFLT.FirstPassage.firstPassage (xs n) t - t| ≤ 2 * ρ := by
            intro t ht
            have ht0 : 0 ≤ t := le_trans ha0 ht.1
            have hup : WhittFLT.FirstPassage.firstPassage (xs n) t ≤ t + 2 * ρ := by
              unfold WhittFLT.FirstPassage.firstPassage
              apply csInf_le (hbdd n t)
              refine ⟨by linarith, ?_⟩
              have := abs_le.mp (hxn (t + 2 * ρ) ⟨by linarith, by linarith [ht.2]⟩)
              linarith
            have hmem : WhittFLT.FirstPassage.firstPassage (xs n) t ∈ Icc 0 B :=
              ⟨hfp0 n t, by linarith [ht.2]⟩
            have := hat n t
            have := abs_le.mp (hxn _ hmem)
            exact ⟨hmem, abs_le.mpr ⟨by linarith, by linarith⟩⟩
          refine ⟨fun t => lam (WhittFLT.FirstPassage.firstPassage (xs n) t), ?_, ?_, ?_⟩
          · intro t ht t' ht' htt'
            exact hlmono.monotoneOn (hτ t ht).1 (hτ t' ht').1 (hmono n htt')
          · intro t ht
            apply ContinuousWithinAt.comp (hlcont _ (hτ t ht).1) ((hright n t).mono (fun u hu => hu.1))
            intro u hu
            exact (hτ u ⟨le_trans ht.1 hu.1, hu.2⟩).1
          · intro t ht
            obtain ⟨hτm, hτb⟩ := hτ t ht
            beta_reduce
            obtain ⟨τ, hτdef⟩ : ∃ τ, τ = WhittFLT.FirstPassage.firstPassage (xs n) t := ⟨_, rfl⟩
            rw [← hτdef] at hτm hτb ⊢
            have hatτ : t ≤ xs n τ := by rw [hτdef]; exact hat n t
            have hbefτ : ∀ s, 0 ≤ s → s < τ → xs n s ≤ t :=
              fun s h1 h2 => hbefore n t s h1 (by rw [← hτdef]; exact h2)
            have hgm := hlmaps τ hτm
            refine ⟨hgm.1, ?_, ?_⟩
            · have := abs_lt.mp (hlb τ hτm).1
              have := abs_le.mp hτb
              rw [abs_lt]; constructor <;> linarith
            have hz := abs_lt.mp (hlb τ hτm).2
            have hlow : -δ1 ≤ cs n * (τ - t) + x (lam τ) := by
              have : cs n * (τ - xs n τ) ≤ cs n * (τ - t) :=
                mul_le_mul_of_nonneg_left (by linarith [hatτ]) hcpos.le
              have : cs n * (τ - xs n τ) = -(cs n * (xs n τ - τ)) := by ring
              linarith
            have hupp : cs n * (τ - t) + x (lam τ) ≤ δ1 := by
              rcases hτm.1.lt_or_eq with hτp | hτ0
              · -- left-limit argument
                have hu : 0 < lam τ := by
                  have := hlmono ⟨le_refl (0:ℝ), hB0⟩ hτm hτp
                  rwa [hl0] at this
                obtain ⟨_, L, hL⟩ := hcadx' (lam τ) hu.le
                have hL' : Tendsto x (𝓝[<] (lam τ)) (𝓝 L) := by
                  rwa [nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hu))] at hL
                have hLeq : Function.leftLim x (lam τ) = L :=
                  leftLim_eq_of_tendsto hL'
                have hjmp := hjump (lam τ) hu.le hu
                rw [hLeq] at hjmp
                have hIcc : Icc 0 B ∈ 𝓝[<] τ :=
                  mem_of_superset (Ioo_mem_nhdsLT hτp) (fun s hs => ⟨hs.1.le, by linarith [hs.2, hτm.2]⟩)
                have hlt : Tendsto lam (𝓝[<] τ) (𝓝[<] (lam τ)) := by
                  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
                  · exact ((hlcont τ hτm).tendsto).mono_left (nhdsWithin_le_of_mem hIcc)
                  · filter_upwards [Ioo_mem_nhdsLT hτp] with s hs
                    exact hlmono ⟨hs.1.le, by linarith [hs.2, hτm.2]⟩ hτm hs.2
                have hT : Tendsto (fun s => cs n * (τ - s) - x (lam s) + δ1) (𝓝[<] τ)
                    (𝓝 (cs n * (τ - τ) - L + δ1)) := by
                  apply Tendsto.add_const
                  apply Tendsto.sub
                  · exact ((tendsto_const_nhds.sub tendsto_id).const_mul _).mono_left nhdsWithin_le_nhds
                  · exact hL'.comp hlt
                have hev : ∀ᶠ s in 𝓝[<] τ, cs n * (τ - t) ≤ cs n * (τ - s) - x (lam s) + δ1 := by
                  filter_upwards [Ioo_mem_nhdsLT hτp] with s hs
                  have hsm : s ∈ Icc 0 B := ⟨hs.1.le, by linarith [hs.2, hτm.2]⟩
                  have h1 := hbefτ s hs.1.le hs.2
                  have h2 := abs_lt.mp (hlb s hsm).2
                  have : cs n * (τ - t) ≤ cs n * (τ - xs n s) :=
                    mul_le_mul_of_nonneg_left (by linarith) hcpos.le
                  have : cs n * (τ - xs n s) = cs n * (τ - s) - cs n * (xs n s - s) := by ring
                  linarith
                have := ge_of_tendsto hT hev
                simp only [sub_self, mul_zero, zero_sub] at this
                linarith
              · rw [← hτ0, hl0, hzero]
                have : 0 ≤ cs n * t := mul_nonneg hcpos.le (le_trans ha0 ht.1)
                linarith
            rw [abs_le]; constructor <;> linarith
        apply hsuff
        intro ε hε
        rcases hab.lt_or_eq with hlt | heq
        · have hbc : ContinuousWithinAt x (Ici 0) b := hb'.resolve_right (by linarith)
          obtain ⟨η, hη, hη'⟩ := hcore a b (ε / 2) ha0 hlt (by linarith) ha' hbc
          filter_upwards [hP (min η (ε / 2)) (lt_min hη (by linarith))] with n ⟨g, hg1, hg2, hg3⟩
          obtain ⟨l, hl, hl'⟩ := hη' g hg1 hg2 (fun t ht =>
            ⟨(hg3 t ht).1, lt_of_lt_of_le (hg3 t ht).2.1 (min_le_left _ _)⟩)
          refine ⟨l, hl, fun t ht => ⟨by linarith [(hl' t ht).1], ?_⟩⟩
          have h1 := abs_le.mp (le_trans (hg3 t ht).2.2 (min_le_right _ _))
          have h2 := abs_le.mp (hl' t ht).2
          show |cs n * (WhittFLT.FirstPassage.firstPassage (xs n) t - t) - -x (l t)| ≤ ε
          rw [abs_le]; constructor <;> linarith
        · subst heq
          obtain ⟨ρ, hρ, hρ'⟩ : ∃ ρ > 0, ∀ u, 0 ≤ u → |u - a| < ρ → |x u - x a| < ε / 2 := by
            rcases ha' with h | h
            · obtain ⟨ρ, hρ, hρ'⟩ := Metric.continuousWithinAt_iff.mp h (ε / 2) (by linarith)
              exact ⟨ρ, hρ, fun u hu hua => by
                have := hρ' (x := u) hu (by rwa [Real.dist_eq]); rwa [Real.dist_eq] at this⟩
            · obtain ⟨ρ, hρ, hρ'⟩ := Metric.continuousWithinAt_iff.mp (hcadx' a ha0).1 (ε / 2) (by linarith)
              exact ⟨ρ, hρ, fun u hu hua => by
                have := hρ' (x := u) ⟨hu, by rw [h]; exact hu⟩ (by rwa [Real.dist_eq])
                rwa [Real.dist_eq] at this⟩
          filter_upwards [hP (min ρ (ε / 2)) (lt_min hρ (by linarith))] with n ⟨g, hg1, hg2, hg3⟩
          refine ⟨id, ⟨fun _ _ _ _ h => h, continuousOn_id, image_id _⟩, fun t ht => ?_⟩
          have hta : t = a := le_antisymm ht.2 ht.1
          rw [hta]
          obtain ⟨h0, h1, h2⟩ := hg3 a ⟨le_refl a, le_refl a⟩
          have h3 := hρ' (g a) h0 (lt_of_lt_of_le h1 (min_le_left _ _))
          have h2' := abs_le.mp (le_trans h2 (min_le_right _ _))
          have h3' := abs_lt.mp h3
          refine ⟨by simp [hε.le], ?_⟩
          show |cs n * (WhittFLT.FirstPassage.firstPassage (xs n) a - a) - -x (id a)| ≤ ε
          simp only [id]
          rw [abs_le]; constructor <;> linarith
