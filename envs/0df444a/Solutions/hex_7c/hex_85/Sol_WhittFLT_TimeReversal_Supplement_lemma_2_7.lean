-- Prove2me | solution 1 for WhittFLT.TimeReversal.Supplement.lemma_2_7
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:38:00.994999+00:00
-- url     : https://prove2.me/submissions/8e3a15b1-c087-4210-9841-b89d0c16f8ab

import Mathlib
import Definitions.hex_03.hex_c8.Def_WhittFLT_TimeReversal_Supplement_PathSpace

open WhittFLT
open WhittFLT.TimeReversal
open WhittFLT.TimeReversal.Supplement

open Set Filter Topology MeasureTheory
open WhittFLT.Composition

theorem solution {S : Type*} [MetricSpace S] [CompleteSpace S] [TopologicalSpace.SeparableSpace S]
    (T : Set ℝ) (hT : T.OrdConnected) : borel (DPath T S) = cylinder T := by
      classical
      letI : MeasurableSpace S := borel S
      letI : BorelSpace S := ⟨rfl⟩
      have hseq {xs : ℕ → DPath T S} {x : DPath T S} (h : PathSeq xs x) :
          Tendsto xs atTop (𝓝 x) := by
        apply TopologicalSpace.tendsto_nhds_generateFrom_iff.mpr
        intro U hU hx
        exact hU xs x h hx
      have hopen (U : Set (DPath T S)) : IsOpen U ↔
          ∀ xs x, PathSeq xs x → x ∈ U → ∀ᶠ n in atTop, xs n ∈ U := by
        constructor
        · intro hU xs x hx hxU
          exact (hseq hx).eventually (hU.mem_nhds hxU)
        · intro h
          exact TopologicalSpace.isOpen_generateFrom_of_mem h
      have hdiag (a : ℝ) (f g : ℝ → S) : j1Dist a a f g = edist (f a) (g a) := by
        apply le_antisymm
        · refine iInf_le_of_le id (iInf_le_of_le ?_ ?_)
          · exact ⟨strictMonoOn_id, continuousOn_id, image_id _⟩
          · simp [supDist]
        · apply le_iInf
          intro l
          apply le_iInf
          intro hl
          have ha : l a = a := by
            have he := hl.2.2
            have : l a ∈ Icc a a := he ▸ mem_image_of_mem l (by simp)
            simpa using this
          apply le_max_of_le_right
          simpa [supDist, ha] using
            (le_iSup_of_le a (le_iSup_of_le (by simp : a ∈ Icc a a) le_rfl) :
              edist (f a) (g (l a)) ≤ supDist a a f (g ∘ l))
      have hendseq (t : T) (ht : IsEndpoint T t) {xs : ℕ → DPath T S}
          {x : DPath T S} (hx : PathSeq xs x) :
          Tendsto (fun n => evalD t (xs n)) atTop (𝓝 (evalD t x)) := by
        rcases hx with ⟨fs, f, hfs, hf, hj, hd⟩
        have hh := hd t t.2 (Or.inr ht)
        simp only [J1TendstoOn, hdiag] at hh
        have hfs' (n : ℕ) := hfs n t t.2
        have hf' := hf t t.2
        have he : Tendsto (fun n => edist (evalD t (xs n)) (evalD t x)) atTop (𝓝 0) := by
          simpa only [hfs', hf', evalD] using hh
        exact tendsto_iff_edist_tendsto_0.mpr he
      have hendcont (t : T) (ht : IsEndpoint T t) : Continuous (evalD (S := S) t) := by
        rw [continuous_def]
        intro U hU
        apply (hopen _).mpr
        intro xs x hx hxU
        exact (hendseq t ht hx).eventually (hU.mem_nhds hxU)
      have hempty (he : T = ∅) : borel (DPath T S) = cylinder T := by
        subst T
        have : Subsingleton (DPath ∅ S) := by
          refine ⟨fun x y => Subtype.ext (funext fun t => False.elim t.2)⟩
        ext U
        exact ⟨fun _ => Subsingleton.measurableSet, fun _ => Subsingleton.measurableSet⟩
      by_cases he : T = ∅
      · exact hempty he
      have hne : T.Nonempty := Set.nonempty_iff_ne_empty.mpr he
      have hcyllower : (∀ t : T, Measurable (evalD (S := S) t)) →
          cylinder T ≤ borel (DPath T S) := by
        intro h
        exact iSup_le fun t => (h t).comap_le
      have hupper : (∀ U : Set (DPath T S), IsOpen U → @MeasurableSet _ (cylinder T) U) →
          borel (DPath T S) ≤ cylinder T := by
        intro h
        exact MeasurableSpace.generateFrom_le h
      obtain ⟨t₀, ht₀⟩ := hne
      let repr (x : DPath T S) (r : ℝ) : S :=
        if hr : r ∈ T then x.1 ⟨r, hr⟩ else x.1 ⟨t₀, ht₀⟩
      have hrepr (x : DPath T S) : Represents x (repr x) := by
        intro r hr
        simp [repr, hr]
      have hreprcad (x : DPath T S) : IsCadlagOn T (repr x) :=
        x.2 T subset_rfl (repr x) (hrepr x)
      let E : Set T := {t | (∃ q : ℚ, (q : ℝ) = t.1) ∨ IsGreatest T t.1}
      have hE : E.Countable := by
        have hg : Set.Subsingleton {r : ℝ | IsGreatest T r} := by
          intro a ha b hb
          exact ha.unique hb
        have hr := (Set.countable_range (fun q : ℚ => (q : ℝ))).union hg.countable
        exact hr.preimage Subtype.val_injective
      have hevalapprox (t : T) : ∃ ts : ℕ → T,
          (∀ n, ts n ∈ E) ∧ Tendsto (fun n => (ts n).1) atTop (𝓝 t.1) ∧
            ∀ x : DPath T S,
            Tendsto (fun n => evalD (ts n) x) atTop (𝓝 (evalD t x)) := by
        by_cases ht : IsGreatest T t.1
        · exact ⟨fun _ => t, fun _ => Or.inr ht, tendsto_const_nhds, fun _ => tendsto_const_nhds⟩
        · have hb : ∃ b ∈ T, t.1 < b := by
            by_contra! hb
            exact ht ⟨t.2, hb⟩
          obtain ⟨b, hb, htb⟩ := hb
          have hpos (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) := by positivity
          have hq (n : ℕ) : ∃ q : ℚ,
              t.1 < (q : ℝ) ∧ (q : ℝ) < min b (t.1 + 1 / ((n : ℝ) + 1)) :=
            exists_rat_btwn (lt_min htb (lt_add_of_pos_right _ (hpos n)))
          choose qs hqs using hq
          have hqsT (n : ℕ) : (qs n : ℝ) ∈ T :=
            hT.out t.2 hb ⟨(hqs n).1.le, ((hqs n).2.trans_le (min_le_left _ _)).le⟩
          let ts : ℕ → T := fun n => ⟨qs n, hqsT n⟩
          have hlim : Tendsto (fun n => (qs n : ℝ)) atTop (𝓝 t.1) := by
            have hh : Tendsto (fun n : ℕ => t.1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 t.1) := by
              simpa using tendsto_const_nhds.add
                (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
            exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
              (fun n => (hqs n).1.le)
              (fun n => ((hqs n).2.trans_le (min_le_right _ _)).le)
          refine ⟨ts, fun n => Or.inl ⟨qs n, rfl⟩, hlim, ?_⟩
          intro x
          have hc := (hreprcad x t t.2).1
          have hwithin : Tendsto (fun n => (qs n : ℝ)) atTop (𝓝[T ∩ Ici t.1] t.1) :=
            tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall
              (fun n => ⟨hqsT n, (hqs n).1.le⟩)⟩
          have hh := hc.tendsto.comp hwithin
          have hval (n : ℕ) : repr x (qs n) = evalD (ts n) x := hrepr x _ (hqsT n)
          simpa only [Function.comp_def, hval, hrepr x t t.2, evalD] using hh
      have hcountdisc (f : ℝ → S) (hc : IsCadlagOn T f) :
          Set.Countable {t | t ∈ T ∧ ¬ ContinuousWithinAt f T t} := by
        have hbad (e : ℝ) (he : 0 < e) : Set.Countable
            {t | t ∈ T ∧ ∃ l : S, Tendsto f (𝓝[T ∩ Iio t] t) (𝓝 l) ∧ e ≤ dist (f t) l} := by
          let J (a b : ℚ) : Set ℝ := {t | t ∈ T ∧ (a : ℝ) < t ∧ t < b ∧
            ∃ l : S, e ≤ dist (f t) l ∧
              (∀ r ∈ T, (a : ℝ) < r → r < t → dist (f r) l < e / 4) ∧
              (∀ r ∈ T, t ≤ r → r < (b : ℝ) → dist (f r) (f t) < e / 4)}
          have hJ (a b : ℚ) : (J a b).Subsingleton := by
            have hno : ∀ t ∈ J a b, ∀ u ∈ J a b, ¬ t < u := by
              intro t ht u hu htu
              rcases ht with ⟨htT, hat, htb, lt, hlt, htl, htr⟩
              rcases hu with ⟨huT, hau, hub, lu, hlu, hul, hur⟩
              let r : ℝ := (t + u) / 2
              have htr' : t < r := by dsimp [r]; linarith
              have hru : r < u := by dsimp [r]; linarith
              have hrT : r ∈ T := hT.out htT huT ⟨htr'.le, hru.le⟩
              have h₁ := htr u huT htu.le hub
              have h₂ := htr r hrT htr'.le (hru.trans hub)
              have h₃ := hul r hrT (hat.trans htr') hru
              have htriangle := dist_triangle (f u) (f t) lu
              have htriangle' := dist_triangle (f t) (f r) lu
              rw [dist_comm (f t) (f r)] at htriangle'
              linarith
            intro t ht u hu
            exact le_antisymm (le_of_not_gt (hno u hu t ht)) (le_of_not_gt (hno t ht u hu))
          have hjcount : (⋃ a : ℚ, ⋃ b : ℚ, J a b).Countable :=
            Set.countable_iUnion fun a => Set.countable_iUnion fun b => (hJ a b).countable
          apply hjcount.mono
          intro t ht
          rcases ht with ⟨htT, l, hl, hgap⟩
          obtain ⟨δl, hδl, hleft⟩ := Metric.tendsto_nhdsWithin_nhds.mp hl (e / 4) (by positivity)
          obtain ⟨δr, hδr, hright⟩ := Metric.continuousWithinAt_iff.mp
            (hc t htT).1 (e / 4) (by positivity)
          obtain ⟨a, ha₁, ha₂⟩ := exists_rat_btwn (sub_lt_self t hδl)
          obtain ⟨b, hb₁, hb₂⟩ := exists_rat_btwn (lt_add_of_pos_right t hδr)
          apply mem_iUnion.mpr
          refine ⟨a, mem_iUnion.mpr ⟨b, htT, ha₂, hb₁, l, hgap, ?_, ?_⟩⟩
          · intro r hr har hrt
            apply hleft ⟨hr, hrt⟩
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hrt)]
            linarith
          · intro r hr htr hrb
            apply hright ⟨hr, htr⟩
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr htr)]
            linarith
        have hUnion : (⋃ n : ℕ, {t | t ∈ T ∧ ∃ l : S,
            Tendsto f (𝓝[T ∩ Iio t] t) (𝓝 l) ∧ 1 / ((n : ℝ) + 1) ≤ dist (f t) l}).Countable :=
          Set.countable_iUnion fun n => hbad _ (by positivity)
        apply hUnion.mono
        intro t ht
        obtain ⟨l, hl⟩ := (hc t ht.1).2
        have hne : f t ≠ l := by
          intro heq
          apply ht.2
          have hleft : ContinuousWithinAt f (T ∩ Iio t) t := by
            change Tendsto f (𝓝[T ∩ Iio t] t) (𝓝 (f t))
            rwa [heq]
          have hh := (hc t ht.1).1.union hleft
          have heqset : (T ∩ Ici t) ∪ (T ∩ Iio t) = T := by
            ext r
            simp only [mem_union, mem_inter_iff, mem_Ici, mem_Iio]
            constructor
            · tauto
            · intro hr
              rcases le_or_gt t r with h | h
              · exact Or.inl ⟨hr, h⟩
              · exact Or.inr ⟨hr, h⟩
          rwa [heqset] at hh
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.mpr hne)
        exact mem_iUnion.mpr ⟨n, ht.1, l, hl, hn.le⟩
      have hbetweencont (f : ℝ → S) (hc : IsCadlagOn T f)
          {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) (hab : a < b) :
          ∃ c ∈ Ioo a b, c ∈ T ∧ ContinuousWithinAt f T c := by
        obtain ⟨c, hc, hac, hcb⟩ := ((hcountdisc f hc).dense_compl ℝ).exists_between hab
        have hcT : c ∈ T := hT.out ha hb ⟨hac.le, hcb.le⟩
        exact ⟨c, ⟨hac, hcb⟩, hcT, by simpa [hcT] using hc⟩
      have hjhit {a b t : ℝ} {fs : ℕ → ℝ → S} {f : ℝ → S}
          (hj : J1TendstoOn a b fs f) (ht : t ∈ Icc a b)
          (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
          ∀ᶠ n in atTop, ∃ r ∈ Icc a b, dist r t < δ ∧ dist (fs n r) (f t) < ε := by
        let η := min ε δ
        have hη : 0 < η := lt_min hε hδ
        have hh : ∀ᶠ n in atTop, j1Dist a b (fs n) f < ENNReal.ofReal η :=
          hj.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hη))
        filter_upwards [hh] with n hn
        unfold j1Dist at hn
        obtain ⟨l, hl⟩ := iInf_lt_iff.mp hn
        obtain ⟨hl, hd⟩ := iInf_lt_iff.mp hl
        obtain ⟨r, hr, hrt⟩ := (show t ∈ l '' Icc a b from hl.2.2.symm ▸ ht)
        refine ⟨r, hr, ?_, ?_⟩
        · have hle : edist (l r) r ≤ supDist a b l id := by
            unfold supDist
            exact le_iSup_of_le r (le_iSup (fun _ : r ∈ Icc a b => edist (l r) r) hr)
          have he := hle.trans_lt (max_lt_iff.mp hd).1
          rw [hrt, edist_dist] at he
          have hdist : dist t r < η := (ENNReal.ofReal_lt_ofReal_iff hη).mp he
          rw [dist_comm]
          exact hdist.trans_le (min_le_right _ _)
        · have hle : edist (fs n r) (f (l r)) ≤ supDist a b (fs n) (f ∘ l) := by
            unfold supDist
            exact le_iSup_of_le r (le_iSup (fun _ : r ∈ Icc a b => edist (fs n r) (f (l r))) hr)
          have he := hle.trans_lt (max_lt_iff.mp hd).2
          rw [hrt, edist_dist] at he
          exact ((ENNReal.ofReal_lt_ofReal_iff hη).mp he).trans_le (min_le_left _ _)
      have hhitopen (a b : ℝ) (V : Set S) (hV : IsOpen V) :
          IsOpen {x : DPath T S | ∃ t : T, a < t.1 ∧ t.1 < b ∧ evalD t x ∈ V} := by
        apply (hopen _).mpr
        intro xs x hxs hx
        obtain ⟨t, hat, htb, hxt⟩ := hx
        by_cases ht : IsEndpoint T t.1
        · have hh := (hendseq t ht hxs).eventually (hV.mem_nhds hxt)
          filter_upwards [hh] with n hn
          exact ⟨t, hat, htb, hn⟩
        · have hleft : ∃ c ∈ T, c < t.1 := by
            by_contra! h
            exact ht (Or.inl ⟨t.2, h⟩)
          have hright : ∃ d ∈ T, t.1 < d := by
            by_contra! h
            exact ht (Or.inr ⟨t.2, h⟩)
          obtain ⟨c, hc, hct⟩ := hleft
          obtain ⟨d, hd, htd⟩ := hright
          rcases hxs with ⟨fs, f, hfs, hf, hj, hdiag'⟩
          have hfcad := hj.2.1
          obtain ⟨A, hA, hAT, hAc⟩ := hbetweencont f hfcad hc t.2 hct
          obtain ⟨B, hB, hBT, hBc⟩ := hbetweencont f hfcad t.2 hd htd
          have hAB : A ≤ B := (hA.2.trans hB.1).le
          have hcomp := hj.2.2 A B hAB (hT.out hAT hBT) (Or.inl hAc) (Or.inl hBc)
          obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV (evalD t x) hxt
          let δ := min (t.1 - a) (b - t.1)
          have hδ : 0 < δ := lt_min (sub_pos.mpr hat) (sub_pos.mpr htb)
          have hnear := hjhit hcomp ⟨hA.2.le, hB.1.le⟩ ε δ hε hδ
          filter_upwards [hnear] with n hn
          obtain ⟨r, hr, hrt, hval⟩ := hn
          have hrT := hT.out hAT hBT hr
          refine ⟨⟨r, hrT⟩, ?_, ?_, ?_⟩
          · have hh := (abs_lt.mp (show |r - t.1| < δ by simpa [Real.dist_eq] using hrt)).1
            dsimp [δ] at hh
            linarith [min_le_left (t.1 - a) (b - t.1)]
          · have hh := (abs_lt.mp (show |r - t.1| < δ by simpa [Real.dist_eq] using hrt)).2
            dsimp [δ] at hh
            linarith [min_le_right (t.1 - a) (b - t.1)]
          · apply hball
            change dist (evalD ⟨r, hrT⟩ (xs n)) (evalD t x) < ε
            simpa only [hfs n r hrT, hf t t.2, evalD] using hval
      have hevalmeas (t : T) : Measurable (evalD (S := S) t) := by
        by_cases ht : IsGreatest T t.1
        · exact (hendcont t (Or.inr ht)).measurable
        have hb : ∃ b ∈ T, t.1 < b := by
          by_contra! h
          exact ht ⟨t.2, h⟩
        obtain ⟨b, hb, htb⟩ := hb
        apply measurable_of_isClosed'
        intro C hC hCne hCuniv
        let H (n : ℕ) : Set (DPath T S) :=
          {x | ∃ r : T, t.1 < r.1 ∧ r.1 < t.1 + 1 / ((n : ℝ) + 1) ∧
            Metric.infDist (evalD r x) C < 1 / ((n : ℝ) + 1)}
        have hHm (n : ℕ) : MeasurableSet (H n) := by
          apply IsOpen.measurableSet
          exact hhitopen _ _ _ (isOpen_lt (Metric.continuous_infDist_pt C) continuous_const)
        have heq : evalD t ⁻¹' C = ⋂ n : ℕ, H n := by
          ext x
          simp only [mem_preimage, mem_iInter]
          constructor
          · intro hx n
            have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
            have hinf : Metric.infDist (evalD t x) C = 0 := (hC.mem_iff_infDist_zero hCne).mp hx
            have hcont := (Metric.continuous_infDist_pt C).continuousAt.comp_continuousWithinAt
              (hreprcad x t t.2).1
            have hevent : ∀ᶠ r in 𝓝[T ∩ Ici t.1] t.1,
                Metric.infDist (repr x r) C < 1 / ((n : ℝ) + 1) := by
              have hv : Metric.infDist (repr x t.1) C = 0 := by rw [hrepr x t t.2]; exact hinf
              have hh : Iio (1 / ((n : ℝ) + 1)) ∈ 𝓝 (Metric.infDist (repr x t.1) C) := by
                rw [hv]
                exact Iio_mem_nhds hpos
              exact hcont.tendsto.eventually hh
            obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhdsWithin_iff.mp hevent
            let r : ℝ := t.1 + min (min (b - t.1) (1 / ((n : ℝ) + 1))) δ / 2
            have hdpos : 0 < min (min (b - t.1) (1 / ((n : ℝ) + 1))) δ :=
              lt_min (lt_min (sub_pos.mpr htb) hpos) hδ
            have htr : t.1 < r := by dsimp [r]; linarith
            have hrb : r ≤ b := by
              dsimp [r]
              linarith [min_le_left (min (b - t.1) (1 / ((n : ℝ) + 1))) δ,
                min_le_left (b - t.1) (1 / ((n : ℝ) + 1))]
            have hrT : r ∈ T := hT.out t.2 hb ⟨htr.le, hrb⟩
            refine ⟨⟨r, hrT⟩, htr, ?_, ?_⟩
            · dsimp [r]
              linarith [min_le_left (min (b - t.1) (1 / ((n : ℝ) + 1))) δ,
                min_le_right (b - t.1) (1 / ((n : ℝ) + 1))]
            · have hdist : dist r t.1 < δ := by
                rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr htr.le)]
                dsimp [r]
                linarith [min_le_right (min (b - t.1) (1 / ((n : ℝ) + 1))) δ]
              have hh := hδsub ⟨hdist, hrT, htr.le⟩
              change Metric.infDist (repr x r) C < _ at hh
              simpa only [hrepr x r hrT, evalD] using hh
          · intro hx
            choose rs hrs using hx
            have hlim : Tendsto (fun n => (rs n : ℝ)) atTop (𝓝 t.1) := by
              have hu : Tendsto (fun n : ℕ => t.1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 t.1) := by
                simpa using tendsto_const_nhds.add
                  (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
              exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
                (fun n => (hrs n).1.le) (fun n => (hrs n).2.1.le)
            have hwithin : Tendsto (fun n => (rs n : ℝ)) atTop (𝓝[T ∩ Ici t.1] t.1) :=
              tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall
                (fun n => ⟨(rs n).2, (hrs n).1.le⟩)⟩
            have hlimval : Tendsto (fun n => evalD (rs n) x) atTop (𝓝 (evalD t x)) := by
              have hh := (hreprcad x t t.2).1.tendsto.comp hwithin
              have hv (n : ℕ) := hrepr x (rs n) (rs n).2
              simpa only [Function.comp_def, hv, hrepr x t t.2, evalD] using hh
            have hinf := (Metric.continuous_infDist_pt C).tendsto (evalD t x) |>.comp hlimval
            have hzero : Tendsto (fun n => Metric.infDist (evalD (rs n) x) C) atTop (𝓝 0) :=
              tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
                (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
                (fun _ => Metric.infDist_nonneg) (fun n => (hrs n).2.2.le)
            exact (hC.mem_iff_infDist_zero hCne).mpr (tendsto_nhds_unique hinf hzero)
        rw [heq]
        exact MeasurableSet.iInter hHm
      have hfiniteosc (f : ℝ → S) (hf : IsCadlagOn T f)
          (a b : ℝ) (hI : Icc a b ⊆ T) (ε : ℝ) (hε : 0 < ε) :
          ∃ F : Finset ℝ, ∃ δ > 0, ∀ t ∈ Icc a b, ∀ u ∈ Icc a b,
            dist t u < δ → (∀ c ∈ F, (t < c ↔ u < c)) → dist (f t) (f u) < ε := by
        have hlocal (c : Icc a b) : ∃ ρ > 0, ∀ t ∈ T, ∀ u ∈ T,
            dist t c.1 < ρ → dist u c.1 < ρ → (t < c.1 ↔ u < c.1) →
            dist (f t) (f u) < ε := by
          obtain ⟨l, hl⟩ := (hf c (hI c.2)).2
          obtain ⟨δl, hδl, hleft⟩ := Metric.tendsto_nhdsWithin_nhds.mp hl (ε / 2) (by positivity)
          obtain ⟨δr, hδr, hright⟩ := Metric.continuousWithinAt_iff.mp
            (hf c (hI c.2)).1 (ε / 2) (by positivity)
          refine ⟨min δl δr, lt_min hδl hδr, ?_⟩
          intro t ht u hu htc huc hsame
          by_cases htc' : t < c.1
          · have huc' := hsame.mp htc'
            have h₁ := hleft ⟨ht, htc'⟩ (htc.trans_le (min_le_left _ _))
            have h₂ := hleft ⟨hu, huc'⟩ (huc.trans_le (min_le_left _ _))
            have hh := dist_triangle (f t) l (f u)
            rw [dist_comm l (f u)] at hh
            linarith
          · have huc' : ¬ u < c.1 := fun h => htc' (hsame.mpr h)
            have h₁ := hright ⟨ht, le_of_not_gt htc'⟩ (htc.trans_le (min_le_right _ _))
            have h₂ := hright ⟨hu, le_of_not_gt huc'⟩ (huc.trans_le (min_le_right _ _))
            have hh := dist_triangle (f t) (f c.1) (f u)
            rw [dist_comm (f c.1) (f u)] at hh
            linarith
        choose ρ hρ hsmall using hlocal
        have hcover : Icc a b ⊆ ⋃ c : Icc a b, Metric.ball c.1 (ρ c) := by
          intro t ht
          exact mem_iUnion.mpr ⟨⟨t, ht⟩, by simpa using hρ ⟨t, ht⟩⟩
        obtain ⟨G, hG⟩ := isCompact_Icc.elim_finite_subcover
          (fun c : Icc a b => Metric.ball c.1 (ρ c)) (fun _ => Metric.isOpen_ball) hcover
        have hGcover : Icc a b ⊆ ⋃ c : G, Metric.ball c.1.1 (ρ c.1) := by
          intro t ht
          obtain ⟨c, hc, htball⟩ := mem_iUnion₂.mp (hG ht)
          exact mem_iUnion.mpr ⟨⟨c, hc⟩, htball⟩
        obtain ⟨δ, hδ, hLeb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
          (fun c : G => Metric.isOpen_ball (x := c.1.1) (ε := ρ c.1)) hGcover
        refine ⟨G.image (fun c => c.1), δ, hδ, ?_⟩
        intro t ht u hu htu hsame
        obtain ⟨c, hc⟩ := hLeb t ht
        have htball : t ∈ Metric.ball c.1.1 (ρ c.1) := hc (by simpa using hδ)
        have huball : u ∈ Metric.ball c.1.1 (ρ c.1) := hc (by simpa [dist_comm] using htu)
        exact hsmall c.1 t (hI ht) u (hI hu) htball huball
          (hsame c.1.1 (Finset.mem_image.mpr ⟨c.1, c.2, rfl⟩))
      have hfinite_partition (f : ℝ → S) (hf : IsCadlagOn T f)
          (a b : ℝ) (hab : a < b) (hI : Icc a b ⊆ T) (ε : ℝ) (hε : 0 < ε) :
          ∃ n : ℕ, ∃ p : Fin (n + 1) → ℝ, StrictMono p ∧ p 0 = a ∧ p (Fin.last n) = b ∧
            ∀ i : Fin n, ∀ t ∈ Ico (p i.castSucc) (p i.succ),
              dist (f (p i.castSucc)) (f t) < ε := by
        obtain ⟨F, δ, hδ, hsmall⟩ := hfiniteosc f hf a b hI ε hε
        obtain ⟨G, hGI, hGfin, hGcover⟩ := (isCompact_Icc : IsCompact (Icc a b)).finite_cover_balls (show 0 < δ / 4 by positivity)
        let P : Finset ℝ := insert a (insert b ((F.filter (fun t => t ∈ Icc a b)) ∪ hGfin.toFinset))
        have haP : a ∈ P := by simp [P]
        have hbP : b ∈ P := by simp [P]
        have hPI : ∀ t ∈ P, t ∈ Icc a b := by
          intro t ht
          simp only [P, Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Set.Finite.mem_toFinset] at ht
          rcases ht with rfl | rfl | ⟨htF, htI⟩ | htG
          · exact ⟨le_rfl, hab.le⟩
          · exact ⟨hab.le, le_rfl⟩
          · exact htI
          · exact hGI htG
        have hPsig (t u : ℝ) (ht : t ∈ Icc a b) (hu : u ∈ Icc a b)
            (hs : ∀ c ∈ P, t < c ↔ u < c) : dist (f t) (f u) < ε := by
          have hnear₁ (t u : ℝ) (ht : t ∈ Icc a b) (hu : u ∈ Icc a b)
              (htu : t ≤ u) (hs : ∀ c ∈ P, t < c ↔ u < c) : dist t u < δ := by
            by_contra! hfar
            have hfar' : δ ≤ u - t := by simpa [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr htu)] using hfar
            let r : ℝ := (t + u) / 2
            have hrI : r ∈ Icc a b := by dsimp [r]; constructor <;> linarith [ht.1, hu.2]
            obtain ⟨c, hcG, hrc⟩ := mem_iUnion₂.mp (hGcover hrI)
            have hcP : c ∈ P := by simp [P, hcG]
            have hrc' : |r - c| < δ / 4 := by simpa [Metric.mem_ball, Real.dist_eq] using hrc
            have htc : t < c := by dsimp [r] at hrc'; have := (abs_lt.mp hrc').2; linarith
            have hcu : c < u := by dsimp [r] at hrc'; have := (abs_lt.mp hrc').1; linarith
            exact (not_lt_of_ge hcu.le) ((hs c hcP).mp htc)
          have hnear : dist t u < δ := by
            rcases le_total t u with htu | hut
            · exact hnear₁ t u ht hu htu hs
            · simpa [dist_comm] using hnear₁ u t hu ht hut (fun c hc => (hs c hc).symm)
          apply hsmall t ht u hu hnear
          intro c hc
          by_cases hcI : c ∈ Icc a b
          · apply hs c
            simp only [P, Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
            exact Or.inr (Or.inr (Or.inl ⟨hc, hcI⟩))
          · change ¬ (a ≤ c ∧ c ≤ b) at hcI
            rcases not_and_or.mp hcI with hc | hc
            · have hca : c < a := lt_of_not_ge hc
              have ht' : ¬ t < c := by linarith [ht.1]
              have hu' : ¬ u < c := by linarith [hu.1]
              simp [ht', hu']
            · have hbc : b < c := lt_of_not_ge hc
              exact iff_of_true (hu.2.trans_lt hbc) (ht.2.trans_lt hbc) |>.symm
        have hcardpos : 0 < P.card := Finset.card_pos.mpr ⟨a, haP⟩
        let n := P.card - 1
        have hcard : P.card = n + 1 := by dsimp [n]; omega
        let p : Fin (n + 1) ↪o ℝ := P.orderEmbOfFin hcard
        have hp : StrictMono p := p.strictMono
        have hpP (i : Fin (n + 1)) : p i ∈ P := P.orderEmbOfFin_mem hcard i
        have hpa : p 0 = a := by
          apply le_antisymm
          · have harange : a ∈ Set.range p := by rw [Finset.range_orderEmbOfFin]; exact haP
            obtain ⟨j, hj⟩ := harange
            rw [← hj]
            exact hp.monotone (Fin.zero_le j)
          · exact (hPI _ (hpP 0)).1
        have hpb : p (Fin.last n) = b := by
          apply le_antisymm
          · exact (hPI _ (hpP (Fin.last n))).2
          · have hbrange : b ∈ Set.range p := by rw [Finset.range_orderEmbOfFin]; exact hbP
            obtain ⟨j, hj⟩ := hbrange
            rw [← hj]
            exact hp.monotone (Fin.le_last j)
        refine ⟨n, p, hp, hpa, hpb, ?_⟩
        intro i t ht
        have hpI := hPI _ (hpP i.castSucc)
        have htI : t ∈ Icc a b := ⟨hpI.1.trans ht.1, ht.2.le.trans (hPI _ (hpP i.succ)).2⟩
        apply hPsig _ _ hpI htI
        intro c hc
        constructor
        · intro hpc
          by_contra htc
          have hcnext : c < p i.succ := (le_of_not_gt htc).trans_lt ht.2
          have hcrange : c ∈ Set.range p := by rw [Finset.range_orderEmbOfFin]; exact hc
          obtain ⟨j, hj⟩ := hcrange
          rw [← hj] at hpc hcnext
          have h₁ := hp.lt_iff_lt.mp hpc
          have h₂ := hp.lt_iff_lt.mp hcnext
          have := i.isLt
          change i.val < j.val at h₁
          change j.val < i.val + 1 at h₂
          omega
        · exact fun htc => ht.1.trans_lt htc
      have hglue (f g : ℝ → ℝ) (a : ℝ) (hf : StrictMono f) (hg : StrictMono g)
          (hfc : Continuous f) (hgc : Continuous g) (heq : f a = g a) :
          StrictMono (fun t => if t ≤ a then f t else g t) ∧
            Continuous (fun t => if t ≤ a then f t else g t) := by
        constructor
        · intro t u htu
          by_cases ht : t ≤ a <;> by_cases hu : u ≤ a
          · simpa [ht, hu] using hf htu
          · simp only [ht, hu, ↓reduceIte]
            exact (hf.monotone ht).trans_lt (heq ▸ hg (lt_of_not_ge hu))
          · exact False.elim (ht (htu.le.trans hu))
          · simpa [ht, hu] using hg htu
        · exact Continuous.if_le hfc hgc continuous_id continuous_const
            (fun t ht => ht ▸ heq)
      have hinterpolate (n : ℕ) (p q : Fin (n + 1) → ℝ)
          (hp : StrictMono p) (hq : StrictMono q) (δ : ℝ)
          (hclose : ∀ i, |q i - p i| ≤ δ) :
          ∃ l : ℝ → ℝ, StrictMono l ∧ Continuous l ∧
            (∀ i, l (p i) = q i) ∧ (∀ t, |l t - t| ≤ δ) := by
        induction n with
        | zero =>
          refine ⟨fun t => t + (q 0 - p 0), ?_, continuous_id.add continuous_const, ?_, ?_⟩
          · intro t u htu
            linarith
          · intro i
            have hi : i = 0 := Fin.ext (by omega)
            subst i
            ring
          · intro t
            simpa using hclose 0
        | succ n ih =>
          have hp' : StrictMono (fun i : Fin (n + 1) => p i.castSucc) :=
            hp.comp (fun _ _ h => h)
          have hq' : StrictMono (fun i : Fin (n + 1) => q i.castSucc) :=
            hq.comp (fun _ _ h => h)
          obtain ⟨l, hlm, hlc, hlp, hld⟩ := ih
            (fun i => p i.castSucc) (fun i => q i.castSucc) hp' hq' (fun i => hclose i.castSucc)
          let P := p (Fin.last n).castSucc
          let P' := p (Fin.last (n + 1))
          let Q := q (Fin.last n).castSucc
          let Q' := q (Fin.last (n + 1))
          have hPP : P < P' := hp (Fin.castSucc_lt_last _)
          have hQQ : Q < Q' := hq (Fin.castSucc_lt_last _)
          let m : ℝ := (Q' - Q) / (P' - P)
          have hm : 0 < m := div_pos (sub_pos.mpr hQQ) (sub_pos.mpr hPP)
          let g : ℝ → ℝ := fun t => Q + m * (t - P)
          have hgm : StrictMono g := by
            intro t u htu
            dsimp [g]
            nlinarith
          have hgc : Continuous g := by dsimp [g]; fun_prop
          have hgP : g P = Q := by simp [g]
          have hgP' : g P' = Q' := by
            dsimp [g, m]
            rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hPP.ne')]
            ring
          let r : ℝ → ℝ := fun t => t + (Q' - P')
          have hrm : StrictMono r := by intro t u h; dsimp [r]; linarith
          have hrc : Continuous r := continuous_id.add continuous_const
          have hrP' : r P' = Q' := by dsimp [r]; ring
          let k : ℝ → ℝ := fun t => if t ≤ P' then g t else r t
          obtain ⟨hkm, hkc⟩ := hglue g r P' hgm hrm hgc hrc (hgP'.trans hrP'.symm)
          have hkP : k P = Q := by simp [k, hPP.le, hgP]
          have hlP : l P = Q := hlp (Fin.last n)
          let l' : ℝ → ℝ := fun t => if t ≤ P then l t else k t
          obtain ⟨hl'm, hl'c⟩ := hglue l k P hlm hkm hlc hkc (hlP.trans hkP.symm)
          refine ⟨l', hl'm, hl'c, ?_, ?_⟩
          · intro i
            refine Fin.lastCases ?_ (fun j => ?_) i
            · change l' P' = Q'
              simp only [l', if_neg (not_le.mpr hPP), k, if_pos le_rfl, hgP']
            · have hj : p j.castSucc ≤ P := hp.monotone (by
                change j.val ≤ n
                exact Nat.le_of_lt_succ j.isLt)
              simp only [l', if_pos hj]
              exact hlp j
          · intro t
            by_cases ht : t ≤ P
            · simpa only [l', if_pos ht] using hld t
            · simp only [l', if_neg ht]
              by_cases ht' : t ≤ P'
              · simp only [k, if_pos ht']
                have h₀ := abs_le.mp (hclose (Fin.last n).castSucc)
                have h₁ := abs_le.mp (hclose (Fin.last (n + 1)))
                have hPt : P ≤ t := (lt_of_not_ge ht).le
                have hgap : 0 < P' - P := sub_pos.mpr hPP
                have hformula : g t - t =
                    ((P' - t) * (Q - P) + (t - P) * (Q' - P')) / (P' - P) := by
                  dsimp [g, m]
                  field_simp
                  <;> ring
                rw [hformula]
                apply abs_le.mpr
                constructor
                · apply (le_div_iff₀ hgap).mpr
                  have hA := mul_nonneg (sub_nonneg.mpr ht') (show 0 ≤ (Q - P) + δ by
                    dsimp [P, Q]; linarith)
                  have hB := mul_nonneg (sub_nonneg.mpr hPt) (show 0 ≤ (Q' - P') + δ by
                    dsimp [P', Q']; linarith)
                  nlinarith
                · apply (div_le_iff₀ hgap).mpr
                  have hA := mul_nonneg (sub_nonneg.mpr ht') (show 0 ≤ δ - (Q - P) by
                    dsimp [P, Q]; linarith)
                  have hB := mul_nonneg (sub_nonneg.mpr hPt) (show 0 ≤ δ - (Q' - P') by
                    dsimp [P', Q']; linarith)
                  nlinarith
              · simpa [k, ht', r] using hclose (Fin.last (n + 1))
      have hinterval_index (n : ℕ) (p : Fin (n + 1) → ℝ) (t : ℝ)
          (ht₀ : p 0 ≤ t) (ht₁ : t < p (Fin.last n)) :
          ∃ i : Fin n, t ∈ Ico (p i.castSucc) (p i.succ) := by
        let F : Finset (Fin (n + 1)) := Finset.univ.filter (fun i => p i ≤ t)
        have h0F : (0 : Fin (n + 1)) ∈ F := by simp [F, ht₀]
        have hF : F.Nonempty := ⟨0, h0F⟩
        let j := F.max' hF
        have hjF : j ∈ F := Finset.max'_mem _ _
        have hjp : p j ≤ t := (Finset.mem_filter.mp hjF).2
        have hjn : j.val < n := by
          by_contra! h
          have hj : j = Fin.last n := Fin.ext (by have := j.isLt; dsimp at *; omega)
          rw [hj] at hjp
          linarith
        let i : Fin n := ⟨j.val, hjn⟩
        have hij : i.castSucc = j := Fin.ext rfl
        refine ⟨i, by simpa [hij] using hjp, ?_⟩
        by_contra! h
        have hsF : i.succ ∈ F := by simp [F, h]
        have hsj : i.succ ≤ j := Finset.le_max' _ _ hsF
        change j.val + 1 ≤ j.val at hsj
        omega
      have hopen_to_half (f : ℝ → S) (hf : IsCadlagOn T f)
          (a b : ℝ) (hab : a < b) (hI : Icc a b ⊆ T) (C : Set S) (hC : IsClosed C)
          (h : ∀ t ∈ Ioo a b, f t ∈ C) : ∀ t ∈ Ico a b, f t ∈ C := by
        intro t ht
        rcases eq_or_lt_of_le ht.1 with rfl | hat
        · haveI : NeBot (𝓝[Ioo a b] a) := left_nhdsWithin_Ioo_neBot hab
          have hsub : Ioo a b ⊆ T ∩ Ici a := by
            intro r hr
            exact ⟨hI ⟨hr.1.le, hr.2.le⟩, hr.1.le⟩
          have hc := (hf a (hI ⟨le_rfl, hab.le⟩)).1.tendsto.mono_left (nhdsWithin_mono a hsub)
          apply hC.mem_of_tendsto hc
          filter_upwards [self_mem_nhdsWithin] with r hr
          exact h r hr
        · exact h t ⟨hat, ht.2⟩
      have hwordpair (n : ℕ) (p q : Fin (n + 1) → ℝ) (hp : StrictMono p) (hq : StrictMono q)
          (a b δ ε : ℝ) (ha : p 0 = a) (ha' : q 0 = a)
          (hb : p (Fin.last n) = b) (hb' : q (Fin.last n) = b)
          (hclose : ∀ i, |q i - p i| ≤ δ) (f g : ℝ → S) (s : Fin n → S)
          (hf : ∀ i : Fin n, ∀ t ∈ Ico (p i.castSucc) (p i.succ), dist (f t) (s i) ≤ ε)
          (hg : ∀ i : Fin n, ∀ t ∈ Ico (q i.castSucc) (q i.succ), dist (g t) (s i) ≤ ε)
          (hterm : dist (g b) (f b) ≤ 2 * ε) :
          j1Dist a b g f ≤ ENNReal.ofReal (max δ (2 * ε)) := by
        obtain ⟨l, hlm, hlc, hlp, hld⟩ := hinterpolate n q p hq hp δ
          (fun i => by simpa [abs_sub_comm] using hclose i)
        have hla : l a = a := by simpa only [ha, ha'] using hlp 0
        have hlb : l b = b := by simpa only [hb, hb'] using hlp (Fin.last n)
        have hl : IsTimeChange a b l := ⟨hlm.strictMonoOn _, hlc.continuousOn,
          by rw [hlc.image_Icc_of_strictMono hlm, hla, hlb]⟩
        refine iInf_le_of_le l (iInf_le_of_le hl (max_le ?_ ?_))
        · apply iSup_le
          intro t
          apply iSup_le
          intro ht
          rw [edist_dist]
          apply ENNReal.ofReal_le_ofReal
          simpa [Real.dist_eq] using (hld t).trans (le_max_left δ (2 * ε))
        · apply iSup_le
          intro t
          apply iSup_le
          intro ht
          rw [edist_dist]
          apply ENNReal.ofReal_le_ofReal
          apply le_trans _ (le_max_right δ (2 * ε))
          change dist (g t) (f (l t)) ≤ 2 * ε
          by_cases htb : t = b
          · simpa only [htb, hlb] using hterm
          · obtain ⟨i, hi⟩ := hinterval_index n q t (ha' ▸ ht.1)
              (hb' ▸ lt_of_le_of_ne ht.2 htb)
            have hli : l t ∈ Ico (p i.castSucc) (p i.succ) := by
              constructor
              · simpa only [hlp] using hlm.monotone hi.1
              · simpa only [hlp] using hlm hi.2
            have h₁ := hg i t hi
            have h₂ := hf i (l t) hli
            have hh := dist_triangle (g t) (s i) (f (l t))
            rw [dist_comm (s i) (f (l t))] at hh
            linarith
      have hclosedrange (x : DPath T S) (a b : ℝ) (C : Set S) (hC : IsClosed C) :
          (∀ t ∈ E, a < t.1 → t.1 < b → evalD t x ∈ C) ↔
            (∀ t : T, a < t.1 → t.1 < b → evalD t x ∈ C) := by
        constructor
        · intro h t hat htb
          obtain ⟨ts, hts, htime, hval⟩ := hevalapprox t
          have hevent := htime.eventually (isOpen_Ioo.mem_nhds ⟨hat, htb⟩)
          apply hC.mem_of_tendsto (hval x)
          filter_upwards [hevent] with n hn
          exact h (ts n) (hts n) hn.1 hn.2
        · intro h t ht
          exact h t
      have hcompact_choice {P : Type} [TopologicalSpace P] {ι : Type} [Countable ι]
          (K : Set P) (hK : IsCompact K) (A : ι → Set P) (hA : ∀ i, IsClosed (A i))
          (B : ι → Set (DPath T S)) (hB : ∀ i, @MeasurableSet _ (cylinder T) (B i)) :
          @MeasurableSet _ (cylinder T)
            {x | ∃ p ∈ K, ∀ i, x ∈ B i → p ∈ A i} := by
        letI : MeasurableSpace (DPath T S) := cylinder T
        have hfinite (F : Finset ι) : MeasurableSet
            {x | ∃ p ∈ K, ∀ i ∈ F, x ∈ B i → p ∈ A i} := by
          let M (q : F → Bool) : Set (DPath T S) :=
            (⋂ i : F, if q i = true then B i.1 else (B i.1)ᶜ) ∩
            {x | ∃ p ∈ K, ∀ i : F, q i = true → p ∈ A i.1}
          have hM (q : F → Bool) : MeasurableSet (M q) := by
            apply MeasurableSet.inter
            · apply MeasurableSet.iInter
              intro i
              split_ifs
              · exact hB i.1
              · exact (hB i.1).compl
            · by_cases h : ∃ p ∈ K, ∀ i : F, q i = true → p ∈ A i.1
              · simp [h]
              · simp [h]
          have heq : {x | ∃ p ∈ K, ∀ i ∈ F, x ∈ B i → p ∈ A i} = ⋃ q : F → Bool, M q := by
            ext x
            constructor
            · rintro ⟨p, hp, hpi⟩
              let q : F → Bool := fun i => decide (x ∈ B i.1)
              apply mem_iUnion.mpr
              refine ⟨q, ?_, p, hp, ?_⟩
              · apply mem_iInter.mpr
                intro i
                by_cases hi : x ∈ B i.1 <;> simp [q, hi]
              · intro i hi
                exact hpi i.1 i.2 (of_decide_eq_true hi)
            · intro hx
              obtain ⟨q, hxq⟩ := mem_iUnion.mp hx
              obtain ⟨hxB, p, hp, hpi⟩ := hxq
              refine ⟨p, hp, ?_⟩
              intro i hi hxi
              have hh := mem_iInter.mp hxB ⟨i, hi⟩
              by_cases hq : q ⟨i, hi⟩ = true
              · exact hpi ⟨i, hi⟩ hq
              · simpa [hq, hxi] using hh
          rw [heq]
          exact MeasurableSet.iUnion hM
        have heq : {x | ∃ p ∈ K, ∀ i, x ∈ B i → p ∈ A i} =
            ⋂ F : Finset ι, {x | ∃ p ∈ K, ∀ i ∈ F, x ∈ B i → p ∈ A i} := by
          ext x
          simp only [mem_setOf_eq, mem_iInter]
          constructor
          · rintro ⟨p, hp, hpi⟩ F
            exact ⟨p, hp, fun i _ hi => hpi i hi⟩
          · intro hx
            let C (i : ι) : Set P := if x ∈ B i then A i else univ
            have hC (i : ι) : IsClosed (C i) := by
              dsimp [C]
              split_ifs
              · exact hA i
              · exact isClosed_univ
            have hF (F : Finset ι) : (K ∩ ⋂ i ∈ F, C i).Nonempty := by
              obtain ⟨p, hp, hpi⟩ := hx F
              refine ⟨p, hp, mem_iInter.mpr fun i => mem_iInter.mpr fun hi => ?_⟩
              dsimp [C]
              split_ifs with h
              · exact hpi i hi h
              · trivial
            obtain ⟨p, hp, hpi⟩ := hK.inter_iInter_nonempty C hC hF
            refine ⟨p, hp, ?_⟩
            intro i hi
            have hh := mem_iInter.mp hpi i
            simpa [C, hi] using hh
        rw [heq]
        exact MeasurableSet.iInter hfinite
      have hmevalcyl (t : T) : @Measurable _ _ (cylinder T) (borel S) (evalD t) :=
        Measurable.of_comap_le (le_iSup (fun t : T => MeasurableSpace.comap (evalD t) (borel S)) t)
      have hwordmeas (n : ℕ) (K : Set (Fin (n + 1) → ℝ)) (hK : IsCompact K)
          (C : Fin n → Set S) (hC : ∀ i, IsClosed (C i)) :
          @MeasurableSet _ (cylinder T) {x : DPath T S | ∃ p ∈ K,
            ∀ i : Fin n, ∀ t : T, p i.castSucc < t.1 → t.1 < p i.succ → evalD t x ∈ C i} := by
        letI : Countable E := hE.to_subtype
        let A (z : Fin n × E) : Set (Fin (n + 1) → ℝ) :=
          {p | ¬ (p z.1.castSucc < z.2.1.1 ∧ z.2.1.1 < p z.1.succ)}
        let B (z : Fin n × E) : Set (DPath T S) := {x | evalD z.2.1 x ∉ C z.1}
        have hA (z : Fin n × E) : IsClosed (A z) := by
          change IsClosed ({p : Fin (n + 1) → ℝ |
            p z.1.castSucc < z.2.1.1 ∧ z.2.1.1 < p z.1.succ}ᶜ)
          exact ((isOpen_lt (continuous_apply _) continuous_const).inter
            (isOpen_lt continuous_const (continuous_apply _))).isClosed_compl
        have hB (z : Fin n × E) : @MeasurableSet _ (cylinder T) (B z) :=
          hmevalcyl z.2.1 ((hC z.1).isOpen_compl.measurableSet)
        have hh := hcompact_choice K hK A hA B hB
        have heq : {x | ∃ p ∈ K, ∀ z : Fin n × E, x ∈ B z → p ∈ A z} =
            {x : DPath T S | ∃ p ∈ K, ∀ i : Fin n, ∀ t : T,
              p i.castSucc < t.1 → t.1 < p i.succ → evalD t x ∈ C i} := by
          ext x
          constructor
          · rintro ⟨p, hp, h⟩
            refine ⟨p, hp, ?_⟩
            intro i
            apply (hclosedrange x _ _ _ (hC i)).mp
            intro t ht h₁ h₂
            by_contra hc
            exact h (i, ⟨t, ht⟩) hc ⟨h₁, h₂⟩
          · rintro ⟨p, hp, h⟩
            refine ⟨p, hp, ?_⟩
            intro z hz ht
            exact hz (h z.1 z.2.1 ht.1 ht.2)
        rwa [heq] at hh
      by_cases hS : Nonempty S
      swap
      · haveI : IsEmpty S := not_nonempty_iff.mp hS
        haveI : IsEmpty (DPath T S) := ⟨fun x => isEmptyElim (evalD ⟨t₀, ht₀⟩ x)⟩
        ext U
        exact ⟨fun _ => Subsingleton.measurableSet, fun _ => Subsingleton.measurableSet⟩
      letI : Nonempty S := hS
      obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq S
      let R : Set ℝ := range (fun q : ℚ => (q : ℝ)) ∪ {r | IsEndpoint T r}
      have hends : {r : ℝ | IsEndpoint T r}.Countable := by
        have hmin : Set.Subsingleton {r : ℝ | IsLeast T r} := fun a ha b hb => ha.unique hb
        have hmax : Set.Subsingleton {r : ℝ | IsGreatest T r} := fun a ha b hb => ha.unique hb
        exact hmin.countable.union hmax.countable
      have hR : R.Countable := (Set.countable_range _).union hends
      let Q : Set T := {t | t.1 ∈ R}
      have hQ : Q.Countable := hR.preimage Subtype.val_injective
      letI : Countable R := hR.to_subtype
      letI : Countable Q := hQ.to_subtype
      let Word : Type := Σ n : ℕ,
        ((Fin (n + 1) → R) × (Fin (n + 1) → R)) × ((Fin n → ℕ) × ℚ)
      let Code : Type := Word ⊕ (Q × ℕ × ℚ)
      let W (q : Word) : Set (DPath T S) :=
        {x | ∃ p ∈ Set.pi univ (fun i => Icc (q.2.1.1 i).1 (q.2.1.2 i).1),
          ∀ i : Fin q.1, ∀ t : T, p i.castSucc < t.1 → t.1 < p i.succ →
            evalD t x ∈ Metric.closedBall (d (q.2.2.1 i)) (q.2.2.2 : ℝ)}
      let B : Code → Set (DPath T S) := fun c => match c with
        | Sum.inl q => W q
        | Sum.inr q => {x | evalD q.1.1 x ∈ Metric.closedBall (d q.2.1) (q.2.2 : ℝ)}
      have hBm (c : Code) : @MeasurableSet _ (cylinder T) (B c) := by
        cases c with
        | inl q =>
          exact hwordmeas q.1 _ (isCompact_univ_pi fun _ => isCompact_Icc)
            _ (fun _ => Metric.isClosed_closedBall)
        | inr q => exact hmevalcyl q.1.1 Metric.isClosed_closedBall.measurableSet
      let N (F : Finset Code) : Set (DPath T S) := ⋂ c ∈ F, B c
      have hNm (F : Finset Code) : @MeasurableSet _ (cylinder T) (N F) :=
        MeasurableSet.biInter (Finset.finite_toSet F).countable (fun c _ => hBm c)
      have hcompactcell (x : DPath T S) (a b : ℝ) (haR : a ∈ R) (hbR : b ∈ R)
          (haT : a ∈ T) (hbT : b ∈ T) (hab : a < b) (ε : ℝ) (hε : 0 < ε) :
          ∃ F : Finset Code, x ∈ N F ∧ ∀ y ∈ N F,
            j1Dist a b (repr y) (repr x) ≤ ENNReal.ofReal ε := by
        obtain ⟨ρ, hρ, hρε⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 4 by positivity)
        obtain ⟨n, p, hp, hpa, hpb, hsmall⟩ :=
          hfinite_partition (repr x) (hreprcad x) a b hab (hT.out haT hbT) (ρ / 2) (by positivity)
        have hn : 0 < n := by
          by_contra! h
          have hn : n = 0 := by omega
          subst n
          have hi : (Fin.last 0 : Fin 1) = 0 := by decide
          rw [hi, hpa] at hpb
          exact hab.ne hpb
        haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
        let gap (i : Fin n) : ℝ := (p i.succ - p i.castSucc) / 4
        let η₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty gap
        have hη₀ : 0 < η₀ := by
          dsimp [η₀]
          rw [Finset.lt_inf'_iff]
          intro i hi
          dsimp [gap]
          exact div_pos (sub_pos.mpr (hp ((show i.castSucc < i.succ from Fin.castSucc_lt_succ)))) (by norm_num)
        let η := min η₀ (ε / 2)
        have hη : 0 < η := lt_min hη₀ (by positivity)
        have hηgap (i : Fin n) : η ≤ gap i :=
          (min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))
        have hw (i : Fin (n + 1)) : ∃ L U : R,
            L.1 ≤ p i ∧ p i ≤ U.1 ∧ p i - η < L.1 ∧ U.1 < p i + η ∧
              (p i ∈ R → L.1 = p i ∧ U.1 = p i) := by
          by_cases hi : p i ∈ R
          · exact ⟨⟨p i, hi⟩, ⟨p i, hi⟩, le_rfl, le_rfl, by linarith, by linarith, fun _ => ⟨rfl, rfl⟩⟩
          · obtain ⟨l, hl₁, hl₂⟩ := exists_rat_btwn (sub_lt_self (p i) hη)
            obtain ⟨u, hu₁, hu₂⟩ := exists_rat_btwn (lt_add_of_pos_right (p i) hη)
            exact ⟨⟨l, Or.inl ⟨l, rfl⟩⟩, ⟨u, Or.inl ⟨u, rfl⟩⟩,
              hl₂.le, hu₁.le, hl₁, hu₂, fun h => False.elim (hi h)⟩
        choose L U hw using hw
        have hcenter (i : Fin n) : ∃ k : ℕ, dist (repr x (p i.castSucc)) (d k) < (ρ : ℝ) / 2 :=
          Metric.denseRange_iff.mp hd _ _ (by positivity)
        choose s hs using hcenter
        let w : Word := ⟨n, (L, U), s, ρ⟩
        have hpK : p ∈ Set.pi univ (fun i => Icc (L i).1 (U i).1) := by
          intro i hi
          exact ⟨(hw i).1, (hw i).2.1⟩
        have hpI (i : Fin (n + 1)) : p i ∈ Icc a b := by
          constructor
          · rw [← hpa]
            exact hp.monotone (Fin.zero_le i)
          · rw [← hpb]
            exact hp.monotone (Fin.le_last i)
        have hxs (i : Fin n) (t : ℝ) (ht : t ∈ Ico (p i.castSucc) (p i.succ)) :
            dist (repr x t) (d (s i)) ≤ ρ := by
          have h₁ := hsmall i t ht
          have h₂ := hs i
          have hh := dist_triangle (repr x t) (repr x (p i.castSucc)) (d (s i))
          rw [dist_comm (repr x t) (repr x (p i.castSucc))] at hh
          linarith
        have hxw : x ∈ W w := by
          refine ⟨p, hpK, ?_⟩
          intro i t ht₁ ht₂
          change dist (evalD t x) (d (s i)) ≤ (ρ : ℝ)
          simpa only [hrepr x t t.2, evalD] using hxs i t ⟨ht₁.le, ht₂⟩
        obtain ⟨kb, hkb⟩ := Metric.denseRange_iff.mp hd (evalD ⟨b, hbT⟩ x) ((ρ : ℝ) / 2) (by positivity)
        let cb : Code := Sum.inr (⟨⟨b, hbT⟩, hbR⟩, kb, ρ)
        let F : Finset Code := {Sum.inl w, cb}
        have hxF : x ∈ N F := by
          apply mem_iInter₂.mpr
          intro c hc
          simp only [F, Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with rfl | rfl
          · exact hxw
          · change dist (evalD ⟨b, hbT⟩ x) (d kb) ≤ (ρ : ℝ)
            linarith
        refine ⟨F, hxF, ?_⟩
        intro y hy
        have hyw : y ∈ W w := mem_iInter₂.mp hy (Sum.inl w) (by simp [F])
        obtain ⟨q, hqK, hys⟩ := hyw
        have hqnear (i : Fin (n + 1)) : |q i - p i| ≤ η := by
          have hqi := hqK i (mem_univ i)
          apply abs_le.mpr
          constructor <;> linarith [(hw i).2.2.1, (hw i).2.2.2.1, hqi.1, hqi.2]
        have hqm : StrictMono q := by
          apply Fin.strictMono_iff_lt_succ.mpr
          intro i
          have h₁ := abs_le.mp (hqnear i.castSucc)
          have h₂ := abs_le.mp (hqnear i.succ)
          have hg := hηgap i
          dsimp [gap] at hg
          have hpi := hp ((show i.castSucc < i.succ from Fin.castSucc_lt_succ))
          linarith
        have hqeq (i : Fin (n + 1)) (hi : p i ∈ R) : q i = p i := by
          have hqi := hqK i (mem_univ i)
          have hh := (hw i).2.2.2.2 hi
          change (L i).1 ≤ q i ∧ q i ≤ (U i).1 at hqi
          rw [hh.1, hh.2] at hqi
          exact le_antisymm hqi.2 hqi.1
        have hqa : q 0 = a := (hqeq 0 (hpa ▸ haR)).trans hpa
        have hqb : q (Fin.last n) = b := (hqeq _ (hpb ▸ hbR)).trans hpb
        have hqI (i : Fin (n + 1)) : q i ∈ Icc a b := by
          constructor
          · rw [← hqa]; exact hqm.monotone (Fin.zero_le i)
          · rw [← hqb]; exact hqm.monotone (Fin.le_last i)
        have hyhalf (i : Fin n) : ∀ t ∈ Ico (q i.castSucc) (q i.succ),
            dist (repr y t) (d (s i)) ≤ (ρ : ℝ) := by
          apply hopen_to_half (repr y) (hreprcad y) _ _ (hqm ((show i.castSucc < i.succ from Fin.castSucc_lt_succ)))
            ((hT.out haT hbT).trans' (Icc_subset_Icc (hqI i.castSucc).1 (hqI i.succ).2))
            (Metric.closedBall (d (s i)) ρ) Metric.isClosed_closedBall
          intro t ht
          have htT := hT.out haT hbT ⟨(hqI i.castSucc).1.trans ht.1.le, ht.2.le.trans (hqI i.succ).2⟩
          have hh := hys i ⟨t, htT⟩ ht.1 ht.2
          simpa only [hrepr y t htT, evalD] using hh
        have hterm : dist (repr y b) (repr x b) ≤ 2 * (ρ : ℝ) := by
          have hyb := mem_iInter₂.mp hy cb (by simp [F])
          change dist (evalD ⟨b, hbT⟩ y) (d kb) ≤ (ρ : ℝ) at hyb
          rw [hrepr y b hbT, hrepr x b hbT]
          have hh := dist_triangle (evalD ⟨b, hbT⟩ y) (d kb) (evalD ⟨b, hbT⟩ x)
          rw [dist_comm (d kb) (evalD ⟨b, hbT⟩ x)] at hh
          change dist (evalD ⟨b, hbT⟩ y) (evalD ⟨b, hbT⟩ x) ≤ _
          linarith
        apply (hwordpair n p q hp hqm a b η ρ hpa hqa hpb hqb hqnear
          (repr x) (repr y) (fun i => d (s i)) hxs hyhalf hterm).trans
        apply ENNReal.ofReal_le_ofReal
        apply max_le
        · exact (min_le_right _ _).trans (by linarith)
        · linarith
      have hjapprox {A B : ℝ} {fs : ℕ → ℝ → S} {f : ℝ → S}
          (hc : J1TendstoOn A B fs f) (ε : ℝ) (hε : 0 < ε) :
          ∀ᶠ n in atTop, ∃ l : ℝ → ℝ, IsTimeChange A B l ∧
            ∀ t ∈ Icc A B, dist (l t) t < ε ∧ dist (fs n t) (f (l t)) < ε := by
        have hh : ∀ᶠ n in atTop, j1Dist A B (fs n) f < ENNReal.ofReal ε :=
          hc.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hε))
        filter_upwards [hh] with n hn
        unfold j1Dist at hn
        obtain ⟨l, hl⟩ := iInf_lt_iff.mp hn
        obtain ⟨hl, hd⟩ := iInf_lt_iff.mp hl
        refine ⟨l, hl, ?_⟩
        intro t ht
        have h₁ : edist (l t) t ≤ supDist A B l id := by
          exact le_iSup_of_le t (le_iSup (fun _ : t ∈ Icc A B => edist (l t) t) ht)
        have h₂ : edist (fs n t) (f (l t)) ≤ supDist A B (fs n) (f ∘ l) := by
          exact le_iSup_of_le t (le_iSup (fun _ : t ∈ Icc A B => edist (fs n t) (f (l t))) ht)
        have hh₁ := h₁.trans_lt (max_lt_iff.mp hd).1
        have hh₂ := h₂.trans_lt (max_lt_iff.mp hd).2
        rw [edist_dist] at hh₁ hh₂
        exact ⟨(ENNReal.ofReal_lt_ofReal_iff hε).mp hh₁,
          (ENNReal.ofReal_lt_ofReal_iff hε).mp hh₂⟩
      have hglobalize {A B : ℝ} (hAB : A ≤ B) (l : ℝ → ℝ) (hl : IsTimeChange A B l) :
          ∃ L : ℝ → ℝ, StrictMono L ∧ Continuous L ∧ EqOn L l (Icc A B) ∧ L A = A ∧ L B = B := by
        have hA : A ∈ Icc A B := ⟨le_rfl, hAB⟩
        have hB : B ∈ Icc A B := ⟨hAB, le_rfl⟩
        have hmap (t : ℝ) (ht : t ∈ Icc A B) : l t ∈ Icc A B :=
          hl.2.2 ▸ mem_image_of_mem l ht
        have hlA : l A = A := by
          obtain ⟨t, ht, hlt⟩ := (show A ∈ l '' Icc A B from hl.2.2.symm ▸ hA)
          have hm := hl.1.monotoneOn hA ht ht.1
          exact le_antisymm (hlt ▸ hm) (hmap A hA).1
        have hlB : l B = B := by
          obtain ⟨t, ht, hlt⟩ := (show B ∈ l '' Icc A B from hl.2.2.symm ▸ hB)
          have hm := hl.1.monotoneOn ht hB ht.2
          exact le_antisymm (hmap B hB).2 (hlt ▸ hm)
        let l₀ : ℝ → ℝ := Set.IccExtend hAB (fun t : Icc A B => l t)
        have hl₀c : Continuous l₀ :=
          (continuousOn_iff_continuous_restrict.mp hl.2.1).Icc_extend' (h := hAB)
        let L : ℝ → ℝ := fun t => l₀ t + max 0 (t - B) - max 0 (A - t)
        have hLc : Continuous L := by dsimp [L]; fun_prop
        have hLin (t : ℝ) (ht : t ∈ Icc A B) : L t = l t := by
          dsimp [L, l₀]
          rw [Set.IccExtend_of_mem hAB _ ht]
          rw [max_eq_left (sub_nonpos.mpr ht.2), max_eq_left (sub_nonpos.mpr ht.1)]
          ring
        have hLleft (t : ℝ) (ht : t ≤ A) : L t = t := by
          dsimp [L, l₀]
          rw [Set.IccExtend_of_le_left hAB _ ht, hlA]
          rw [max_eq_left (by linarith), max_eq_right (sub_nonneg.mpr ht)]
          ring
        have hLright (t : ℝ) (ht : B ≤ t) : L t = t := by
          dsimp [L, l₀]
          rw [Set.IccExtend_of_right_le hAB _ ht, hlB]
          rw [max_eq_right (sub_nonneg.mpr ht), max_eq_left (by linarith)]
          ring
        refine ⟨L, ?_, hLc, hLin, (hLin A hA).trans hlA, (hLin B hB).trans hlB⟩
        intro t u htu
        by_cases htA : t < A
        · rw [hLleft t htA.le]
          by_cases huA : u ≤ A
          · rw [hLleft u huA]; exact htu
          · by_cases huB : u ≤ B
            · rw [hLin u ⟨(lt_of_not_ge huA).le, huB⟩]
              exact htA.trans_le (hmap u ⟨(lt_of_not_ge huA).le, huB⟩).1
            · rw [hLright u (lt_of_not_ge huB).le]; exact htu
        · have htA' : A ≤ t := le_of_not_gt htA
          by_cases htB : t ≤ B
          · rw [hLin t ⟨htA', htB⟩]
            by_cases huB : u ≤ B
            · rw [hLin u ⟨htA'.trans htu.le, huB⟩]
              exact hl.1 ⟨htA', htB⟩ ⟨htA'.trans htu.le, huB⟩ htu
            · rw [hLright u (lt_of_not_ge huB).le]
              exact (hmap t ⟨htA', htB⟩).2.trans_lt (lt_of_not_ge huB)
          · rw [hLright t (lt_of_not_ge htB).le,
              hLright u ((lt_of_not_ge htB).trans htu).le]
            exact htu
      have hjpoint {A B t : ℝ} {fs : ℕ → ℝ → S} {f : ℝ → S}
          (hc : J1TendstoOn A B fs f) (hI : Icc A B ⊆ T) (ht : t ∈ Icc A B)
          (hf : ContinuousWithinAt f T t) : Tendsto (fun n => fs n t) atTop (𝓝 (f t)) := by
        apply Metric.tendsto_nhds.mpr
        intro ε hε
        obtain ⟨δ, hδ, hsmall⟩ := Metric.continuousWithinAt_iff.mp hf (ε / 2) (by positivity)
        have hh := hjapprox hc (min δ (ε / 2)) (lt_min hδ (by positivity))
        filter_upwards [hh] with n hn
        obtain ⟨l, hl, hnear⟩ := hn
        have hltT : l t ∈ T := hI (hl.2.2 ▸ mem_image_of_mem l ht)
        have h₁ := (hnear t ht).1.trans_le (min_le_left _ _)
        have h₂ := (hnear t ht).2.trans_le (min_le_right _ _)
        have h₃ := hsmall hltT h₁
        exact lt_of_le_of_lt (dist_triangle (fs n t) (f (l t)) (f t)) (by linarith)
      have hcutleft {A B a : ℝ} {fs : ℕ → ℝ → S} {f : ℝ → S}
          (hAa : A ≤ a) (haB : a < B) (hc : J1TendstoOn A B fs f)
          (hf : ContinuousWithinAt f (Icc A B) a) : J1TendstoOn a B fs f := by
        apply ENNReal.tendsto_nhds_zero.mpr
        intro e he
        by_cases hetop : e = ⊤
        · simp [hetop]
        let ε := e.toReal
        have hε : 0 < ε := ENNReal.toReal_pos he.ne' hetop
        obtain ⟨δ, hδ, hsmall⟩ := Metric.continuousWithinAt_iff.mp hf (ε / 3) (by positivity)
        let γ := min (min ((B - a) / 4) (δ / 4)) (ε / 4)
        have hγ : 0 < γ := lt_min (lt_min (by linarith) (by positivity)) (by positivity)
        have hγB : γ ≤ (B - a) / 4 := (min_le_left _ _).trans (min_le_left _ _)
        have hγδ : γ ≤ δ / 4 := (min_le_left _ _).trans (min_le_right _ _)
        have hγε : γ ≤ ε / 4 := min_le_right _ _
        let u := a + γ
        have hau : a < u := by dsimp [u]; linarith
        have huB : u < B := by dsimp [u]; linarith
        have hAB : A ≤ B := hAa.trans haB.le
        have hh := hjapprox hc γ hγ
        filter_upwards [hh] with n hn
        obtain ⟨l, hl, hnear⟩ := hn
        obtain ⟨L, hLm, hLc, hLl, hLA, hLB⟩ := hglobalize hAB l hl
        have hnear' (t : ℝ) (ht : t ∈ Icc A B) :
            dist (L t) t < γ ∧ dist (fs n t) (f (L t)) < γ := by
          simpa only [hLl ht] using hnear t ht
        have huI : u ∈ Icc A B := ⟨hAa.trans hau.le, huB.le⟩
        have hlu := (hnear' u huI).1
        have halu : a < L u := by
          rw [Real.dist_eq] at hlu
          have := (abs_lt.mp hlu).1
          dsimp [u] at this
          linarith
        let g : ℝ → ℝ := fun t => a + (L u - a) / (u - a) * (t - a)
        have hgm : StrictMono g := by
          have hs : 0 < (L u - a) / (u - a) := div_pos (sub_pos.mpr halu) (sub_pos.mpr hau)
          intro t v htv
          dsimp [g]
          nlinarith
        have hgc : Continuous g := by dsimp [g]; fun_prop
        have hga : g a = a := by simp [g]
        have hgu : g u = L u := by
          dsimp [g]
          rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hau.ne')]
          ring
        let k : ℝ → ℝ := fun t => if t ≤ u then g t else L t
        obtain ⟨hkm, hkc⟩ := hglue g L u hgm hLm hgc hLc hgu
        change StrictMono k at hkm
        change Continuous k at hkc
        have hka : k a = a := by simp [k, hau.le, hga]
        have hkB : k B = B := by simp [k, not_le.mpr huB, hLB]
        have hku : k u = L u := by simp [k, hgu]
        have hk : IsTimeChange a B k := ⟨hkm.strictMonoOn _, hkc.continuousOn,
          by rw [hkc.image_Icc_of_strictMono hkm, hka, hkB]⟩
        have hbound (t : ℝ) (ht : t ∈ Icc a B) :
            dist (k t) t ≤ ε ∧ dist (fs n t) (f (k t)) ≤ ε := by
          have htI : t ∈ Icc A B := ⟨hAa.trans ht.1, ht.2⟩
          have hltI : L t ∈ Icc A B := by
            rw [hLl htI]
            exact hl.2.2 ▸ mem_image_of_mem l htI
          have hktI : k t ∈ Icc A B := by
            have hh : k t ∈ Icc a B := by rw [← hk.2.2]; exact mem_image_of_mem k ht
            exact ⟨hAa.trans hh.1, hh.2⟩
          by_cases htu : t ≤ u
          · have hktlo : a ≤ k t := by simpa only [hka] using hkm.monotone ht.1
            have hktup : k t ≤ L u := by simpa only [hku] using hkm.monotone htu
            have hlub : L u < a + 2 * γ := by
              rw [Real.dist_eq] at hlu
              have := (abs_lt.mp hlu).2
              dsimp [u] at this
              linarith
            have hltnear : dist (L t) a < δ := by
              rw [Real.dist_eq]
              apply abs_lt.mpr
              have hh := (abs_lt.mp (show |L t - t| < γ by simpa [Real.dist_eq] using (hnear' t htI).1))
              dsimp [u] at htu
              constructor <;> linarith [ht.1]
            have hktnear : dist (k t) a < δ := by
              rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hktlo)]
              linarith
            have h₁ := hsmall hltI hltnear
            have h₂ := hsmall hktI hktnear
            have h₃ := (hnear' t htI).2
            have htriangle := dist_triangle (fs n t) (f (L t)) (f (k t))
            have htriangle' := dist_triangle (f (L t)) (f a) (f (k t))
            rw [dist_comm (f a) (f (k t))] at htriangle'
            constructor
            · rw [Real.dist_eq]
              apply abs_le.mpr
              dsimp [u] at htu
              constructor <;> linarith [ht.1]
            · linarith
          · simp only [k, if_neg htu]
            exact ⟨((hnear' t htI).1.le.trans (by linarith)),
              ((hnear' t htI).2.le.trans (by linarith))⟩
        have hd : j1Dist a B (fs n) f ≤ ENNReal.ofReal ε := by
          refine iInf_le_of_le k (iInf_le_of_le hk (max_le ?_ ?_))
          · exact iSup_le fun t => iSup_le fun ht => by
              rw [edist_dist]
              exact ENNReal.ofReal_le_ofReal (hbound t ht).1
          · exact iSup_le fun t => iSup_le fun ht => by
              rw [edist_dist]
              exact ENNReal.ofReal_le_ofReal (hbound t ht).2
        simpa only [ε, ENNReal.ofReal_toReal hetop] using hd
      have hnegSup (A B : ℝ) (h : ℝ → ENNReal) :
          (⨆ t ∈ Icc (-B) (-A), h (-t)) = ⨆ t ∈ Icc A B, h t := by
        apply le_antisymm
        · apply iSup_le
          intro t
          apply iSup_le
          intro ht
          exact le_iSup_of_le (-t) (le_iSup_of_le (show -t ∈ Icc A B by
            constructor <;> linarith [ht.1, ht.2]) le_rfl)
        · apply iSup_le
          intro t
          apply iSup_le
          intro ht
          have hh : h (-(-t)) ≤ ⨆ u ∈ Icc (-B) (-A), h (-u) :=
            le_iSup_of_le (-t) (le_iSup_of_le (by constructor <;> linarith [ht.1, ht.2]) le_rfl)
          simpa only [neg_neg] using hh
      have hnegDist (A B : ℝ) (f g : ℝ → S) :
          j1Dist (-B) (-A) (fun t => f (-t)) (fun t => g (-t)) = j1Dist A B f g := by
        have hle (A B : ℝ) (f g : ℝ → S) :
            j1Dist (-B) (-A) (fun t => f (-t)) (fun t => g (-t)) ≤ j1Dist A B f g := by
          apply le_iInf
          intro l
          apply le_iInf
          intro hl
          let lr : ℝ → ℝ := fun t => -l (-t)
          have hn (t : ℝ) (ht : t ∈ Icc (-B) (-A)) : -t ∈ Icc A B := by
            constructor <;> linarith [ht.1, ht.2]
          have hlr : IsTimeChange (-B) (-A) lr := by
            refine ⟨?_, ?_, ?_⟩
            · intro t ht u hu htu
              exact neg_lt_neg (hl.1 (hn u hu) (hn t ht) (neg_lt_neg htu))
            · exact (hl.2.1.comp continuous_neg.continuousOn hn).neg
            · ext r
              constructor
              · rintro ⟨t, ht, rfl⟩
                have hh : l (-t) ∈ Icc A B := hl.2.2 ▸ mem_image_of_mem l (hn t ht)
                dsimp [lr]
                constructor <;> linarith [hh.1, hh.2]
              · intro hr
                have hnr : -r ∈ Icc A B := hn r hr
                obtain ⟨t, ht, hlt⟩ := (show -r ∈ l '' Icc A B from hl.2.2.symm ▸ hnr)
                refine ⟨-t, ?_, ?_⟩
                · constructor <;> linarith [ht.1, ht.2]
                · simp [lr, hlt]
          refine iInf_le_of_le lr (iInf_le_of_le hlr ?_)
          have htime : supDist (-B) (-A) lr id = supDist A B l id := by
            unfold supDist
            have he (t : ℝ) : edist (lr t) (id t) = edist (l (-t)) (-t) := by
              dsimp [lr]
              simpa only [neg_neg] using (edist_neg_neg (l (-t)) (-t))
            simp_rw [he]
            exact hnegSup A B (fun t => edist (l t) (id t))
          have hval : supDist (-B) (-A) (fun t => f (-t)) ((fun t => g (-t)) ∘ lr) =
              supDist A B f (g ∘ l) := by
            simp only [supDist, Function.comp_apply, lr, neg_neg]
            exact hnegSup A B (fun t => edist (f t) (g (l t)))
          rw [htime, hval]
        apply le_antisymm (hle A B f g)
        have hh := hle (-B) (-A) (fun t => f (-t)) (fun t => g (-t))
        simpa only [neg_neg] using hh
      have hcutright {A B b : ℝ} {fs : ℕ → ℝ → S} {f : ℝ → S}
          (hAb : A < b) (hbB : b ≤ B) (hc : J1TendstoOn A B fs f)
          (hf : ContinuousWithinAt f (Icc A B) b) : J1TendstoOn A b fs f := by
        have hr : J1TendstoOn (-B) (-A) (fun n t => fs n (-t)) (fun t => f (-t)) := by
          change Tendsto (fun n => j1Dist (-B) (-A) (fun t => fs n (-t)) (fun t => f (-t))) atTop (𝓝 0)
          have hfun : (fun n => j1Dist (-B) (-A) (fun t => fs n (-t)) (fun t => f (-t))) =
              (fun n => j1Dist A B (fs n) f) := funext (fun n => hnegDist A B (fs n) f)
          rw [hfun]
          exact hc
        have hfr : ContinuousWithinAt (fun t => f (-t)) (Icc (-B) (-A)) (-b) := by
          have hh := hf.comp_of_eq continuous_neg.continuousWithinAt (fun (t : ℝ) (ht : t ∈ Icc (-B) (-A)) =>
            (show -t ∈ Icc A B by constructor <;> linarith [ht.1, ht.2])) (neg_neg b)
          simpa only [Function.comp_def] using hh
        have hh := hcutleft (show -B ≤ -b by linarith) (show -b < -A by linarith) hr hfr
        change Tendsto (fun n => j1Dist (-b) (-A) (fun t => fs n (-t)) (fun t => f (-t))) atTop (𝓝 0) at hh
        have hfun : (fun n => j1Dist (-b) (-A) (fun t => fs n (-t)) (fun t => f (-t))) =
            (fun n => j1Dist A b (fs n) f) := funext (fun n => hnegDist A b (fs n) f)
        rw [hfun] at hh
        exact hh
      have hleftR (a : ℝ) (ha : a ∈ T) : ∃ A ∈ R, A ∈ T ∧ A ≤ a ∧
          (¬ IsLeast T a → A < a) := by
        by_cases hmin : IsLeast T a
        · exact ⟨a, Or.inr (Or.inl hmin), ha, le_rfl, fun h => False.elim (h hmin)⟩
        · have hc : ∃ c ∈ T, c < a := by
            by_contra! h
            exact hmin ⟨ha, h⟩
          obtain ⟨c, hc, hca⟩ := hc
          obtain ⟨q, hcq, hqa⟩ := exists_rat_btwn hca
          exact ⟨q, Or.inl ⟨q, rfl⟩, hT.out hc ha ⟨hcq.le, hqa.le⟩, hqa.le, fun _ => hqa⟩
      have hrightR (b : ℝ) (hb : b ∈ T) : ∃ B ∈ R, B ∈ T ∧ b ≤ B ∧
          (¬ IsGreatest T b → b < B) ∧ (IsGreatest T b → B = b) := by
        by_cases hmax : IsGreatest T b
        · exact ⟨b, Or.inr (Or.inr hmax), hb, le_rfl,
            (fun h => False.elim (h hmax)), fun _ => rfl⟩
        · have hd : ∃ d ∈ T, b < d := by
            by_contra! h
            exact hmax ⟨hb, h⟩
          obtain ⟨d, hd, hbd⟩ := hd
          obtain ⟨q, hbq, hqd⟩ := exists_rat_btwn hbd
          exact ⟨q, Or.inl ⟨q, rfl⟩, hT.out hb hd ⟨hbq.le, hqd.le⟩, hbq.le,
            (fun _ => hbq), fun h => False.elim (hmax h)⟩
      have hRcriterion (xs : ℕ → DPath T S) (x : DPath T S)
          (hconv : ∀ a ∈ R, ∀ b ∈ R, a ∈ T → b ∈ T → a < b →
            J1TendstoOn a b (fun n => repr (xs n)) (repr x))
          (heval : ∀ t : T, t.1 ∈ R → Tendsto (fun n => evalD t (xs n)) atTop (𝓝 (evalD t x))) :
          PathSeq xs x := by
        have hrestrict : ∀ a b : ℝ, a ≤ b → Icc a b ⊆ T →
            (ContinuousWithinAt (repr x) T a ∨ IsEndpoint T a) →
            (ContinuousWithinAt (repr x) T b ∨ IsEndpoint T b) →
            J1TendstoOn a b (fun n => repr (xs n)) (repr x) := by
          intro a b hab hI ha hb
          have haT : a ∈ T := hI ⟨le_rfl, hab⟩
          have hbT : b ∈ T := hI ⟨hab, le_rfl⟩
          rcases eq_or_lt_of_le hab with rfl | hab
          · by_cases haR : a ∈ R
            · have hh := heval ⟨a, haT⟩ haR
              have he := tendsto_iff_edist_tendsto_0.mp hh
              simpa only [J1TendstoOn, hdiag, hrepr _ a haT, evalD] using he
            · have hac : ContinuousWithinAt (repr x) T a := ha.resolve_right
                (fun he => haR (Or.inr he))
              obtain ⟨A, hAR, hAT, hAa, hAl⟩ := hleftR a haT
              obtain ⟨B, hBR, hBT, haB, hBr, hBe⟩ := hrightR a haT
              have hmin : ¬ IsLeast T a := fun h => haR (Or.inr (Or.inl h))
              have hmax : ¬ IsGreatest T a := fun h => haR (Or.inr (Or.inr h))
              have hAB : A < B := (hAl hmin).trans (hBr hmax)
              have hh := hjpoint (hconv A hAR B hBR hAT hBT hAB)
                (hT.out hAT hBT) ⟨hAa, haB⟩ hac
              simpa only [J1TendstoOn, hdiag] using tendsto_iff_edist_tendsto_0.mp hh
          · by_cases haR : a ∈ R
            · by_cases hbR : b ∈ R
              · exact hconv a haR b hbR haT hbT hab
              · obtain ⟨B, hBR, hBT, hbB, hBr, hBe⟩ := hrightR b hbT
                have hbig := hconv a haR B hBR haT hBT (hab.trans_le hbB)
                have hbc : ContinuousWithinAt (repr x) T b := hb.resolve_right (fun h => hbR (Or.inr h))
                exact hcutright hab hbB hbig (hbc.mono (hT.out haT hBT))
            · obtain ⟨A, hAR, hAT, hAa, hAl⟩ := hleftR a haT
              have hac : ContinuousWithinAt (repr x) T a := ha.resolve_right (fun h => haR (Or.inr h))
              by_cases hbR : b ∈ R
              · have hbig := hconv A hAR b hbR hAT hbT (hAa.trans_lt hab)
                exact hcutleft hAa hab hbig (hac.mono (hT.out hAT hbT))
              · obtain ⟨B, hBR, hBT, hbB, hBr, hBe⟩ := hrightR b hbT
                have hbig := hconv A hAR B hBR hAT hBT (hAa.trans_lt (hab.trans_le hbB))
                have hleft := hcutleft hAa (hab.trans_le hbB) hbig (hac.mono (hT.out hAT hBT))
                have hbc : ContinuousWithinAt (repr x) T b := hb.resolve_right (fun h => hbR (Or.inr h))
                exact hcutright hab hbB hleft (hbc.mono (hT.out haT hBT))
        refine ⟨fun n => repr (xs n), repr x, fun n => hrepr (xs n), hrepr x,
          ⟨fun n => hreprcad (xs n), hreprcad x, hrestrict⟩, ?_⟩
        intro a ha hgood
        exact hrestrict a a le_rfl (by simpa using ha) hgood hgood
      have hnetwork_to_upper
          (hnetwork : ∀ x : DPath T S, ∃ F : ℕ → Finset Code,
            (∀ n, x ∈ N (F n)) ∧
              ∀ xs : ℕ → DPath T S, (∀ n, xs n ∈ N (F n)) → PathSeq xs x) :
          borel (DPath T S) ≤ cylinder T := by
        apply hupper
        intro U hU
        have heq : U = ⋃ F : {F : Finset Code // N F ⊆ U}, N F.1 := by
          ext x
          constructor
          · intro hx
            obtain ⟨F, hxF, hconv⟩ := hnetwork x
            have hsmall : ∃ n, N (F n) ⊆ U := by
              by_contra! h
              have hh : ∀ n, ∃ y, y ∈ N (F n) ∧ y ∉ U := fun n => not_subset.mp (h n)
              choose xs hxs hxsU using hh
              have hc := (hopen U).mp hU xs x (hconv xs hxs) hx
              exact (hc.and (Eventually.of_forall hxsU)).exists.elim (fun n hn => hn.2 hn.1)
            obtain ⟨n, hn⟩ := hsmall
            exact mem_iUnion.mpr ⟨⟨F n, hn⟩, hxF n⟩
          · intro hx
            obtain ⟨F, hxF⟩ := mem_iUnion.mp hx
            exact F.2 hxF
        rw [heq]
        exact MeasurableSet.iUnion fun F => hNm F.1
      apply le_antisymm
      · apply hnetwork_to_upper
        intro x
        haveI : NeBot (atTop : Filter (Finset Code)) := Filter.atTop_neBot_iff.mpr
          ⟨⟨∅⟩, ⟨fun a b => ⟨a ∪ b, Finset.subset_union_left, Finset.subset_union_right⟩⟩⟩
        obtain ⟨G, hG⟩ := Filter.exists_seq_tendsto (atTop : Filter (Finset Code))
        let F (n : ℕ) := (G n).filter (fun c => x ∈ B c)
        refine ⟨F, ?_, ?_⟩
        · intro n
          apply mem_iInter₂.mpr
          intro c hc
          exact (Finset.mem_filter.mp hc).2
        · intro xs hxs
          have hevent (H : Finset Code) (hxH : x ∈ N H) : ∀ᶠ n in atTop, xs n ∈ N H := by
            have he := hG.eventually (eventually_ge_atTop H)
            filter_upwards [he] with n hn
            apply mem_iInter₂.mpr
            intro c hc
            exact mem_iInter₂.mp (hxs n) c (Finset.mem_filter.mpr
              ⟨hn hc, mem_iInter₂.mp hxH c hc⟩)
          refine hRcriterion xs x ?_ ?_
          · intro a haR b hbR haT hbT hab
            apply ENNReal.tendsto_nhds_zero.mpr
            intro ε hε
            by_cases htop : ε = ⊤
            · simp [htop]
            have hpos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
            obtain ⟨H, hxH, hH⟩ := hcompactcell x a b haR hbR haT hbT hab ε.toReal hpos
            filter_upwards [hevent H hxH] with n hn
            simpa only [ENNReal.ofReal_toReal htop] using hH (xs n) hn
          · intro t htR
            apply Metric.tendsto_atTop.mpr
            intro ε hε
            obtain ⟨ρ, hρ, hρε⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 3 by positivity)
            obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp hd (evalD t x) ((ρ : ℝ) / 2) (by positivity)
            let c : Code := Sum.inr (⟨t, htR⟩, k, ρ)
            have hxc : x ∈ N {c} := by
              apply mem_iInter₂.mpr
              intro z hz
              have hz : z = c := Finset.mem_singleton.mp hz
              subst z
              change dist (evalD t x) (d k) ≤ (ρ : ℝ)
              linarith
            have hh := hevent {c} hxc
            obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hh
            refine ⟨n₀, ?_⟩
            intro n hn
            have hnc := mem_iInter₂.mp (hn₀ n hn) c (Finset.mem_singleton_self _)
            change dist (evalD t (xs n)) (d k) ≤ (ρ : ℝ) at hnc
            have htriangle := dist_triangle (evalD t (xs n)) (d k) (evalD t x)
            rw [dist_comm (d k) (evalD t x)] at htriangle
            linarith
      · exact hcyllower hevalmeas
