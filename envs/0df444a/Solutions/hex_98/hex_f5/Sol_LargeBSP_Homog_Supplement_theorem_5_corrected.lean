-- Prove2me | solution 1 for LargeBSP.Homog.Supplement.theorem_5_corrected
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:31:12.903046+00:00
-- url     : https://prove2.me/submissions/5d9717d6-1453-424f-beb7-443133429b17

import Mathlib
import Definitions.hex_1d.hex_91.Def_LargeBSP_Homog_Supplement_Costs
import Definitions.hex_c2.hex_37.Def_LargeBSP_Homog_Supplement_Budget

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

open LargeBSP
open LargeBSP.Homog
open LargeBSP.Homog.Supplement
set_option maxHeartbeats 0

/-- Theorem 5, p. 21, corrected by `h(0) ≥ 0` (for strictly increasing continuous `h`: positive discounts
at every positive size) and a positive limiting surplus. The budget-independent menu is evaluated on
the grid `t = n/N`; both (25) and asymptotic optimality (10) are stated. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hXm : ∀ i, Measurable (X i)) (hXi : iIndepFun X P)
    (hXlaw : ∀ i, Measure.map (X i) P = ν)
    (hν0 : ν (Set.Iio 0) = 0) (hν1 : Integrable id ν) (htail : TailCondition ν)
    (c : ℝ) (hc : 0 ≤ c) (b : ℕ → ℝ) (bbar : ℝ)
    (hb : ∀ N, 0 < b N) (hbbar : 0 < bbar)
    (hblim : Tendsto (fun N : ℕ => b N / (N : ℝ)) atTop (𝓝 bbar))
    (g : ℕ → ℝ) (h : ℝ → ℝ)
    (hgω : Tendsto (fun N : ℕ => g N / Real.sqrt N) atTop atTop)
    (hgo : Asymptotics.IsLittleO atTop g (fun N : ℕ => (N : ℝ)))
    (hhmono : StrictMonoOn h (Set.Icc 0 1)) (hhcont : ContinuousOn h (Set.Icc 0 1))
    (hh0 : 0 ≤ h 0) (hsurplus : 0 < ∫ x, max (x - c) 0 ∂ν) :
    Tendsto (fun N : ℕ =>
      budgetExpProfit P X c N (scalingBudgetMenu ν c g h N) (b N) /
      budgetBenchmark P X c N (b N)) atTop (𝓝 1) ∧
    Tendsto (fun N : ℕ =>
      budgetExpProfit P X c N (scalingBudgetMenu ν c g h N) (b N) /
      budgetOptProfit P X c N (b N)) atTop (𝓝 1) := by
        (
        have hV0 : ∀ (x : ℕ → ℝ) N, V x N 0 = 0 := by
          intro x N; simp [V, topSet]
        have hrank : ∀ N i, Measurable (fun ω => rank (fun j => X j ω) N i) := by
          intro N i
          have : (fun ω => rank (fun j => X j ω) N i) = fun ω => ∑ j ∈ Finset.range N,
              (if X i ω < X j ω ∨ (X j ω = X i ω ∧ j < i) then 1 else 0) := by
            funext ω; simp only [rank, Finset.card_filter]
          rw [this]
          refine Finset.measurable_sum _ (fun j _ => Measurable.ite ?_ measurable_const measurable_const)
          exact (measurableSet_lt (hXm i) (hXm j)).union
            ((measurableSet_eq_fun (hXm j) (hXm i)).inter (MeasurableSet.const _))
        have hVm : ∀ N n, Measurable (fun ω => V (fun j => X j ω) N n) := by
          intro N n
          have : (fun ω => V (fun j => X j ω) N n) = fun ω => ∑ i ∈ Finset.range N,
              (if rank (fun j => X j ω) N i < n then X i ω else 0) := by
            funext ω; simp only [V, topSet, Finset.sum_filter]
          rw [this]
          refine Finset.measurable_sum _ (fun i _ => Measurable.ite ?_ (hXm i) measurable_const)
          exact hrank N i measurableSet_Iio
        have hBm : ∀ N (bN : ℝ), Measurable (fun ω => ((Finset.range (N + 1)).image
            (fun n => restrictedValue (fun i => X i ω) N n bN - (n : ℝ) * c)).sup' (by simp) id) := by
          intro N bN
          have : (fun ω => ((Finset.range (N + 1)).image
            (fun n => restrictedValue (fun i => X i ω) N n bN - (n : ℝ) * c)).sup' (by simp) id) =
            fun ω => (Finset.range (N+1)).sup' Finset.nonempty_range_add_one
              (fun n => restrictedValue (fun i => X i ω) N n bN - (n : ℝ) * c) := by
            funext ω; rw [Finset.sup'_image]; rfl
          rw [this]
          refine Finset.measurable_range_sup'' (fun k _ => ?_)
          exact ((hVm N k).min measurable_const).sub measurable_const
        have hBbd : ∀ N (bN : ℝ), 0 < bN → ∀ ω, 0 ≤ ((Finset.range (N + 1)).image
            (fun n => restrictedValue (fun i => X i ω) N n bN - (n : ℝ) * c)).sup' (by simp) id ∧
            ((Finset.range (N + 1)).image
            (fun n => restrictedValue (fun i => X i ω) N n bN - (n : ℝ) * c)).sup' (by simp) id ≤ bN := by
          intro N bN hbN ω
          constructor
          · refine le_trans ?_ (Finset.le_sup' id (Finset.mem_image_of_mem _ (Finset.mem_range.2 (Nat.succ_pos N))))
            simp [restrictedValue, hV0, hbN.le]
          · refine Finset.sup'_le _ _ (fun y hy => ?_)
            obtain ⟨n, _, rfl⟩ := Finset.mem_image.1 hy
            simp only [id, restrictedValue]
            have : 0 ≤ (n:ℝ) * c := by positivity
            linarith [min_le_right (V (fun i => X i ω) N n) bN]
        have hpt : ∀ (x : ℕ → ℝ) N (p : Menu) (bN : ℝ), 0 < bN →
            budgetProfit x c N p bN ≤ ((Finset.range (N + 1)).image
            (fun n => restrictedValue x N n bN - (n : ℝ) * c)).sup' (by simp) id := by
          intro x N p bN hbN
          have hne : {n : ℕ | n ∈ affordable N p bN ∧
              ∀ k ∈ affordable N p bN, surplus x N p k ≤ surplus x N p n}.Nonempty := by
            obtain ⟨n, hn, hmax⟩ := Finset.exists_max_image (affordable N p bN) (surplus x N p)
              ⟨0, Finset.mem_insert_self _ _⟩
            exact ⟨n, hn, hmax⟩
          have hmem := Nat.sInf_mem hne
          change budgetChoice x N p bN ∈ _ at hmem
          obtain ⟨haff, hmax⟩ := hmem
          unfold budgetProfit
          split_ifs with h0
          · refine le_trans ?_ (Finset.le_sup' id (Finset.mem_image_of_mem _ (Finset.mem_range.2 (Nat.succ_pos N))))
            simp [restrictedValue, hV0, hbN.le]
          · set n := budgetChoice x N p bN
            have hn : n ∈ (offered N p).filter (fun n => price p n ≤ bN) := by
              rcases Finset.mem_insert.1 haff with h | h
              · exact absurd h h0
              · exact h
            rw [Finset.mem_filter] at hn
            have hnN : n ≤ N := by
              rcases Finset.mem_insert.1 hn.1 with h | h
              · omega
              · exact (Finset.mem_Icc.1 (Finset.mem_filter.1 h).1).2
            have hs0 := hmax 0 (Finset.mem_insert_self _ _)
            simp only [surplus, hV0, price, if_true, if_neg h0] at hs0
            have hpv : price p n ≤ V x N n := by
              unfold price; rw [if_neg h0]; linarith
            refine le_trans ?_ (Finset.le_sup' id (Finset.mem_image_of_mem _ (Finset.mem_range.2 (Nat.lt_succ_of_le hnN))))
            simp only [id, restrictedValue]
            have := le_min hpv hn.2
            linarith
        have hD : ∀ N (p : Menu), budgetExpProfit P X c N p (b N) ≤ budgetBenchmark P X c N (b N) := by
          intro N p
          have hBint : Integrable (fun ω => ((Finset.range (N + 1)).image
            (fun n => restrictedValue (fun i => X i ω) N n (b N) - (n : ℝ) * c)).sup' (by simp) id) P := by
            refine Integrable.of_bound (hBm N (b N)).aestronglyMeasurable (b N) (ae_of_all _ (fun ω => ?_))
            rw [Real.norm_eq_abs, abs_le]
            have := hBbd N (b N) (hb N) ω
            constructor <;> linarith [(hb N).le]
          unfold budgetExpProfit budgetBenchmark
          by_cases hI : Integrable (fun ω => budgetProfit (fun i => X i ω) c N p (b N)) P
          · exact integral_mono hI hBint (fun ω => hpt _ N p (b N) (hb N))
          · rw [integral_undef hI]
            exact integral_nonneg (fun ω => (hBbd N (b N) (hb N) ω).1)
        have hOpt : ∀ N, budgetOptProfit P X c N (b N) ≤ budgetBenchmark P X c N (b N) := by
          intro N
          have : Nonempty {p : Menu // IsBSPMenu p} :=
            ⟨⟨fun _ => ⊤, fun n r hr => by simp at hr⟩⟩
          exact ciSup_le (fun p => hD N p.1)
        -- limiting value
        set L : ℝ := sSup ((fun t => min (Vlim ν t) bbar - t * c) '' Set.Icc (0:ℝ) 1) with hL
        have hLpos : 0 < L := by
          rw [hL]
          have hIoi : ν (Set.Ioi c) ≠ 0 := by
            intro h0
            have hae : (fun x => max (x - c) 0) =ᵐ[ν] 0 := by
              filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx
              simp only [Set.mem_Ioi, not_lt] at hx
              simp [hx]
            rw [integral_eq_zero_of_ae hae] at hsurplus
            exact lt_irrefl _ hsurplus
          obtain ⟨δ, hδ, hFa⟩ : ∃ δ : ℝ, 0 < δ ∧ cdf ν (c + δ) < 1 := by
            have hU : Set.Ioi c = ⋃ n : ℕ, Set.Ioi (c + 1 / ((n:ℝ) + 1)) := by
              ext x; simp only [Set.mem_Ioi, Set.mem_iUnion]
              constructor
              · intro hx
                obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
                exact ⟨n, by linarith⟩
              · rintro ⟨n, hn⟩
                have : 0 < 1 / ((n:ℝ) + 1) := by positivity
                linarith
            have : ∃ n : ℕ, ν (Set.Ioi (c + 1 / ((n:ℝ) + 1))) ≠ 0 := by
              by_contra hne
              push Not at hne
              exact hIoi (hU ▸ measure_iUnion_null hne)
            obtain ⟨n, hn⟩ := this
            refine ⟨1 / ((n:ℝ) + 1), by positivity, ?_⟩
            rw [cdf_eq_real]
            have h1 := measureReal_compl (μ := ν) (measurableSet_Iic (a := c + 1 / ((n:ℝ) + 1)))
            rw [Set.compl_Iic, probReal_univ] at h1
            have h2 : 0 < ν.real (Set.Ioi (c + 1 / ((n:ℝ) + 1))) :=
              ENNReal.toReal_pos hn (measure_ne_top _ _)
            linarith
          set F := cdf ν with hF
          set q : ℝ → ℝ := fun s => quantile F (1 - s) with hq
          have hne : ∀ s, 0 < s → ({y : ℝ | 0 ≤ y ∧ 1 - s ≤ F y}).Nonempty := by
            intro s hs
            have h1 := (tendsto_order.1 (tendsto_cdf_atTop ν)).1 (1 - s) (by linarith)
            obtain ⟨y, hy1, hy2⟩ := (h1.and (eventually_ge_atTop 0)).exists
            exact ⟨y, hy2, hy1.le⟩
          have hqnn : ∀ s, 0 ≤ q s := fun s => Real.sInf_nonneg (fun y hy => hy.1)
          have hbdd : ∀ u : ℝ, BddBelow {y : ℝ | 0 ≤ y ∧ u ≤ F y} := fun u => ⟨0, fun y hy => hy.1⟩
          have hanti : AntitoneOn q (Set.Ioo 0 1) := by
            intro s hs s' hs' hss'
            show quantile F (1 - s') ≤ quantile F (1 - s)
            exact csInf_le_csInf (hbdd _) (hne s hs.1) (fun y hy => ⟨hy.1, by linarith [hy.2]⟩)
          have hgt : ∀ s ∈ Set.Ioo (0:ℝ) 1, ∀ y, 0 ≤ y → y < q s → F y < 1 - s := by
            intro s hs y hy hlt
            by_contra hcon
            push Not at hcon
            have : q s ≤ y := csInf_le (hbdd _) ⟨hy, hcon⟩
            linarith
          have hmeas : AEMeasurable q (volume.restrict (Set.Ioo (0:ℝ) 1)) :=
            aemeasurable_restrict_of_antitoneOn measurableSet_Ioo hanti
          have hlin : ∫⁻ s, ENNReal.ofReal (q s) ∂(volume.restrict (Set.Ioo (0:ℝ) 1)) < ⊤ := by
            rw [lintegral_eq_lintegral_meas_lt _ (ae_of_all _ hqnn) hmeas]
            have hle : ∀ y ∈ Set.Ioi (0:ℝ), (volume.restrict (Set.Ioo (0:ℝ) 1)) {a | y < q a} ≤ ν {a | y < id a} := by
              intro y hy
              rw [Measure.restrict_apply' measurableSet_Ioo]
              calc volume ({a | y < q a} ∩ Set.Ioo 0 1) ≤ volume (Set.Ioo 0 (1 - F y)) := by
                    apply measure_mono
                    rintro s ⟨h1, h2⟩
                    exact ⟨h2.1, by linarith [hgt s h2 y (le_of_lt hy) h1]⟩
                _ = ν {a | y < id a} := by
                    rw [Real.volume_Ioo, sub_zero, hF, cdf_eq_real]
                    have h1 := measureReal_compl (μ := ν) (measurableSet_Iic (a := y))
                    rw [Set.compl_Iic, probReal_univ] at h1
                    rw [← h1]
                    exact ofReal_measureReal (measure_ne_top _ _)
            calc ∫⁻ y in Set.Ioi 0, (volume.restrict (Set.Ioo (0:ℝ) 1)) {a | y < q a}
                ≤ ∫⁻ y in Set.Ioi 0, ν {a | y < id a} := setLIntegral_mono' measurableSet_Ioi hle
              _ = ∫⁻ x, ENNReal.ofReal (id x) ∂ν := by
                  rw [lintegral_eq_lintegral_meas_lt ν ?_ measurable_id.aemeasurable]
                  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hν0] with x hx
                  simpa using hx
              _ < ⊤ := hν1.lintegral_lt_top
          have hint : IntegrableOn q (Set.Ioo (0:ℝ) 1) := by
            have := integrable_toReal_of_lintegral_ne_top (hmeas.ennreal_ofReal) hlin.ne
            refine this.congr (ae_of_all _ (fun s => ?_))
            simp [ENNReal.toReal_ofReal (hqnn s)]
          set a := c + δ
          set t0 := (1 - F a) / 2 with ht0
          have ht0pos : 0 < t0 := by rw [ht0]; linarith
          have hqa : ∀ s ∈ Set.Ioo 0 t0, a ≤ q s := by
            intro s hs
            refine le_csInf (hne s hs.1) (fun y hy => ?_)
            by_contra hya
            push Not at hya
            have := monotone_cdf ν hya.le
            linarith [hy.2, hs.2]
          set t := min t0 (bbar / (c + 1)) / 2 with htdef
          have htpos : 0 < t := by positivity
          have htt0 : t < t0 := by
            have := min_le_left t0 (bbar / (c + 1)); rw [htdef]; linarith
          have htb : t * c < bbar := by
            have h1 := min_le_right t0 (bbar / (c + 1))
            have h2 : t ≤ bbar / (c + 1) / 2 := by rw [htdef]; linarith
            have h3 : bbar / (c + 1) * c < bbar := by
              rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
            nlinarith
          have ht0le : t0 ≤ 1 / 2 := by
            rw [ht0]; linarith [cdf_nonneg ν a]
          have hVt : t * a ≤ Vlim ν t := by
            have hII : IntervalIntegrable q volume 0 t := by
              rw [intervalIntegrable_iff_integrableOn_Ioc_of_le htpos.le]
              exact hint.mono_set (fun s hs => ⟨hs.1, by linarith [hs.2]⟩)
            have := intervalIntegral.integral_mono_on_of_le_Ioo htpos.le intervalIntegrable_const hII
              (fun s hs => hqa s ⟨hs.1, by linarith [hs.2]⟩)
            simpa [Vlim, hq] using this
          have hmem : (fun t => min (Vlim ν t) bbar - t * c) t ∈
              (fun t => min (Vlim ν t) bbar - t * c) '' Set.Icc (0:ℝ) 1 :=
            Set.mem_image_of_mem _ ⟨htpos.le, by linarith⟩
          have hBdd : BddAbove ((fun t => min (Vlim ν t) bbar - t * c) '' Set.Icc (0:ℝ) 1) := by
            refine ⟨bbar, ?_⟩
            rintro _ ⟨s, hs, rfl⟩
            have : 0 ≤ s * c := mul_nonneg hs.1 hc
            linarith [min_le_right (Vlim ν s) bbar]
          refine lt_of_lt_of_le ?_ (le_csSup hBdd hmem)
          show 0 < min (Vlim ν t) bbar - t * c
          rcases min_cases (Vlim ν t) bbar with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]
          · have hca : c < a := by linarith
            have : t * c < t * a := mul_lt_mul_of_pos_left hca htpos
            linarith
          · linarith
        have hBdd : BddAbove ((fun t => min (Vlim ν t) bbar - t * c) '' Set.Icc (0:ℝ) 1) := by
          refine ⟨bbar, ?_⟩
          rintro _ ⟨s, hs, rfl⟩
          have : 0 ≤ s * c := mul_nonneg hs.1 hc
          linarith [min_le_right (Vlim ν s) bbar]
        set ts := tstar ν c with hts
        set φ : ℝ → ℝ := fun t => Vlim ν t - t * c with hφ
        -- P6: basic properties of t⋆, Vlim, φ
        have hP6 : 0 < ts ∧ ts ≤ 1 ∧ Vlim ν 0 = 0 ∧ ContinuousOn (Vlim ν) (Set.Icc 0 1) ∧
            MonotoneOn (Vlim ν) (Set.Icc 0 1) ∧ MonotoneOn φ (Set.Icc 0 ts) ∧
            (∀ t ∈ Set.Icc ts 1, φ t ≤ φ ts) := by
          have hIoi : ν (Set.Ioi c) ≠ 0 := by
            intro h0
            have hae : (fun x => max (x - c) 0) =ᵐ[ν] 0 := by
              filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx
              simp only [Set.mem_Ioi, not_lt] at hx
              simp [hx]
            rw [integral_eq_zero_of_ae hae] at hsurplus
            exact lt_irrefl _ hsurplus
          obtain ⟨δ, hδ, hFa⟩ : ∃ δ : ℝ, 0 < δ ∧ cdf ν (c + δ) < 1 := by
            have hU : Set.Ioi c = ⋃ n : ℕ, Set.Ioi (c + 1 / ((n:ℝ) + 1)) := by
              ext x; simp only [Set.mem_Ioi, Set.mem_iUnion]
              constructor
              · intro hx
                obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
                exact ⟨n, by linarith⟩
              · rintro ⟨n, hn⟩
                have : 0 < 1 / ((n:ℝ) + 1) := by positivity
                linarith
            have : ∃ n : ℕ, ν (Set.Ioi (c + 1 / ((n:ℝ) + 1))) ≠ 0 := by
              by_contra hne
              push Not at hne
              exact hIoi (hU ▸ measure_iUnion_null hne)
            obtain ⟨n, hn⟩ := this
            refine ⟨1 / ((n:ℝ) + 1), by positivity, ?_⟩
            rw [cdf_eq_real]
            have h1 := measureReal_compl (μ := ν) (measurableSet_Iic (a := c + 1 / ((n:ℝ) + 1)))
            rw [Set.compl_Iic, probReal_univ] at h1
            have h2 : 0 < ν.real (Set.Ioi (c + 1 / ((n:ℝ) + 1))) :=
              ENNReal.toReal_pos hn (measure_ne_top _ _)
            linarith
          set F := cdf ν with hF
          set q : ℝ → ℝ := fun s => quantile F (1 - s) with hq
          have hne : ∀ s, 0 < s → ({y : ℝ | 0 ≤ y ∧ 1 - s ≤ F y}).Nonempty := by
            intro s hs
            have h1 := (tendsto_order.1 (tendsto_cdf_atTop ν)).1 (1 - s) (by linarith)
            obtain ⟨y, hy1, hy2⟩ := (h1.and (eventually_ge_atTop 0)).exists
            exact ⟨y, hy2, hy1.le⟩
          have hqnn : ∀ s, 0 ≤ q s := fun s => Real.sInf_nonneg (fun y hy => hy.1)
          have hbdd : ∀ u : ℝ, BddBelow {y : ℝ | 0 ≤ y ∧ u ≤ F y} := fun u => ⟨0, fun y hy => hy.1⟩
          have hanti : AntitoneOn q (Set.Ioo 0 1) := by
            intro s hs s' hs' hss'
            show quantile F (1 - s') ≤ quantile F (1 - s)
            exact csInf_le_csInf (hbdd _) (hne s hs.1) (fun y hy => ⟨hy.1, by linarith [hy.2]⟩)
          have hgt : ∀ s ∈ Set.Ioo (0:ℝ) 1, ∀ y, 0 ≤ y → y < q s → F y < 1 - s := by
            intro s hs y hy hlt
            by_contra hcon
            push Not at hcon
            have : q s ≤ y := csInf_le (hbdd _) ⟨hy, hcon⟩
            linarith
          have hmeas : AEMeasurable q (volume.restrict (Set.Ioo (0:ℝ) 1)) :=
            aemeasurable_restrict_of_antitoneOn measurableSet_Ioo hanti
          have hlin : ∫⁻ s, ENNReal.ofReal (q s) ∂(volume.restrict (Set.Ioo (0:ℝ) 1)) < ⊤ := by
            rw [lintegral_eq_lintegral_meas_lt _ (ae_of_all _ hqnn) hmeas]
            have hle : ∀ y ∈ Set.Ioi (0:ℝ), (volume.restrict (Set.Ioo (0:ℝ) 1)) {a | y < q a} ≤ ν {a | y < id a} := by
              intro y hy
              rw [Measure.restrict_apply' measurableSet_Ioo]
              calc volume ({a | y < q a} ∩ Set.Ioo 0 1) ≤ volume (Set.Ioo 0 (1 - F y)) := by
                    apply measure_mono
                    rintro s ⟨h1, h2⟩
                    exact ⟨h2.1, by linarith [hgt s h2 y (le_of_lt hy) h1]⟩
                _ = ν {a | y < id a} := by
                    rw [Real.volume_Ioo, sub_zero, hF, cdf_eq_real]
                    have h1 := measureReal_compl (μ := ν) (measurableSet_Iic (a := y))
                    rw [Set.compl_Iic, probReal_univ] at h1
                    rw [← h1]
                    exact ofReal_measureReal (measure_ne_top _ _)
            calc ∫⁻ y in Set.Ioi 0, (volume.restrict (Set.Ioo (0:ℝ) 1)) {a | y < q a}
                ≤ ∫⁻ y in Set.Ioi 0, ν {a | y < id a} := setLIntegral_mono' measurableSet_Ioi hle
              _ = ∫⁻ x, ENNReal.ofReal (id x) ∂ν := by
                  rw [lintegral_eq_lintegral_meas_lt ν ?_ measurable_id.aemeasurable]
                  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hν0] with x hx
                  simpa using hx
              _ < ⊤ := hν1.lintegral_lt_top
          have hint : IntegrableOn q (Set.Ioo (0:ℝ) 1) := by
            have := integrable_toReal_of_lintegral_ne_top (hmeas.ennreal_ofReal) hlin.ne
            refine this.congr (ae_of_all _ (fun s => ?_))
            simp [ENNReal.toReal_ofReal (hqnn s)]
          set a := c + δ
          set t0 := (1 - F a) / 2 with ht0
          have ht0pos : 0 < t0 := by rw [ht0]; linarith
          have hqa : ∀ s ∈ Set.Ioo 0 t0, a ≤ q s := by
            intro s hs
            refine le_csInf (hne s hs.1) (fun y hy => ?_)
            by_contra hya
            push Not at hya
            have := monotone_cdf ν hya.le
            linarith [hy.2, hs.2]
          have ha : a = c + δ := rfl
          have ht0le : t0 ≤ 1 / 2 := by rw [ht0]; linarith [cdf_nonneg ν a]
          have hqI : IntegrableOn q (Set.Icc (0:ℝ) 1) := by
            rw [integrableOn_Icc_iff_integrableOn_Ioo]; exact hint
          have hII : ∀ u v : ℝ, u ∈ Set.Icc (0:ℝ) 1 → v ∈ Set.Icc (0:ℝ) 1 →
              IntervalIntegrable q volume u v := by
            intro u v hu hv
            exact (hqI.mono_set (Set.uIcc_subset_Icc hu hv)).intervalIntegrable
          have hts' : ts = sSup {s : ℝ | s ∈ Set.Ioo 0 1 ∧ c ≤ q s} := rfl
          have hSne : (t0 / 2) ∈ {s : ℝ | s ∈ Set.Ioo 0 1 ∧ c ≤ q s} := by
            refine ⟨⟨by linarith, by linarith⟩, ?_⟩
            have := hqa (t0 / 2) ⟨by linarith, by linarith⟩
            linarith
          have hSbdd : BddAbove {s : ℝ | s ∈ Set.Ioo 0 1 ∧ c ≤ q s} := ⟨1, fun s hs => hs.1.2.le⟩
          have htspos : 0 < ts := by
            rw [hts']; exact lt_of_lt_of_le (by linarith) (le_csSup hSbdd hSne)
          have hts1 : ts ≤ 1 := by
            rw [hts']; exact csSup_le ⟨_, hSne⟩ (fun s hs => hs.1.2.le)
          have hqc : ∀ u, 0 < u → u < ts → c ≤ q u := by
            intro u hu hut
            rw [hts'] at hut
            obtain ⟨s', hs', hus'⟩ := exists_lt_of_lt_csSup ⟨_, hSne⟩ hut
            exact le_trans hs'.2 (hanti ⟨hu, by linarith [hs'.1.2]⟩ hs'.1 hus'.le)
          have hqlt : ∀ u, ts < u → u < 1 → q u < c := by
            intro u hu hu1
            by_contra hcon
            have := le_csSup hSbdd ⟨⟨by linarith, hu1⟩, not_lt.1 hcon⟩
            rw [← hts'] at this; linarith
          have hdiff : ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ v ∈ Set.Icc (0:ℝ) 1,
              Vlim ν v - Vlim ν u = ∫ s in u..v, q s := by
            intro u hu v hv
            exact intervalIntegral.integral_interval_sub_left
              (hII 0 v ⟨le_refl _, zero_le_one⟩ hv) (hII 0 u ⟨le_refl _, zero_le_one⟩ hu)
          refine ⟨htspos, hts1, by simp [Vlim], ?_, ?_, ?_, ?_⟩
          · have := intervalIntegral.continuousOn_primitive_interval (a := (0:ℝ)) (b := 1)
              (μ := volume) (f := q) (by rw [Set.uIcc_of_le zero_le_one]; exact hqI)
            rw [Set.uIcc_of_le zero_le_one] at this
            exact this
          · intro u hu v hv huv
            have h1 := hdiff u hu v hv
            have h2 := intervalIntegral.integral_nonneg (μ := volume) huv (fun x _ => hqnn x)
            linarith
          · intro u hu v hv huv
            have hu1 : u ∈ Set.Icc (0:ℝ) 1 := ⟨hu.1, le_trans hu.2 hts1⟩
            have hv1 : v ∈ Set.Icc (0:ℝ) 1 := ⟨hv.1, le_trans hv.2 hts1⟩
            show Vlim ν u - u * c ≤ Vlim ν v - v * c
            have h1 := hdiff u hu1 v hv1
            have h2 := intervalIntegral.integral_mono_on_of_le_Ioo huv intervalIntegrable_const
              (hII u v hu1 hv1) (fun x hx => hqc x (by linarith [hu.1, hx.1]) (by linarith [hx.2, hv.2]))
            simp only [intervalIntegral.integral_const, smul_eq_mul] at h2
            nlinarith
          · intro t ht
            have hts1' : ts ∈ Set.Icc (0:ℝ) 1 := ⟨htspos.le, hts1⟩
            have ht1 : t ∈ Set.Icc (0:ℝ) 1 := ⟨le_trans htspos.le ht.1, ht.2⟩
            show Vlim ν t - t * c ≤ Vlim ν ts - ts * c
            have h1 := hdiff ts hts1' t ht1
            have h2 := intervalIntegral.integral_mono_on_of_le_Ioo ht.1 (hII ts t hts1' ht1)
              intervalIntegrable_const (fun x hx => (hqlt x hx.1 (by linarith [hx.2, ht.2])).le)
            simp only [intervalIntegral.integral_const, smul_eq_mul] at h2
            nlinarith
        -- P7: a good target fraction
        have hgood : ∀ ε > 0, ε < bbar → ∃ t ∈ Set.Icc 0 ts, Vlim ν t ≤ bbar - ε ∧ L - 2 * ε ≤ φ t := by
          obtain ⟨hts0, hts1, hV0', hVc, hVmono, hφmono, hφts⟩ := hP6
          intro ε hε hεb
          obtain ⟨y, ⟨t, ht, rfl⟩, hy⟩ := exists_lt_of_lt_csSup
            (Set.Nonempty.image _ (show (Set.Icc (0:ℝ) 1).Nonempty from ⟨0, le_refl _, zero_le_one⟩))
            (show L - ε < sSup ((fun t => min (Vlim ν t) bbar - t * c) '' Set.Icc (0:ℝ) 1) by
              rw [← hL]; linarith)
          have hy : L - ε < min (Vlim ν t) bbar - t * c := hy
          have hψ1 : L - ε < min (Vlim ν (min t ts)) bbar - (min t ts) * c := by
            rcases le_total t ts with htt | htt
            · rw [min_eq_left htt]; exact hy
            · rw [min_eq_right htt]
              have h1' : Vlim ν t - t * c ≤ Vlim ν ts - ts * c := hφts t ⟨htt, ht.2⟩
              have h2 : ts * c ≤ t * c := mul_le_mul_of_nonneg_right htt hc
              rcases min_cases (Vlim ν ts) bbar with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;>
                linarith [min_le_left (Vlim ν t) bbar, min_le_right (Vlim ν t) bbar]
          set t1 := min t ts with ht1
          have ht1mem : t1 ∈ Set.Icc 0 ts := ⟨le_min ht.1 hts0.le, min_le_right _ _⟩
          have ht1I : t1 ∈ Set.Icc (0:ℝ) 1 := ⟨ht1mem.1, le_trans ht1mem.2 hts1⟩
          by_cases hcase : Vlim ν t1 ≤ bbar - ε
          · refine ⟨t1, ht1mem, hcase, ?_⟩
            show L - 2 * ε ≤ Vlim ν t1 - t1 * c
            linarith [min_le_left (Vlim ν t1) bbar]
          · have hcase' : bbar - ε < Vlim ν t1 := lt_of_not_ge hcase
            obtain ⟨t', ht', hVt'⟩ := intermediate_value_Icc ht1mem.1
              (hVc.mono (Set.Icc_subset_Icc le_rfl ht1I.2))
              (show bbar - ε ∈ Set.Icc (Vlim ν 0) (Vlim ν t1) from ⟨by rw [hV0']; linarith, hcase'.le⟩)
            refine ⟨t', ⟨ht'.1, le_trans ht'.2 ht1mem.2⟩, hVt'.le, ?_⟩
            show L - 2 * ε ≤ Vlim ν t' - t' * c
            have : t' * c ≤ t1 * c := mul_le_mul_of_nonneg_right ht'.2 hc
            linarith [min_le_right (Vlim ν t1) bbar]
        -- P5: uniform comparison between h and φ
        have hunif : ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Set.Icc 0 ts, ∀ t ∈ Set.Icc 0 ts,
            h t - δ ≤ h s → φ t - ε ≤ φ s := by
          obtain ⟨hts0, hts1, hV0', hVc, hVmono, hφmono, hφts⟩ := hP6
          intro ε hε
          have hφc : ContinuousOn φ (Set.Icc 0 1) :=
            hVc.sub ((continuous_id.mul continuous_const).continuousOn)
          obtain ⟨η, hη, hηφ⟩ := Metric.uniformContinuousOn_iff.1
            (isCompact_Icc.uniformContinuousOn_of_continuous hφc) ε hε
          set η' := min η (1 / 2) with hη'
          have hη'pos : 0 < η' := lt_min hη (by norm_num)
          have hη'le : η' ≤ 1 / 2 := min_le_right _ _
          have hη'η : η' ≤ η := min_le_left _ _
          have hkc : ContinuousOn (fun s => h (s + η') - h s) (Set.Icc 0 (1 - η')) := by
            refine ContinuousOn.sub (hhcont.comp (continuousOn_id.add continuousOn_const) ?_)
              (hhcont.mono ?_)
            · intro s hs; exact ⟨by simp only [id]; linarith [hs.1], by simp only [id]; linarith [hs.2]⟩
            · intro s hs; exact ⟨hs.1, by linarith [hs.2]⟩
          obtain ⟨x0, hx0, hmin⟩ := isCompact_Icc.exists_isMinOn
            (show (Set.Icc (0:ℝ) (1 - η')).Nonempty from ⟨0, le_rfl, by linarith⟩) hkc
          have hδpos : 0 < h (x0 + η') - h x0 := by
            have := hhmono ⟨hx0.1, by linarith [hx0.2]⟩ ⟨by linarith [hx0.1], by linarith [hx0.2]⟩
              (by linarith : x0 < x0 + η')
            linarith
          refine ⟨(h (x0 + η') - h x0) / 2, by linarith, ?_⟩
          intro s hs t ht hst
          have hs1 : s ∈ Set.Icc (0:ℝ) 1 := ⟨hs.1, le_trans hs.2 hts1⟩
          have ht1 : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht.1, le_trans ht.2 hts1⟩
          rcases le_or_gt t s with hts' | hts'
          · linarith [hφmono ht hs hts']
          · by_cases hclose : t - s < η'
            · have := hηφ t ht1 s hs1 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
              rw [Real.dist_eq, abs_lt] at this
              linarith [this.1]
            · have hclose' : η' ≤ t - s := not_lt.1 hclose
              exfalso
              have hsI : s ∈ Set.Icc 0 (1 - η') := ⟨hs.1, by linarith [ht1.2]⟩
              have h1 : h (x0 + η') - h x0 ≤ h (s + η') - h s := hmin hsI
              have h2 : h (s + η') ≤ h t := hhmono.monotoneOn ⟨by linarith [hs.1], by linarith [ht1.2]⟩
                ht1 (by linarith)
              linarith
        -- deviation functional
        set D : ℕ → Ω → ENNReal := fun N ω => ∫⁻ y in Set.Ioi (0:ℝ),
            ‖((((Finset.range N).filter (fun i => y < X i ω)).card : ℕ) : ℝ) - N * (1 - cdf ν y)‖ₑ with hDdef
        have hDm : ∀ N, Measurable (D N) := by
          have hjm : ∀ N, Measurable (fun z : Ω × ℝ =>
              ‖((((Finset.range N).filter (fun i => z.2 < X i z.1)).card : ℕ) : ℝ) - N * (1 - cdf ν z.2)‖ₑ) := by
            intro N
            have hc : Measurable (fun z : Ω × ℝ =>
                ((((Finset.range N).filter (fun i => z.2 < X i z.1)).card : ℕ) : ℝ)) := by
              have : (fun z : Ω × ℝ => ((((Finset.range N).filter (fun i => z.2 < X i z.1)).card : ℕ) : ℝ)) =
                  fun z => ∑ i ∈ Finset.range N, (if z.2 < X i z.1 then (1:ℝ) else 0) := by
                funext z; rw [Finset.card_filter]; push_cast; rfl
              rw [this]
              refine Finset.measurable_sum _ (fun i _ => Measurable.ite ?_ measurable_const measurable_const)
              exact measurableSet_lt measurable_snd ((hXm i).comp measurable_fst)
            have hF : Measurable (fun z : Ω × ℝ => cdf ν z.2) :=
              (monotone_cdf ν).measurable.comp measurable_snd
            exact (hc.sub (measurable_const.mul (measurable_const.sub hF))).enorm
          intro N
          exact (hjm N).lintegral_prod_right'
        have hDint : ∃ C : ℝ, ∀ N, ∫⁻ ω, D N ω ∂P ≤ ENNReal.ofReal (C * Real.sqrt N) := by
          have hjm : ∀ N, Measurable (fun z : Ω × ℝ =>
              ‖((((Finset.range N).filter (fun i => z.2 < X i z.1)).card : ℕ) : ℝ) - N * (1 - cdf ν z.2)‖ₑ) := by
            intro N
            have hc : Measurable (fun z : Ω × ℝ =>
                ((((Finset.range N).filter (fun i => z.2 < X i z.1)).card : ℕ) : ℝ)) := by
              have : (fun z : Ω × ℝ => ((((Finset.range N).filter (fun i => z.2 < X i z.1)).card : ℕ) : ℝ)) =
                  fun z => ∑ i ∈ Finset.range N, (if z.2 < X i z.1 then (1:ℝ) else 0) := by
                funext z; rw [Finset.card_filter]; push_cast; rfl
              rw [this]
              refine Finset.measurable_sum _ (fun i _ => Measurable.ite ?_ measurable_const measurable_const)
              exact measurableSet_lt measurable_snd ((hXm i).comp measurable_fst)
            have hF : Measurable (fun z : Ω × ℝ => cdf ν z.2) :=
              (monotone_cdf ν).measurable.comp measurable_snd
            exact (hc.sub (measurable_const.mul (measurable_const.sub hF))).enorm
          set T := ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.sqrt (cdf ν y * (1 - cdf ν y))) with hT
          have hTlt : T < ⊤ := htail
          refine ⟨T.toReal, fun N => ?_⟩
          have hy : ∀ y : ℝ, ∫⁻ ω, ‖((((Finset.range N).filter (fun i => y < X i ω)).card : ℕ) : ℝ)
              - N * (1 - cdf ν y)‖ₑ ∂P ≤
              ENNReal.ofReal (Real.sqrt N * Real.sqrt (cdf ν y * (1 - cdf ν y))) := by
            intro y
            set gy : ℝ → ℝ := fun x => if y < x then 1 else 0 with hgy
            have hgym : Measurable gy :=
              Measurable.ite measurableSet_Ioi measurable_const measurable_const
            set Y : ℕ → Ω → ℝ := fun i ω => gy (X i ω) with hY
            have hYm : ∀ i, Measurable (Y i) := fun i => hgym.comp (hXm i)
            have hYb : ∀ i ω, 0 ≤ Y i ω ∧ Y i ω ≤ 1 := by
              intro i ω; simp only [hY, hgy]; split_ifs <;> norm_num
            have hYsq : ∀ i, (Y i) ^ 2 = Y i := by
              intro i; funext ω; simp only [Pi.pow_apply, hY, hgy]; split_ifs <;> norm_num
            have hYmem : ∀ i, MemLp (Y i) 2 P := fun i =>
              MemLp.of_bound (hYm i).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
                rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hYb i ω])
            have hpy : ν.real (Set.Ioi y) = 1 - cdf ν y := by
              have h1 := measureReal_compl (μ := ν) (measurableSet_Iic (a := y))
              rw [Set.compl_Iic, probReal_univ] at h1
              rw [h1, cdf_eq_real]
            have hEY : ∀ i, ∫ ω, Y i ω ∂P = 1 - cdf ν y := by
              intro i
              have : gy = (Set.Ioi y).indicator 1 := by
                funext x; simp [hgy, Set.indicator]
              show ∫ ω, gy (X i ω) ∂P = _
              rw [← integral_map (hXm i).aemeasurable hgym.aestronglyMeasurable, hXlaw i, this,
                integral_indicator_one measurableSet_Ioi, hpy]
            have hVY : ∀ i, variance (Y i) P = (1 - cdf ν y) - (1 - cdf ν y) ^ 2 := by
              intro i
              rw [variance_eq_sub (hYmem i), hYsq i]
              rw [show ∫ ω, Y i ω ∂P = 1 - cdf ν y from hEY i]
            have hpair : Set.Pairwise ↑(Finset.range N) fun i j => Y i ⟂ᵢ[P] Y j := by
              intro i _ j _ hij
              exact (hXi.indepFun hij).comp hgym hgym
            set S : Ω → ℝ := ∑ i ∈ Finset.range N, Y i with hS
            have hSapp : ∀ ω, S ω = ∑ i ∈ Finset.range N, Y i ω := fun ω => by
              simp [hS, Finset.sum_apply]
            have hSmem : MemLp S 2 P := memLp_finsetSum' _ (fun i _ => hYmem i)
            have hVS : variance S P = N * ((1 - cdf ν y) - (1 - cdf ν y) ^ 2) := by
              rw [hS, IndepFun.variance_sum (fun i _ => hYmem i) hpair]
              simp [hVY]; ring
            have hES : ∫ ω, S ω ∂P = N * (1 - cdf ν y) := by
              simp_rw [hSapp]
              rw [integral_finsetSum _ (fun i _ => (hYmem i).integrable one_le_two)]
              simp [hEY]; ring
            set Z : Ω → ℝ := fun ω => S ω - N * (1 - cdf ν y) with hZ
            have hZmem : MemLp Z 2 P := hSmem.sub (memLp_const _)
            have hZabs : MemLp (fun ω => |Z ω|) 2 P := hZmem.abs
            have hEZ : ∫ ω, Z ω ∂P = 0 := by
              rw [hZ, integral_sub (hSmem.integrable one_le_two) (integrable_const _), hES]
              simp
            have hVZ : variance Z P = N * ((1 - cdf ν y) - (1 - cdf ν y) ^ 2) := by
              rw [hZ, variance_sub_const hSmem.aestronglyMeasurable, hVS]
            have hZ2 : ∫ ω, (Z ^ 2) ω ∂P = N * ((1 - cdf ν y) - (1 - cdf ν y) ^ 2) := by
              have := variance_eq_sub hZmem
              rw [hEZ, hVZ] at this
              have h2 : ∫ ω, (Z ^ 2) ω ∂P = P[Z ^ 2] := rfl
              rw [h2]; linarith
            have hA2 : (∫ ω, |Z ω| ∂P) ^ 2 ≤ ∫ ω, (Z ^ 2) ω ∂P := by
              have h1 := variance_eq_sub hZabs
              have h2 := variance_nonneg (fun ω => |Z ω|) P
              have h3 : ((fun ω => |Z ω|) ^ 2) = Z ^ 2 := by
                funext ω; simp [sq_abs]
              rw [h3] at h1
              have h4 : ∫ ω, (Z ^ 2) ω ∂P = P[Z ^ 2] := rfl
              rw [h4]; linarith
            have hcard : ∀ ω, ((((Finset.range N).filter (fun i => y < X i ω)).card : ℕ) : ℝ)
                - N * (1 - cdf ν y) = Z ω := by
              intro ω
              show _ = S ω - _
              rw [hSapp, Finset.card_filter]; push_cast; rfl
            simp_rw [hcard]
            rw [← ofReal_integral_norm_eq_lintegral_enorm (hZmem.integrable one_le_two)]
            apply ENNReal.ofReal_le_ofReal
            simp_rw [Real.norm_eq_abs]
            have hF : (1 - cdf ν y) - (1 - cdf ν y) ^ 2 = cdf ν y * (1 - cdf ν y) := by ring
            rw [← Real.sqrt_mul (Nat.cast_nonneg N), ← hF, ← hZ2]
            have := Real.abs_le_sqrt hA2
            exact le_trans (le_abs_self _) this
          calc ∫⁻ ω, D N ω ∂P
              = ∫⁻ y in Set.Ioi (0:ℝ), ∫⁻ ω, ‖((((Finset.range N).filter (fun i => y < X i ω)).card : ℕ) : ℝ)
                  - N * (1 - cdf ν y)‖ₑ ∂P := by
                rw [hDdef]
                exact lintegral_lintegral_swap (hjm N).aemeasurable
            _ ≤ ∫⁻ y in Set.Ioi (0:ℝ), ENNReal.ofReal (Real.sqrt N) *
                  ENNReal.ofReal (Real.sqrt (cdf ν y * (1 - cdf ν y))) := by
                refine lintegral_mono (fun y => ?_)
                rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
                exact hy y
            _ = ENNReal.ofReal (Real.sqrt N) * T := by
                rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            _ = ENNReal.ofReal (T.toReal * Real.sqrt N) := by
                rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hTlt.ne, mul_comm]
        have hXnn : ∀ᵐ ω ∂P, ∀ i, 0 ≤ X i ω := by
          rw [ae_all_iff]
          intro i
          have h1 : P {ω | X i ω < 0} = 0 := by
            have := Measure.map_apply (hXm i) (μ := P) measurableSet_Iio (s := Set.Iio (0:ℝ))
            rw [hXlaw i, hν0] at this
            exact this.symm
          filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with ω hω
          simpa using hω
        have hVD : ∀ x : ℕ → ℝ, (∀ i, 0 ≤ x i) → ∀ N n, n ≤ N →
            ENNReal.ofReal |V x N n - N * Vlim ν (n / N)| ≤ ∫⁻ y in Set.Ioi (0:ℝ),
            ‖((((Finset.range N).filter (fun i => y < x i)).card : ℕ) : ℝ) - N * (1 - cdf ν y)‖ₑ := by
          intro x hx N n hnN
          have hVpart : ENNReal.ofReal (V x N n) = ∫⁻ y in Set.Ioi (0:ℝ),
              ENNReal.ofReal (min (n:ℝ) ((((Finset.range N).filter (fun i => y < x i)).card : ℕ) : ℝ)) := by
            have htrans : ∀ i j k, (x i < x j ∨ (x j = x i ∧ j < i)) → (x j < x k ∨ (x k = x j ∧ k < j)) →
                (x i < x k ∨ (x k = x i ∧ k < i)) := by
              intro i j k h1 h2
              rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
              · left; linarith
              · left; linarith
              · left; linarith
              · right; exact ⟨by linarith, by omega⟩
            have hirr : ∀ i, ¬ (x i < x i ∨ (x i = x i ∧ i < i)) := by
              intro i h; rcases h with h | ⟨_, h⟩ <;> [exact lt_irrefl _ h; exact lt_irrefl _ h]
            have hlt : ∀ i j, j < N → (x i < x j ∨ (x j = x i ∧ j < i)) → rank x N j < rank x N i := by
              intro i j hj hji
              unfold rank
              apply Finset.card_lt_card
              rw [Finset.ssubset_iff_of_subset]
              · refine ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, hji⟩, fun hm => hirr j (Finset.mem_filter.1 hm).2⟩
              · intro k hk
                rw [Finset.mem_filter] at hk ⊢
                exact ⟨hk.1, htrans i j k hji hk.2⟩
            have hinj : Set.InjOn (rank x N) (Finset.range N : Set ℕ) := by
              intro i hi j hj hij
              simp only [Finset.coe_range, Set.mem_Iio] at hi hj
              by_contra hne
              rcases lt_trichotomy (x i) (x j) with h | h | h
              · exact (hlt i j hj (Or.inl h)).ne' hij
              · rcases Nat.lt_or_gt_of_ne hne with h' | h'
                · exact (hlt j i hi (Or.inr ⟨h, h'⟩)).ne hij
                · exact (hlt i j hj (Or.inr ⟨h.symm, h'⟩)).ne' hij
              · exact (hlt j i hi (Or.inl h)).ne hij
            have hrlt : ∀ i < N, rank x N i < N := by
              intro i hi
              unfold rank
              calc _ ≤ ((Finset.range N).erase i).card := by
                    apply Finset.card_le_card
                    intro k hk
                    rw [Finset.mem_filter] at hk
                    refine Finset.mem_erase.2 ⟨fun h => hirr i (h ▸ hk.2), hk.1⟩
                _ < N := by rw [Finset.card_erase_of_mem (Finset.mem_range.2 hi), Finset.card_range]; omega
            have himg : (Finset.range N).image (rank x N) = Finset.range N := by
              apply Finset.eq_of_subset_of_card_le
              · intro k hk
                obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hk
                exact Finset.mem_range.2 (hrlt i (Finset.mem_range.1 hi))
              · rw [Finset.card_image_of_injOn hinj]
            have hcardT : (topSet x N n).card = n := by
              unfold topSet
              rw [← Finset.card_image_of_injOn (hinj.mono (by simp [Set.subset_def]; intro a ha _; exact ha))]
              have hfi : ((Finset.range N).filter (fun i => rank x N i < n)).image (rank x N) =
                  ((Finset.range N).image (rank x N)).filter (fun k => k < n) := by
                ext k; simp only [Finset.mem_image, Finset.mem_filter]
                constructor
                · rintro ⟨a, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨a, h1, rfl⟩, h2⟩
                · rintro ⟨⟨a, h1, rfl⟩, h2⟩; exact ⟨a, ⟨h1, h2⟩, rfl⟩
              rw [hfi, himg]
              have : (Finset.range N).filter (fun k => k < n) = Finset.range n := by
                ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
              rw [this, Finset.card_range]
            have hcount : ∀ y : ℝ, ((topSet x N n).filter (fun i => y < x i)).card =
                min n (((Finset.range N).filter (fun i => y < x i)).card) := by
              intro y
              by_cases hc : ((Finset.range N).filter (fun i => y < x i)).card ≤ n
              · rw [min_eq_right hc]
                congr 1
                ext i
                simp only [topSet, Finset.mem_filter]
                constructor
                · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
                · rintro ⟨h1, h3⟩
                  refine ⟨⟨h1, ?_⟩, h3⟩
                  have hmem : i ∈ (Finset.range N).filter (fun i => y < x i) := Finset.mem_filter.2 ⟨h1, h3⟩
                  have : rank x N i ≤ (((Finset.range N).filter (fun i => y < x i)).erase i).card := by
                    unfold rank
                    apply Finset.card_le_card
                    intro k hk
                    rw [Finset.mem_filter] at hk
                    refine Finset.mem_erase.2 ⟨fun h => hirr i (h ▸ hk.2), Finset.mem_filter.2 ⟨hk.1, ?_⟩⟩
                    rcases hk.2 with h | ⟨h, _⟩ <;> linarith
                  rw [Finset.card_erase_of_mem hmem] at this
                  have := Finset.card_pos.2 ⟨i, hmem⟩
                  omega
              · push Not at hc
                rw [min_eq_left hc.le, Finset.filter_true_of_mem (fun i hi => ?_), hcardT]
                simp only [topSet, Finset.mem_filter] at hi
                by_contra hy
                push Not at hy
                have : ((Finset.range N).filter (fun i => y < x i)).card ≤ rank x N i := by
                  unfold rank
                  apply Finset.card_le_card
                  intro k hk
                  rw [Finset.mem_filter] at hk ⊢
                  exact ⟨hk.1, Or.inl (by linarith [hk.2])⟩
                omega
            -- integral representation
            have h1 : ∀ i, ENNReal.ofReal (x i) = ∫⁻ y in Set.Ioi (0:ℝ), (Set.Iio (x i)).indicator 1 y := by
              intro i
              rw [lintegral_indicator_one measurableSet_Iio, Measure.restrict_apply measurableSet_Iio,
                Set.Iio_inter_Ioi, Real.volume_Ioo, sub_zero]
            unfold V
            rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hx i)]
            simp_rw [h1]
            rw [← lintegral_finsetSum _ (fun i _ => measurable_one.indicator measurableSet_Iio)]
            refine lintegral_congr (fun y => ?_)
            simp only [Set.indicator_apply, Set.mem_Iio, Pi.one_apply]
            rw [Finset.sum_boole, hcount y, ← Nat.cast_min, ENNReal.ofReal_natCast]
          have hWpart : ENNReal.ofReal (N * Vlim ν (n / N)) = ∫⁻ y in Set.Ioi (0:ℝ),
              ENNReal.ofReal (min (n:ℝ) (N * (1 - cdf ν y))) := by
            set F := cdf ν with hF
            have hbdd : ∀ u : ℝ, BddBelow {y : ℝ | 0 ≤ y ∧ u ≤ F y} := fun u => ⟨0, fun y hy => hy.1⟩
            have hne : ∀ u < 1, ({y : ℝ | 0 ≤ y ∧ u ≤ F y}).Nonempty := by
              intro u hu
              have h1 := (tendsto_order.1 (tendsto_cdf_atTop ν)).1 u hu
              obtain ⟨y, hy1, hy2⟩ := (h1.and (eventually_ge_atTop 0)).exists
              exact ⟨y, hy2, hy1.le⟩
            have hQ1 : ∀ u < 1, ∀ y : ℝ, 0 ≤ y → (y < quantile F u ↔ F y < u) := by
              intro u hu y hy
              constructor
              · intro hlt
                by_contra hcon
                push Not at hcon
                have : quantile F u ≤ y := csInf_le (hbdd _) ⟨hy, hcon⟩
                linarith
              · intro hFy
                by_contra hcon
                push Not at hcon
                set Q := quantile F u with hQ
                have hQF : u ≤ F Q := by
                  have hev : ∀ᶠ z in 𝓝[>] Q, u ≤ F z := by
                    filter_upwards [self_mem_nhdsWithin] with z hz
                    obtain ⟨w, hw, hwz⟩ := exists_lt_of_csInf_lt (hne u hu) (show sInf _ < z from hz)
                    exact le_trans hw.2 (monotone_cdf ν hwz.le)
                  have ht : Tendsto F (𝓝[>] Q) (𝓝 (F Q)) :=
                    ((cdf ν).right_continuous Q).mono Set.Ioi_subset_Ici_self
                  exact ge_of_tendsto ht hev
                have := monotone_cdf ν hcon
                linarith
            have hsurv : ∀ y : ℝ, ν {a | y < id a} = ENNReal.ofReal (1 - F y) := by
              intro y
              rw [hF, cdf_eq_real]
              have h1 := measureReal_compl (μ := ν) (measurableSet_Iic (a := y))
              rw [Set.compl_Iic, probReal_univ] at h1
              rw [← h1]
              exact (ofReal_measureReal (measure_ne_top _ _)).symm
            have hfin : ∫⁻ y in Set.Ioi (0:ℝ), ENNReal.ofReal (1 - F y) < ⊤ := by
              calc ∫⁻ y in Set.Ioi (0:ℝ), ENNReal.ofReal (1 - F y)
                  = ∫⁻ y in Set.Ioi 0, ν {a | y < id a} := by
                    refine lintegral_congr (fun y => ?_); rw [hsurv]
                _ = ∫⁻ x, ENNReal.ofReal (id x) ∂ν := by
                    rw [lintegral_eq_lintegral_meas_lt ν ?_ measurable_id.aemeasurable]
                    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hν0] with x hx
                    simpa using hx
                _ < ⊤ := hν1.lintegral_lt_top
            rcases Nat.eq_zero_or_pos N with hN0 | hNpos
            · subst hN0
              have : n = 0 := by omega
              subst this
              simp
            have hNr : (0:ℝ) < N := by exact_mod_cast hNpos
            set t : ℝ := n / N with ht
            have ht0 : 0 ≤ t := by positivity
            have ht1 : t ≤ 1 := by
              rw [ht, div_le_one hNr]; exact_mod_cast hnN
            have hqnn : ∀ s, 0 ≤ quantile F (1 - s) := fun s => Real.sInf_nonneg (fun y hy => hy.1)
            have hanti : AntitoneOn (fun s => quantile F (1 - s)) (Set.Ioc 0 t) := by
              intro s hs s' hs' hss'
              show quantile F (1 - s') ≤ quantile F (1 - s)
              exact csInf_le_csInf (hbdd _) (hne (1 - s) (by linarith [hs.1]))
                (fun y hy => ⟨hy.1, by linarith [hy.2]⟩)
            have hmeas : AEMeasurable (fun s => quantile F (1 - s)) (volume.restrict (Set.Ioc (0:ℝ) t)) :=
              aemeasurable_restrict_of_antitoneOn measurableSet_Ioc hanti
            have hlc : ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (quantile F (1 - s)) =
                ∫⁻ y in Set.Ioi 0, ENNReal.ofReal (min t (1 - F y)) := by
              rw [lintegral_eq_lintegral_meas_lt _ (ae_of_all _ hqnn) hmeas]
              refine setLIntegral_congr_fun measurableSet_Ioi (fun y hy => ?_)
              rw [Measure.restrict_apply' measurableSet_Ioc]
              have hy0 : (0:ℝ) ≤ y := le_of_lt hy
              have hset : {a | y < quantile F (1 - a)} ∩ Set.Ioc 0 t = Set.Ioc 0 t ∩ Set.Iio (1 - F y) := by
                ext s
                simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_Iio]
                constructor
                · rintro ⟨h1, h2⟩
                  have := (hQ1 (1 - s) (by linarith [h2.1]) y hy0).1 h1
                  exact ⟨h2, by linarith⟩
                · rintro ⟨h2, h1⟩
                  exact ⟨(hQ1 (1 - s) (by linarith [h2.1]) y hy0).2 (by linarith), h2⟩
              rw [hset]
              have hFle : F y ≤ 1 := cdf_le_one ν y
              rcases lt_or_ge t (1 - F y) with hta | hta
              · rw [Set.inter_eq_left.2 (fun s (hs : s ∈ Set.Ioc 0 t) => show s ∈ Set.Iio (1 - F y) from
                    lt_of_le_of_lt hs.2 hta), Real.volume_Ioc, sub_zero,
                  min_eq_left hta.le]
              · have : Set.Ioc 0 t ∩ Set.Iio (1 - F y) = Set.Ioo 0 (1 - F y) := by
                  ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iio, Set.mem_Ioo]
                  constructor
                  · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
                  · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by linarith⟩, h3⟩
                rw [this, Real.volume_Ioo, sub_zero, min_eq_right hta]
            have hlcfin : ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (quantile F (1 - s)) < ⊤ := by
              rw [hlc]
              refine lt_of_le_of_lt (lintegral_mono (fun y => ENNReal.ofReal_le_ofReal (min_le_right _ _))) hfin
            have hint : Integrable (fun s => quantile F (1 - s)) (volume.restrict (Set.Ioc (0:ℝ) t)) :=
              ⟨hmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hqnn)).2 hlcfin⟩
            have hVl : ENNReal.ofReal (Vlim ν t) = ∫⁻ y in Set.Ioi 0, ENNReal.ofReal (min t (1 - F y)) := by
              rw [← hlc, Vlim, intervalIntegral.integral_of_le ht0,
                ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hqnn)]
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), hVl, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine lintegral_congr (fun y => ?_)
            rw [← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_min_of_nonneg _ _ (Nat.cast_nonneg _)]
            congr 2
            rw [ht]; field_simp
          have hA0 : 0 ≤ V x N n := Finset.sum_nonneg (fun i _ => hx i)
          have hB0 : 0 ≤ (N:ℝ) * Vlim ν (n / N) := by
            refine mul_nonneg (Nat.cast_nonneg _) ?_
            unfold Vlim
            exact intervalIntegral.integral_nonneg (by positivity)
              (fun s _ => Real.sInf_nonneg (fun y hy => hy.1))
          have hFm : Measurable (fun y => cdf ν y) := (monotone_cdf ν).measurable
          have hcntm : Measurable (fun y : ℝ => ((((Finset.range N).filter (fun i => y < x i)).card : ℕ) : ℝ)) := by
            refine Antitone.measurable (fun a a' haa => ?_)
            exact Nat.cast_le.2 (Finset.card_le_card (fun i hi => by
              rw [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, lt_of_le_of_lt haa hi.2⟩))
          have hfVm : Measurable (fun y : ℝ => ENNReal.ofReal
              (min (n:ℝ) ((((Finset.range N).filter (fun i => y < x i)).card : ℕ) : ℝ))) :=
            (measurable_const.min hcntm).ennreal_ofReal
          have hfWm : Measurable (fun y : ℝ => ENNReal.ofReal (min (n:ℝ) (N * (1 - cdf ν y)))) :=
            (measurable_const.min (measurable_const.mul (measurable_const.sub hFm))).ennreal_ofReal
          have hmin : ∀ a b : ℝ, min (n:ℝ) a ≤ min (n:ℝ) b + |a - b| := by
            intro a b
            rcases le_total (n:ℝ) b with h1 | h1
            · rw [min_eq_left h1]; linarith [min_le_left (n:ℝ) a, abs_nonneg (a - b)]
            · rw [min_eq_right h1]; linarith [min_le_right (n:ℝ) a, le_abs_self (a - b)]
          have hptA : ∀ y : ℝ, ENNReal.ofReal
              (min (n:ℝ) ((((Finset.range N).filter (fun i => y < x i)).card : ℕ) : ℝ)) ≤
              ENNReal.ofReal (min (n:ℝ) (N * (1 - cdf ν y))) +
              ‖((((Finset.range N).filter (fun i => y < x i)).card : ℕ) : ℝ) - N * (1 - cdf ν y)‖ₑ := by
            intro y
            rw [Real.enorm_eq_ofReal_abs]
            exact le_trans (ENNReal.ofReal_le_ofReal (hmin _ _)) ENNReal.ofReal_add_le
          have hptB : ∀ y : ℝ, ENNReal.ofReal (min (n:ℝ) (N * (1 - cdf ν y))) ≤
              ENNReal.ofReal
              (min (n:ℝ) ((((Finset.range N).filter (fun i => y < x i)).card : ℕ) : ℝ)) +
              ‖((((Finset.range N).filter (fun i => y < x i)).card : ℕ) : ℝ) - N * (1 - cdf ν y)‖ₑ := by
            intro y
            rw [Real.enorm_eq_ofReal_abs, abs_sub_comm]
            exact le_trans (ENNReal.ofReal_le_ofReal (hmin _ _)) ENNReal.ofReal_add_le
          have hIA : ENNReal.ofReal (V x N n) ≤ ENNReal.ofReal (N * Vlim ν (n / N)) +
              ∫⁻ y in Set.Ioi (0:ℝ),
              ‖((((Finset.range N).filter (fun i => y < x i)).card : ℕ) : ℝ) - N * (1 - cdf ν y)‖ₑ := by
            rw [hVpart, hWpart, ← lintegral_add_left hfWm]
            exact lintegral_mono hptA
          have hIB : ENNReal.ofReal (N * Vlim ν (n / N)) ≤ ENNReal.ofReal (V x N n) +
              ∫⁻ y in Set.Ioi (0:ℝ),
              ‖((((Finset.range N).filter (fun i => y < x i)).card : ℕ) : ℝ) - N * (1 - cdf ν y)‖ₑ := by
            rw [hVpart, hWpart, ← lintegral_add_left hfVm]
            exact lintegral_mono hptB
          rw [abs_eq_max_neg, ENNReal.ofReal_max, neg_sub]
          refine max_le ?_ ?_
          · rw [ENNReal.ofReal_sub _ hB0, tsub_le_iff_left]; exact hIA
          · rw [ENNReal.ofReal_sub _ hA0, tsub_le_iff_left]; exact hIB
        -- P4: the customer's choice under a scaling-type menu
        have hchoice : ∀ (x : ℕ → ℝ) (N : ℕ) (p : Menu) (bN : ℝ),
            (∀ n, 1 ≤ n → n ≤ N → p n ≠ ⊤ →
              (n : ℝ) / N ≤ ts ∧ p n = (((N : ℝ) * Vlim ν (n / N) - h (n / N) * g N : ℝ) : WithTop ℝ)) →
            0 ≤ g N →
            (budgetChoice x N p bN = 0 ∨ (1 ≤ budgetChoice x N p bN ∧ budgetChoice x N p bN ≤ N ∧
              (budgetChoice x N p bN : ℝ) / N ≤ ts)) ∧
            budgetProfit x c N p bN = (if budgetChoice x N p bN = 0 then 0 else
              N * φ (budgetChoice x N p bN / N) - h (budgetChoice x N p bN / N) * g N) ∧
            ∀ (m : ℕ) (d : ℝ), 1 ≤ m → m ≤ N → p m ≠ ⊤ → price p m ≤ bN →
              (∀ k ≤ N, |V x N k - N * Vlim ν (k / N)| ≤ d) →
              h (m / N) * g N - 2 * d ≤ h (budgetChoice x N p bN / N) * g N := by
          intro x N p bN hS hg0
          have hne : {n : ℕ | n ∈ affordable N p bN ∧
              ∀ k ∈ affordable N p bN, surplus x N p k ≤ surplus x N p n}.Nonempty := by
            obtain ⟨n, hn, hmax⟩ := Finset.exists_max_image (affordable N p bN) (surplus x N p)
              ⟨0, Finset.mem_insert_self _ _⟩
            exact ⟨n, hn, hmax⟩
          have hmem := Nat.sInf_mem hne
          change budgetChoice x N p bN ∈ _ at hmem
          obtain ⟨haff, hmax⟩ := hmem
          set n := budgetChoice x N p bN with hn_def
          have hcase : n = 0 ∨ (1 ≤ n ∧ n ≤ N ∧ p n ≠ ⊤ ∧ price p n ≤ bN) := by
            rcases Finset.mem_insert.1 haff with h0 | h1
            · exact Or.inl h0
            · rw [Finset.mem_filter] at h1
              rcases Finset.mem_insert.1 h1.1 with h0 | h2
              · exact Or.inl h0
              · rw [Finset.mem_filter, Finset.mem_Icc] at h2
                exact Or.inr ⟨h2.1.1, h2.1.2, h2.2, h1.2⟩
          have hpr : ∀ k, 1 ≤ k → k ≤ N → p k ≠ ⊤ → (k:ℝ)/N ≤ ts ∧
              price p k = (N:ℝ) * Vlim ν (k/N) - h (k/N) * g N := by
            intro k hk1 hkN hk
            obtain ⟨h1, h2⟩ := hS k hk1 hkN hk
            refine ⟨h1, ?_⟩
            unfold price; rw [if_neg (by omega), h2]; rfl
          have hV0' : Vlim ν 0 = 0 := by simp [Vlim]
          refine ⟨?_, ?_, ?_⟩
          · rcases hcase with h0 | ⟨h1, h2, h3, _⟩
            · exact Or.inl h0
            · exact Or.inr ⟨h1, h2, (hpr n h1 h2 h3).1⟩
          · unfold budgetProfit
            rw [← hn_def]
            split_ifs with h0
            · rfl
            · rcases hcase with h0' | ⟨h1, h2, h3, _⟩
              · exact absurd h0' h0
              · rw [(hpr n h1 h2 h3).2]
                have hN : (N:ℝ) ≠ 0 := by
                  have : (1:ℝ) ≤ N := by exact_mod_cast (le_trans h1 h2)
                  positivity
                have e : (N:ℝ) * ((n:ℝ) / N) = n := by field_simp
                simp only [hφ]
                linear_combination c * e
          · intro m d hm1 hmN hmt hmb hd
            have hd0 : 0 ≤ d := by
              simpa [hV0, hV0'] using hd 0 (Nat.zero_le _)
            have hmA : m ∈ affordable N p bN :=
              Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem
                (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hm1, hmN⟩, hmt⟩), hmb⟩)
            have hsm := hmax m hmA
            have hm := abs_le.1 (hd m hmN)
            have hpm := (hpr m hm1 hmN hmt).2
            have hlow : h (m / N) * g N - d ≤ surplus x N p m := by
              unfold surplus; rw [hpm]; linarith [hm.1]
            have hupp : surplus x N p n ≤ h (n / N) * g N + d := by
              rcases hcase with h0 | ⟨h1, h2, h3, _⟩
              · have e0 : ((n:ℕ):ℝ) / N = 0 := by rw [h0]; simp
                rw [e0]
                unfold surplus price
                rw [if_pos h0, h0, hV0]
                nlinarith [mul_nonneg hh0 hg0]
              · have hn := abs_le.1 (hd n h2)
                unfold surplus; rw [(hpr n h1 h2 h3).2]; linarith [hn.2]
            linarith
        have hprofm : ∀ N (p : Menu) (bN : ℝ),
            Measurable (fun ω => budgetProfit (fun i => X i ω) c N p bN) := by
          intro N p bN
          have hS : ∀ j, MeasurableSet {ω | j ∈ affordable N p bN ∧ ∀ l ∈ affordable N p bN,
              surplus (fun i => X i ω) N p l ≤ surplus (fun i => X i ω) N p j} := by
            intro j
            have : {ω | j ∈ affordable N p bN ∧ ∀ l ∈ affordable N p bN,
                surplus (fun i => X i ω) N p l ≤ surplus (fun i => X i ω) N p j} =
                {_ω | j ∈ affordable N p bN} ∩ ⋂ l ∈ affordable N p bN,
                  {ω | surplus (fun i => X i ω) N p l ≤ surplus (fun i => X i ω) N p j} := by
              ext ω; simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
            rw [this]
            refine (MeasurableSet.const _).inter (Finset.measurableSet_biInter _ (fun l _ => ?_))
            exact measurableSet_le ((hVm N l).sub measurable_const) ((hVm N j).sub measurable_const)
          have hchm : Measurable (fun ω => budgetChoice (fun i => X i ω) N p bN) := by
            apply measurable_to_countable'
            intro k
            have : (fun ω => budgetChoice (fun i => X i ω) N p bN) ⁻¹' {k} =
                {ω | k ∈ affordable N p bN ∧ ∀ l ∈ affordable N p bN,
                  surplus (fun i => X i ω) N p l ≤ surplus (fun i => X i ω) N p k} ∩
                ⋂ j ∈ Finset.range k, {ω | j ∈ affordable N p bN ∧ ∀ l ∈ affordable N p bN,
                  surplus (fun i => X i ω) N p l ≤ surplus (fun i => X i ω) N p j}ᶜ := by
              ext ω
              simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
                Finset.mem_range, Set.mem_compl_iff]
              set S := {n : ℕ | n ∈ affordable N p bN ∧ ∀ l ∈ affordable N p bN,
                  surplus (fun i => X i ω) N p l ≤ surplus (fun i => X i ω) N p n} with hSdef
              have hne : S.Nonempty := by
                obtain ⟨n, hn, hmax⟩ := Finset.exists_max_image (affordable N p bN)
                  (surplus (fun i => X i ω) N p) ⟨0, Finset.mem_insert_self _ _⟩
                exact ⟨n, hn, hmax⟩
              change sInf S = k ↔ k ∈ S ∧ ∀ j, j < k → j ∉ S
              constructor
              · rintro rfl
                exact ⟨Nat.sInf_mem hne, fun j hj => Nat.notMem_of_lt_sInf hj⟩
              · rintro ⟨hk, hlt⟩
                refine le_antisymm (Nat.sInf_le hk) ?_
                by_contra hcon
                push Not at hcon
                exact hlt _ hcon (Nat.sInf_mem hne)
            rw [this]
            exact (hS k).inter (Finset.measurableSet_biInter _ (fun j _ => (hS j).compl))
          exact (measurable_from_nat (f := fun k : ℕ => if k = 0 then (0:ℝ) else
            price p k - (k:ℝ) * c)).comp hchm
        -- P8: the core lower bound
        have hcore : ∀ ε > 0, ∃ m : ℕ → ℕ, ∀ᶠ N : ℕ in atTop,
            (0 < m N → (m N : ℝ) / N ≤ ts ∧ m N ≤ N ∧
              0 ≤ (N : ℝ) * Vlim ν (m N / N) - h (m N / N) * g N) ∧
            ∀ p : Menu, (∀ n, 1 ≤ n → n ≤ N → p n ≠ ⊤ →
              (n : ℝ) / N ≤ ts ∧ p n = (((N : ℝ) * Vlim ν (n / N) - h (n / N) * g N : ℝ) : WithTop ℝ)) →
            (0 < m N → p (m N) = (((N : ℝ) * Vlim ν (m N / N) - h (m N / N) * g N : ℝ) : WithTop ℝ)) →
            L - ε ≤ budgetExpProfit P X c N p (b N) / N := by
          intro ε hε
          clear hrank hVm hBm hD hOpt hBdd hsurplus htail hν1 hν0 hXlaw hXi hXm hhcont hV0
          obtain ⟨hts0, hts1, hV00, hVcont, hVmono, hφmono, hφts⟩ := hP6
          have hφ0 : φ 0 = 0 := by simp [hφ, hV00]
          have hφnn : ∀ s ∈ Set.Icc 0 ts, 0 ≤ φ s := fun s hs =>
            hφ0 ▸ hφmono ⟨le_rfl, hts0.le⟩ hs hs.1
          have hhmon : MonotoneOn h (Set.Icc 0 1) := hhmono.monotoneOn
          have hhle : ∀ s ∈ Set.Icc (0:ℝ) 1, 0 ≤ h s ∧ h s ≤ h 1 := fun s hs =>
            ⟨le_trans hh0 (hhmon ⟨le_rfl, zero_le_one⟩ hs hs.1), hhmon hs ⟨zero_le_one, le_rfl⟩ hs.2⟩
          have hh1 : 0 ≤ h 1 := (hhle 1 ⟨zero_le_one, le_rfl⟩).1
          have hgpos : ∀ᶠ N : ℕ in atTop, 0 < g N := by
            filter_upwards [hgω.eventually_gt_atTop 0] with N hN
            rcases div_pos_iff.1 hN with h1 | h1
            · exact h1.1
            · exact absurd h1.2 (not_lt.2 (Real.sqrt_nonneg _))
          have hgN : Tendsto (fun N : ℕ => g N / N) atTop (𝓝 0) := hgo.tendsto_div_nhds_zero
          have hsg : Tendsto (fun N : ℕ => Real.sqrt N / g N) atTop (𝓝 0) := by
            have := hgω.inv_tendsto_atTop
            refine this.congr (fun N => ?_)
            simp [inv_div]
          have hlow0 : ∀ N (p : Menu), (∀ n, 1 ≤ n → n ≤ N → p n ≠ ⊤ →
              (n : ℝ) / N ≤ ts ∧ p n = (((N : ℝ) * Vlim ν (n / N) - h (n / N) * g N : ℝ) : WithTop ℝ)) →
              0 ≤ g N → ∀ x : ℕ → ℝ, -(h 1 * g N) ≤ budgetProfit x c N p (b N) := by
            intro N p hS hg x
            obtain ⟨h1, h2, -⟩ := hchoice x N p (b N) hS hg
            rw [h2]
            split_ifs with hn0
            · have := mul_nonneg hh1 hg; linarith
            · rcases h1 with h1 | ⟨h1a, h1b, h1c⟩
              · exact absurd h1 hn0
              · have hN : (0:ℝ) < N := by exact_mod_cast (lt_of_lt_of_le h1a h1b)
                have hmem : ((budgetChoice x N p (b N) : ℕ) : ℝ) / N ∈ Set.Icc 0 ts :=
                  ⟨by positivity, h1c⟩
                have e1 := hφnn _ hmem
                have e2 := (hhle _ ⟨hmem.1, le_trans hmem.2 hts1⟩).2
                have e3 : 0 ≤ (N:ℝ) * φ (((budgetChoice x N p (b N) : ℕ) : ℝ) / N) := mul_nonneg hN.le e1
                have e4 := mul_le_mul_of_nonneg_right e2 hg
                linarith
          have hint : ∀ N (p : Menu), (∀ n, 1 ≤ n → n ≤ N → p n ≠ ⊤ →
              (n : ℝ) / N ≤ ts ∧ p n = (((N : ℝ) * Vlim ν (n / N) - h (n / N) * g N : ℝ) : WithTop ℝ)) →
              0 ≤ g N → Integrable (fun ω => budgetProfit (fun i => X i ω) c N p (b N)) P := by
            intro N p hS hg
            refine Integrable.of_bound (hprofm N p (b N)).aestronglyMeasurable (max (b N) (h 1 * g N))
              (ae_of_all _ (fun ω => ?_))
            rw [Real.norm_eq_abs, abs_le]
            have h1 := hlow0 N p hS hg (fun i => X i ω)
            have h2 := hpt (fun i => X i ω) N p (b N) (hb N)
            have h3 := (hBbd N (b N) (hb N) ω).2
            constructor
            · linarith [le_max_right (b N) (h 1 * g N)]
            · linarith [le_max_left (b N) (h 1 * g N)]
          set ε' := min (ε/8) (min (bbar/2) (L/8)) with hε'def
          have hε'pos : 0 < ε' := lt_min (by linarith) (lt_min (by linarith) (by linarith))
          have hε'1 : ε' ≤ ε/8 := min_le_left _ _
          have hε'2 : ε' ≤ bbar/2 := le_trans (min_le_right _ _) (min_le_left _ _)
          have hε'3 : ε' ≤ L/8 := le_trans (min_le_right _ _) (min_le_right _ _)
          obtain ⟨t, ht, htV, htφ⟩ := hgood ε' hε'pos (by linarith)
          rcases ht.1.eq_or_lt with ht0 | htpos
          · -- t = 0
            subst ht0
            refine ⟨fun _ => 0, ?_⟩
            have hL2 : L ≤ 2 * ε' := by rw [hφ0] at htφ; linarith
            have hsm : Tendsto (fun N : ℕ => h 1 * (g N / N)) atTop (𝓝 0) := by
              simpa using hgN.const_mul (h 1)
            filter_upwards [hgpos, (tendsto_order.1 hsm).2 (ε/2) (by linarith), eventually_ge_atTop 1]
              with N hgN' hsmall hN1
            refine ⟨fun hh => absurd hh (lt_irrefl 0), fun p hS _ => ?_⟩
            have hNpos : (0:ℝ) < N := by exact_mod_cast hN1
            have hE : -(h 1 * g N) ≤ budgetExpProfit P X c N p (b N) := by
              unfold budgetExpProfit
              have := integral_mono (integrable_const (-(h 1 * g N))) (hint N p hS hgN'.le)
                (fun ω => hlow0 N p hS hgN'.le _)
              simpa using this
            rw [le_div_iff₀ hNpos]
            rw [← mul_div_assoc, div_lt_iff₀ hNpos] at hsmall
            linarith [mul_le_mul_of_nonneg_right (show L - ε ≤ -(ε/2) by linarith) hNpos.le]
          · -- t > 0
            refine ⟨fun N => ⌊(N:ℝ) * t⌋₊, ?_⟩
            obtain ⟨δ, hδ, hδu⟩ := hunif ε' hε'pos
            obtain ⟨C, hC⟩ := hDint
            set C' := max C 0 with hC'
            have hC'0 : 0 ≤ C' := le_max_right _ _
            have ht1 : t ≤ 1 := le_trans ht.2 hts1
            have hmem : ∀ N : ℕ, 1 ≤ N → (⌊(N:ℝ) * t⌋₊ : ℝ) / N ∈ Set.Icc 0 t := by
              intro N hN
              have hNpos : (0:ℝ) < N := by exact_mod_cast hN
              refine ⟨by positivity, ?_⟩
              rw [div_le_iff₀ hNpos]
              have := Nat.floor_le (mul_nonneg hNpos.le ht.1)
              linarith
            have hmN : Tendsto (fun N : ℕ => (⌊(N:ℝ) * t⌋₊ : ℝ) / N) atTop (𝓝 t) := by
              have hlo : Tendsto (fun N : ℕ => t - 1 / (N:ℝ)) atTop (𝓝 t) := by
                simpa using (tendsto_const_nhds (x := t)).sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
              refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
              · filter_upwards [eventually_ge_atTop 1] with N hN
                have hNpos : (0:ℝ) < N := by exact_mod_cast hN
                rw [le_div_iff₀ hNpos, sub_mul, one_div, inv_mul_cancel₀ hNpos.ne']
                have := Nat.lt_floor_add_one ((N:ℝ) * t)
                linarith
              · filter_upwards [eventually_ge_atTop 1] with N hN
                exact (hmem N hN).2
            have hVt : Tendsto (fun N : ℕ => Vlim ν ((⌊(N:ℝ) * t⌋₊ : ℝ) / N)) atTop (𝓝 (Vlim ν t)) := by
              have hc := hVcont t ⟨ht.1, ht1⟩
              refine hc.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hmN, ?_⟩)
              filter_upwards [eventually_ge_atTop 1] with N hN
              exact ⟨(hmem N hN).1, le_trans (hmem N hN).2 ht1⟩
            have hφt : Tendsto (fun N : ℕ => φ ((⌊(N:ℝ) * t⌋₊ : ℝ) / N)) atTop (𝓝 (φ t)) :=
              hVt.sub (hmN.mul_const c)
            have hR : Tendsto (fun N : ℕ => φ ((⌊(N:ℝ) * t⌋₊ : ℝ) / N) - ε' - h 1 * (g N / N) -
                φ ((⌊(N:ℝ) * t⌋₊ : ℝ) / N) * (2 * C' / δ * (Real.sqrt N / g N))) atTop
                (𝓝 (φ t - ε' - h 1 * 0 - φ t * (2 * C' / δ * 0))) :=
              ((hφt.sub_const ε').sub (hgN.const_mul _)).sub (hφt.mul (hsg.const_mul _))
            have hRev := (tendsto_order.1 hR).1 (L - ε) (by simp; linarith)
            have hVpos : 0 < Vlim ν t := by
              have : 0 ≤ t * c := mul_nonneg ht.1 hc
              have : φ t = Vlim ν t - t * c := rfl
              linarith
            have hVg : Tendsto (fun N : ℕ => Vlim ν ((⌊(N:ℝ) * t⌋₊ : ℝ) / N) - h 1 * (g N / N)) atTop
                (𝓝 (Vlim ν t - h 1 * 0)) := hVt.sub (hgN.const_mul _)
            have hVgev := (tendsto_order.1 hVg).1 0 (by simp; linarith)
            have hbev := (tendsto_order.1 hblim).1 (bbar - ε') (by linarith)
            have hNt : ∀ᶠ N : ℕ in atTop, (1:ℝ) ≤ (N:ℝ) * t :=
              (tendsto_natCast_atTop_atTop.atTop_mul_const htpos).eventually_ge_atTop 1
            filter_upwards [hgpos, hRev, hVgev, hbev, hNt, eventually_ge_atTop 1]
              with N hg hRN hVN hbN hNtN hN1
            have hNpos : (0:ℝ) < N := by exact_mod_cast hN1
            set m := ⌊(N:ℝ) * t⌋₊ with hmdef
            have hm1 : 1 ≤ m := Nat.le_floor (by simpa using hNtN)
            have hmle : m ≤ N := by
              have h1 := Nat.floor_le (mul_nonneg hNpos.le ht.1)
              have h2 : (N:ℝ) * t ≤ N := mul_le_of_le_one_right hNpos.le ht1
              exact_mod_cast h1.trans h2
            have hmmem0 := hmem N hN1
            have hmmem : (m:ℝ) / N ∈ Set.Icc 0 ts := ⟨hmmem0.1, hmmem0.2.trans ht.2⟩
            have hmmem1 : (m:ℝ) / N ∈ Set.Icc (0:ℝ) 1 := ⟨hmmem0.1, hmmem0.2.trans ht1⟩
            have hhm := hhle _ hmmem1
            have hval0 : 0 ≤ (N:ℝ) * Vlim ν (m / N) - h (m / N) * g N := by
              have e1 : h (m / N) * g N ≤ h 1 * g N := mul_le_mul_of_nonneg_right hhm.2 hg.le
              have e2 : h 1 * g N = N * (h 1 * (g N / N)) := by field_simp
              have e3 := mul_pos hNpos hVN
              rw [mul_sub] at e3
              linarith
            refine ⟨fun _ => ⟨hmmem.2, hmle, hval0⟩, fun p hS hpm => ?_⟩
            have hpm' := hpm (by omega)
            have hprice : price p m ≤ b N := by
              have e0 : price p m = (N:ℝ) * Vlim ν (m / N) - h (m / N) * g N := by
                rw [price, if_neg (by omega), hpm', WithTop.untopD_coe]
              rw [e0]
              have e1 : 0 ≤ h (m / N) * g N := mul_nonneg hhm.1 hg.le
              have e2 : Vlim ν (m / N) ≤ Vlim ν t :=
                hVmono hmmem1 ⟨ht.1, ht1⟩ hmmem0.2
              rw [lt_div_iff₀ hNpos] at hbN
              have e3 := mul_le_mul_of_nonneg_left e2 hNpos.le
              have e4 := mul_le_mul_of_nonneg_left htV hNpos.le
              linarith
            set bad := {ω | ENNReal.ofReal (δ * g N / 2) ≤ D N ω} with hbad
            have hbadm : MeasurableSet bad := measurableSet_le measurable_const (hDm N)
            have hφm0 : 0 ≤ φ ((m:ℝ) / N) := hφnn _ hmmem
            have hpt' : ∀ᵐ ω ∂P, ((N:ℝ) * φ ((m:ℝ) / N) - N * ε' - h 1 * g N) -
                ((N:ℝ) * φ ((m:ℝ) / N)) * bad.indicator 1 ω ≤
                budgetProfit (fun i => X i ω) c N p (b N) := by
              filter_upwards [hXnn] with ω hω
              by_cases hω' : ω ∈ bad
              · rw [Set.indicator_of_mem hω', Pi.one_apply, mul_one]
                have := hlow0 N p hS hg.le (fun i => X i ω)
                have : 0 ≤ (N:ℝ) * ε' := by positivity
                linarith
              · rw [Set.indicator_of_notMem hω', mul_zero, sub_zero]
                have hlt : D N ω < ENNReal.ofReal (δ * g N / 2) := not_le.1 hω'
                have hne : D N ω ≠ ⊤ := ne_top_of_lt hlt
                have hd : ∀ k ≤ N, |V (fun i => X i ω) N k - N * Vlim ν (k / N)| ≤ (D N ω).toReal :=
                  fun k hk => (ENNReal.ofReal_le_iff_le_toReal hne).1 (hVD _ hω N k hk)
                have hdlt : (D N ω).toReal < δ * g N / 2 := by
                  have := (ENNReal.toReal_lt_toReal hne ENNReal.ofReal_ne_top).2 hlt
                  rwa [ENNReal.toReal_ofReal (by positivity)] at this
                obtain ⟨h1, h2, h3⟩ := hchoice (fun i => X i ω) N p (b N) hS hg.le
                have h4 := h3 m (D N ω).toReal hm1 hmle (by rw [hpm']; exact WithTop.coe_ne_top)
                  hprice hd
                set n := budgetChoice (fun i => X i ω) N p (b N) with hn
                have hnmem : (n:ℝ) / N ∈ Set.Icc 0 ts := by
                  rcases h1 with h1 | ⟨_, _, h1c⟩
                  · rw [h1]; simp [hts0.le]
                  · exact ⟨by positivity, h1c⟩
                have hhh : h (m / N) - δ ≤ h (n / N) := by
                  have e5 : (h (m / N) - δ) * g N = h (m / N) * g N - δ * g N := by ring
                  have : (h (m / N) - δ) * g N < h (n / N) * g N := by linarith
                  exact (lt_of_mul_lt_mul_right this hg.le).le
                have hφφ := hδu _ hnmem _ hmmem hhh
                rw [h2]
                split_ifs with hn0
                · rw [hn0] at hφφ
                  simp only [Nat.cast_zero, zero_div] at hφφ
                  rw [hφ0] at hφφ
                  have e6 : 0 ≤ h 1 * g N := mul_nonneg hh1 hg.le
                  have e7 := mul_le_mul_of_nonneg_left hφφ hNpos.le
                  rw [mul_sub, mul_zero] at e7
                  linarith
                · have hhn := (hhle _ ⟨hnmem.1, hnmem.2.trans hts1⟩).2
                  have e7 := mul_le_mul_of_nonneg_left hφφ hNpos.le
                  rw [mul_sub] at e7
                  have e8 := mul_le_mul_of_nonneg_right hhn hg.le
                  linarith
            have hind : Integrable (fun ω => ((N:ℝ) * φ ((m:ℝ) / N)) * bad.indicator 1 ω) P :=
              ((integrable_indicator_iff hbadm).2 (integrable_const (1:ℝ)).integrableOn).const_mul _
            have hAint : Integrable (fun ω => ((N:ℝ) * φ ((m:ℝ) / N) - N * ε' - h 1 * g N) -
                ((N:ℝ) * φ ((m:ℝ) / N)) * bad.indicator 1 ω) P := (integrable_const _).sub hind
            have hEq : ∫ ω, (((N:ℝ) * φ ((m:ℝ) / N) - N * ε' - h 1 * g N) -
                ((N:ℝ) * φ ((m:ℝ) / N)) * bad.indicator 1 ω) ∂P =
                ((N:ℝ) * φ ((m:ℝ) / N) - N * ε' - h 1 * g N) - ((N:ℝ) * φ ((m:ℝ) / N)) * P.real bad := by
              have hI : ∫ ω, bad.indicator 1 ω ∂P = P.real bad := integral_indicator_one hbadm
              rw [integral_sub (integrable_const _) hind, integral_const_mul, hI]
              simp
            have hE : ((N:ℝ) * φ ((m:ℝ) / N) - N * ε' - h 1 * g N) - ((N:ℝ) * φ ((m:ℝ) / N)) * P.real bad
                ≤ budgetExpProfit P X c N p (b N) :=
              hEq ▸ integral_mono_ae hAint (hint N p hS hg.le) hpt'
            have hPbad : P.real bad ≤ 2 * C' / δ * (Real.sqrt N / g N) := by
              have h1 : P bad ≤ (∫⁻ ω, D N ω ∂P) / ENNReal.ofReal (δ * g N / 2) :=
                meas_ge_le_lintegral_div (hDm N).aemeasurable (by simp; positivity) ENNReal.ofReal_ne_top
              have h2 : (∫⁻ ω, D N ω ∂P) ≤ ENNReal.ofReal (C' * Real.sqrt N) :=
                (hC N).trans (ENNReal.ofReal_le_ofReal
                  (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)))
              have h3 : P bad ≤ ENNReal.ofReal (C' * Real.sqrt N / (δ * g N / 2)) := by
                rw [ENNReal.ofReal_div_of_pos (by positivity)]
                exact h1.trans (ENNReal.div_le_div_right h2 _)
              have h4 := ENNReal.toReal_le_of_le_ofReal (by positivity) h3
              calc P.real bad = (P bad).toReal := rfl
                _ ≤ _ := h4
                _ = _ := by field_simp
            have hBP : ((N:ℝ) * φ ((m:ℝ) / N)) * P.real bad ≤
                ((N:ℝ) * φ ((m:ℝ) / N)) * (2 * C' / δ * (Real.sqrt N / g N)) :=
              mul_le_mul_of_nonneg_left hPbad (by positivity)
            have hgg : g N / N * N = g N := div_mul_cancel₀ _ hNpos.ne'
            rw [le_div_iff₀ hNpos]
            have hRN' := mul_lt_mul_of_pos_right hRN hNpos
            have : (φ ((m:ℝ) / N) - ε' - h 1 * (g N / N) -
                φ ((m:ℝ) / N) * (2 * C' / δ * (Real.sqrt N / g N))) * N =
                ((N:ℝ) * φ ((m:ℝ) / N) - N * ε' - h 1 * g N) -
                ((N:ℝ) * φ ((m:ℝ) / N)) * (2 * C' / δ * (Real.sqrt N / g N)) := by
              linear_combination (-(h 1)) * hgg
            linarith
        -- P9: the upper bound on the benchmark
        have hupper : ∀ ε > 0, ∀ᶠ N : ℕ in atTop, budgetBenchmark P X c N (b N) / N ≤ L + ε := by
          intro ε hε
          obtain ⟨C, hC⟩ := hDint
          set C' := max C 0 with hC'
          have hDfin : ∀ N, ∫⁻ ω, D N ω ∂P ≠ ⊤ := fun N =>
            ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hC N)
          have hpw : ∀ N : ℕ, 1 ≤ N → ∀ ω, (∀ i, 0 ≤ X i ω) → D N ω ≠ ⊤ →
              ((Finset.range (N + 1)).image
                (fun n => restrictedValue (fun i => X i ω) N n (b N) - (n : ℝ) * c)).sup' (by simp) id
                ≤ N * (L + |b N / N - bbar|) + (D N ω).toReal := by
            intro N hN ω hx htop
            have hNpos : (0:ℝ) < N := by exact_mod_cast hN
            refine Finset.sup'_le _ _ (fun y hy => ?_)
            obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hy
            have hnN : n ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
            have h1 := hVD (fun i => X i ω) hx N n hnN
            have h2 : |V (fun i => X i ω) N n - N * Vlim ν (n / N)| ≤ (D N ω).toReal := by
              rw [← ENNReal.ofReal_le_iff_le_toReal htop]; exact h1
            have hmem : min (Vlim ν (n / N)) bbar - (n / N) * c ≤ L :=
              le_csSup hBdd ⟨(n:ℝ) / N, ⟨by positivity, by
                rw [div_le_one hNpos]; exact_mod_cast hnN⟩, rfl⟩
            have hNL := mul_le_mul_of_nonneg_left hmem hNpos.le
            have hnc : (N:ℝ) * ((n:ℝ) / N * c) = n * c := by field_simp
            rw [mul_sub, hnc] at hNL
            have hbN : b N = N * (b N / N) := by field_simp
            have hab := le_abs_self (b N / N - bbar)
            have hmin1 : min (N * Vlim ν (n / N)) (b N) ≤
                N * min (Vlim ν (n / N)) bbar + N * |b N / N - bbar| := by
              have hNa : 0 ≤ (N:ℝ) * |b N / N - bbar| := by positivity
              rcases min_cases (Vlim ν (n / N)) bbar with ⟨hm, _⟩ | ⟨hm, _⟩
              · rw [hm]; linarith [min_le_left (N * Vlim ν (n / N)) (b N)]
              · rw [hm]
                have : (N:ℝ) * (b N / N) ≤ N * bbar + N * |b N / N - bbar| := by
                  rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) hNpos.le
                linarith [min_le_right (N * Vlim ν (n / N)) (b N)]
            have hmin2 : min (V (fun i => X i ω) N n) (b N) ≤
                min (N * Vlim ν (n / N)) (b N) + (D N ω).toReal := by
              have hV : V (fun i => X i ω) N n ≤ N * Vlim ν (n / N) + (D N ω).toReal := by
                linarith [le_abs_self (V (fun i => X i ω) N n - N * Vlim ν (n / N))]
              have hd : 0 ≤ (D N ω).toReal := ENNReal.toReal_nonneg
              rcases min_cases (N * Vlim ν (n / N)) (b N) with ⟨hm, _⟩ | ⟨hm, _⟩
              · rw [hm]; linarith [min_le_left (V (fun i => X i ω) N n) (b N)]
              · rw [hm]; linarith [min_le_right (V (fun i => X i ω) N n) (b N)]
            simp only [id, restrictedValue]
            nlinarith
          have hbound : ∀ N : ℕ, 1 ≤ N →
              budgetBenchmark P X c N (b N) ≤ N * (L + |b N / N - bbar|) + C' * Real.sqrt N := by
            intro N hN
            have hBint : Integrable (fun ω => ((Finset.range (N + 1)).image
              (fun n => restrictedValue (fun i => X i ω) N n (b N) - (n : ℝ) * c)).sup' (by simp) id) P := by
              refine Integrable.of_bound (hBm N (b N)).aestronglyMeasurable (b N) (ae_of_all _ (fun ω => ?_))
              rw [Real.norm_eq_abs, abs_le]
              have := hBbd N (b N) (hb N) ω
              constructor <;> linarith [(hb N).le]
            have hDI : Integrable (fun ω => (D N ω).toReal) P :=
              integrable_toReal_of_lintegral_ne_top (hDm N).aemeasurable (hDfin N)
            have hlt : ∀ᵐ ω ∂P, D N ω < ⊤ := ae_lt_top (hDm N) (hDfin N)
            unfold budgetBenchmark
            calc _ ≤ ∫ ω, (N * (L + |b N / N - bbar|) + (D N ω).toReal) ∂P := by
                  refine integral_mono_ae hBint ((integrable_const _).add hDI) ?_
                  filter_upwards [hXnn, hlt] with ω hx hl
                  exact hpw N hN ω hx hl.ne
              _ = N * (L + |b N / N - bbar|) + (∫⁻ ω, D N ω ∂P).toReal := by
                  rw [integral_add (integrable_const _) hDI, integral_toReal (hDm N).aemeasurable hlt]
                  simp
              _ ≤ N * (L + |b N / N - bbar|) + C' * Real.sqrt N := by
                  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hC N)
                  rw [ENNReal.toReal_ofReal'] at h1
                  have h2 : max (C * Real.sqrt N) 0 ≤ C' * Real.sqrt N := by
                    rw [hC']
                    apply max_le
                    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
                    · exact mul_nonneg (le_max_right _ _) (Real.sqrt_nonneg _)
                  linarith
          have hT1 : ∀ᶠ N : ℕ in atTop, |b N / N - bbar| < ε / 2 := by
            have : Tendsto (fun N : ℕ => |b N / N - bbar|) atTop (𝓝 0) := by
              have := (hblim.sub_const bbar).abs
              simpa using this
            exact (tendsto_order.1 this).2 _ (by linarith)
          have hT2 : ∀ᶠ N : ℕ in atTop, C' / Real.sqrt N < ε / 2 := by
            have : Tendsto (fun N : ℕ => C' / Real.sqrt N) atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
            exact (tendsto_order.1 this).2 _ (by linarith)
          filter_upwards [hT1, hT2, eventually_ge_atTop 1] with N h1 h2 hN
          have hNpos : (0:ℝ) < N := by exact_mod_cast hN
          have hs : 0 < Real.sqrt N := Real.sqrt_pos.2 hNpos
          have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hNpos.le
          have hB := hbound N hN
          rw [div_le_iff₀ hNpos]
          have e1 : C' * Real.sqrt N = N * (C' / Real.sqrt N) := by
            field_simp; rw [Real.sq_sqrt hNpos.le]
          have e2 := mul_le_mul_of_nonneg_left h1.le hNpos.le
          have e3 := mul_le_mul_of_nonneg_left h2.le hNpos.le
          nlinarith
        -- assembly
        have hscalS : ∀ N, ∀ n, 1 ≤ n → n ≤ N → scalingBudgetMenu ν c g h N n ≠ ⊤ →
            (n : ℝ) / N ≤ ts ∧ scalingBudgetMenu ν c g h N n =
              (((N : ℝ) * Vlim ν (n / N) - h (n / N) * g N : ℝ) : WithTop ℝ) := by
          intro N n _ _ hne
          unfold scalingBudgetMenu at hne ⊢
          split_ifs at hne ⊢ with h1
          · exact ⟨h1, by norm_cast⟩
          · exact absurd rfl hne
        have hB : Tendsto (fun N : ℕ =>
            budgetExpProfit P X c N (scalingBudgetMenu ν c g h N) (b N) / N) atTop (𝓝 L) := by
          rw [tendsto_order]
          refine ⟨fun a ha => ?_, fun a ha => ?_⟩
          · obtain ⟨m, hm⟩ := hcore ((L - a) / 2) (by linarith)
            filter_upwards [hm] with N hN
            have := hN.2 _ (hscalS N) (fun hpos => by
              have h1 := (hN.1 hpos).1
              unfold scalingBudgetMenu; rw [if_pos h1]; norm_cast)
            linarith
          · filter_upwards [hupper ((a - L) / 2) (by linarith), eventually_ge_atTop 1] with N hN hN1
            have hNpos : (0:ℝ) < N := by exact_mod_cast hN1
            have := div_le_div_of_nonneg_right (hD N (scalingBudgetMenu ν c g h N)) hNpos.le
            linarith
        have hA : Tendsto (fun N : ℕ => budgetBenchmark P X c N (b N) / N) atTop (𝓝 L) := by
          rw [tendsto_order]
          refine ⟨fun a ha => ?_, fun a ha => ?_⟩
          · filter_upwards [(tendsto_order.1 hB).1 a ha, eventually_ge_atTop 1] with N hN hN1
            have hNpos : (0:ℝ) < N := by exact_mod_cast hN1
            have := div_le_div_of_nonneg_right (hD N (scalingBudgetMenu ν c g h N)) hNpos.le
            linarith
          · filter_upwards [hupper ((a - L) / 2) (by linarith)] with N hN
            linarith
        have hE : Tendsto (fun N : ℕ => budgetOptProfit P X c N (b N) / N) atTop (𝓝 L) := by
          rw [tendsto_order]
          refine ⟨fun a ha => ?_, fun a ha => ?_⟩
          · obtain ⟨m, hm⟩ := hcore ((L - a) / 2) (by linarith)
            filter_upwards [hm, eventually_ge_atTop 1] with N hN hN1
            have hNpos : (0:ℝ) < N := by exact_mod_cast hN1
            classical
            let p' : Menu := fun n => if n = m N ∧ 0 < m N ∧ (m N : ℝ) / N ≤ ts ∧
                0 ≤ (N : ℝ) * Vlim ν (m N / N) - h (m N / N) * g N then
                (((N : ℝ) * Vlim ν (m N / N) - h (m N / N) * g N : ℝ) : WithTop ℝ) else ⊤
            have hp'BSP : IsBSPMenu p' := by
              intro n r hr
              simp only [p'] at hr
              split_ifs at hr with h1
              · have := WithTop.coe_injective hr
                rw [← this]; exact h1.2.2.2
              · exact absurd hr (by simp)
            have hp'S : ∀ n, 1 ≤ n → n ≤ N → p' n ≠ ⊤ →
                (n : ℝ) / N ≤ ts ∧ p' n = (((N : ℝ) * Vlim ν (n / N) - h (n / N) * g N : ℝ) : WithTop ℝ) := by
              intro n _ _ hne
              simp only [p'] at hne ⊢
              split_ifs at hne ⊢ with h1
              · obtain ⟨rfl, _, h3, _⟩ := h1
                exact ⟨h3, rfl⟩
              · exact absurd rfl hne
            have hp'm : 0 < m N → p' (m N) = (((N : ℝ) * Vlim ν (m N / N) - h (m N / N) * g N : ℝ) : WithTop ℝ) := by
              intro hpos
              obtain ⟨h1, _, h3⟩ := hN.1 hpos
              change ite _ _ _ = _
              rw [if_pos ⟨rfl, hpos, h1, h3⟩]
            have h1 := hN.2 p' hp'S hp'm
            have h2 : budgetExpProfit P X c N p' (b N) ≤ budgetOptProfit P X c N (b N) :=
              le_ciSup (f := fun q : {p : Menu // IsBSPMenu p} => budgetExpProfit P X c N q.1 (b N))
                ⟨budgetBenchmark P X c N (b N), by rintro _ ⟨q, rfl⟩; exact hD N q.1⟩ ⟨p', hp'BSP⟩
            have := div_le_div_of_nonneg_right h2 hNpos.le
            linarith
          · filter_upwards [hupper ((a - L) / 2) (by linarith), eventually_ge_atTop 1] with N hN hN1
            have hNpos : (0:ℝ) < N := by exact_mod_cast hN1
            have := div_le_div_of_nonneg_right (hOpt N) hNpos.le
            linarith
        have key : ∀ (f k : ℕ → ℝ), Tendsto (fun N : ℕ => f N / N) atTop (𝓝 L) →
            Tendsto (fun N : ℕ => k N / N) atTop (𝓝 L) → Tendsto (fun N => f N / k N) atTop (𝓝 1) := by
          intro f k hf hk
          have := hf.div hk hLpos.ne'
          rw [div_self hLpos.ne'] at this
          refine this.congr' ?_
          filter_upwards [eventually_ge_atTop 1] with N hN
          have : (N:ℝ) ≠ 0 := by positivity
          exact div_div_div_cancel_right₀ this _ _
        exact ⟨key _ _ hB hA, key _ _ hB hE⟩)
