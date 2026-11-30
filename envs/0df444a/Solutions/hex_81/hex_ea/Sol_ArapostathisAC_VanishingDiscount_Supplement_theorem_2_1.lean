-- Prove2me | solution 1 for ArapostathisAC.VanishingDiscount.Supplement.theorem_2_1
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:11:27.077494+00:00
-- url     : https://prove2.me/submissions/7205ca50-0121-4af6-8ae3-dcbf14b53644

import Mathlib
import Definitions.hex_90.hex_14.Def_ArapostathisAC_CanonicalTriplet_CMP
import Definitions.hex_b6.hex_06.Def_ArapostathisAC_VanishingDiscount_Supplement_BorelCriteria

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal
open ArapostathisAC.CanonicalTriplet

open ArapostathisAC
open ArapostathisAC.VanishingDiscount
open ArapostathisAC.VanishingDiscount.Supplement

/-- Theorem 2.1 (p. 289), on Borel state and action spaces. Under Assumptions 2.1–2.3, for every
`β ∈ (0, 1)`:
(i) the DCOE (2.7) `J*_β(x) = T_β(J*_β)(x)` holds for every `x`;
(ii) `f ∈ Π_SD` is discount optimal iff `f(x)` attains the infimum in (2.7) for every `x`;
(iii) a discount optimal `f ∈ Π_SD` exists;
(iv) for every bounded lower semicontinuous `g`, `T_β^k(g)(x) → J*_β(x)` as `k → ∞`;
(v) `J*_β` is nonnegative and lower semicontinuous. -/
theorem solution {S A : Type*} [TopologicalSpace S] [MetrizableSpace S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] [StandardBorelSpace S]
    [TopologicalSpace A] [MetrizableSpace A] [SecondCountableTopology A] [MeasurableSpace A]
    [BorelSpace A] [StandardBorelSpace A]
    (M : BorelCMP S A) (h22 : Assumption22 M) (h23 : Assumption23 M)
    (β : ℝ) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ x, (discValue M β x : EReal) =
        discBellman M β (fun y => (discValue M β y : EReal)) x) ∧
    (∀ f : StationaryPolicy M, IsDiscOptimal M β f ↔
        ∀ x, (M.c (x, f.1 x) : EReal) +
            (β : EReal) * extIntegral (M.P (x, f.1 x)) (fun y => (discValue M β y : EReal)) =
          discBellman M β (fun y => (discValue M β y : EReal)) x) ∧
    (∃ f : StationaryPolicy M, IsDiscOptimal M β f) ∧
    (∀ g : S → ℝ, LowerSemicontinuous g → (∃ C, ∀ x, |g x| ≤ C) →
      ∀ x, Tendsto (fun k : ℕ => (discBellman M β)^[k] (fun y => (g y : EReal)) x) atTop
        (𝓝 (discValue M β x : EReal))) ∧
    (∀ x, 0 ≤ discValue M β x) ∧ LowerSemicontinuous (discValue M β) := by
      classical
      obtain ⟨hβ0, hβ1⟩ := hβ
      -- one-step operator in `ℝ≥0∞`
      obtain ⟨Tf, hTf⟩ : ∃ Tf : (S → ℝ≥0∞) → S × A → ℝ≥0∞, ∀ v p,
          Tf v p = ENNReal.ofReal (M.c p) + ENNReal.ofReal β * ∫⁻ y, v y ∂(M.P p) :=
        ⟨fun v p => ENNReal.ofReal (M.c p) + ENNReal.ofReal β * ∫⁻ y, v y ∂(M.P p), fun _ _ => rfl⟩
      obtain ⟨B, hB⟩ : ∃ B : (S → ℝ≥0∞) → S → ℝ≥0∞, ∀ v x, B v x = ⨅ a ∈ M.U x, Tf v (x, a) :=
        ⟨fun v x => ⨅ a ∈ M.U x, Tf v (x, a), fun _ _ => rfl⟩
      obtain ⟨V, hV0, hVs⟩ : ∃ V : ℕ → S → ℝ≥0∞, V 0 = 0 ∧ ∀ k, V (k + 1) = B (V k) :=
        ⟨fun k => B^[k] 0, rfl, fun k => Function.iterate_succ_apply' _ _ _⟩
      obtain ⟨W, hW⟩ : ∃ W : S → ℝ≥0∞, ∀ x, W x = ⨆ k, V k x := ⟨fun x => ⨆ k, V k x, fun _ => rfl⟩
      -- partial discounted costs
      obtain ⟨Jk, hJk⟩ : ∃ Jk : Policy M → ℕ → S → ℝ≥0∞, ∀ π k x, Jk π k x =
          ∫⁻ ω, ∑ t ∈ Finset.range k, ENNReal.ofReal (β ^ t * M.c (ω t)) ∂(pathMeasure M π x) :=
        ⟨fun π k x => ∫⁻ ω, ∑ t ∈ Finset.range k, ENNReal.ofReal (β ^ t * M.c (ω t))
          ∂(pathMeasure M π x), fun _ _ _ => rfl⟩
      ------------------------------------------------------------------
      -- analytic substrate
      have hL1 : ∀ w : S → ℝ≥0∞, LowerSemicontinuous w → LowerSemicontinuousOn (Tf w) (graphK M) := by
        intro w hw
        have hL : LowerSemicontinuousOn (fun p => ∫⁻ z, w z ∂(M.P p)) (graphK M) := by
          intro p0 hp0 y hy
          by_contra hcon
          rw [Filter.not_eventually] at hcon
          obtain ⟨xs, hxs, hFx⟩ := exists_seq_forall_of_frequently hcon
          let μs : ℕ → ProbabilityMeasure S := fun n => ⟨M.P (xs n), inferInstance⟩
          let μ0 : ProbabilityMeasure S := ⟨M.P p0, inferInstance⟩
          have hconv : Tendsto μs atTop (𝓝 μ0) := by
            rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
            intro f
            have hc := h22 f f.continuous ⟨‖f‖, fun z => by
              simpa [Real.norm_eq_abs] using f.norm_coe_le_norm z⟩
            exact (hc p0 hp0).tendsto.comp hxs
          have hopen : ∀ G : Set S, IsOpen G → M.P p0 G ≤ atTop.liminf (fun n => M.P (xs n) G) :=
            fun G hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hconv hG
          have hw_meas : Measurable w := hw.measurable
          have key : ∀ m : ℕ, ∫⁻ z, min (m : ℝ≥0∞) (w z) ∂(M.P p0) ≤
              atTop.liminf (fun n => ∫⁻ z, min (m : ℝ≥0∞) (w z) ∂(M.P (xs n))) := by
            intro m
            have hmt : (m : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top m
            set f : S → ℝ := fun z => ENNReal.truncateToReal m (w z) with hfdef
            have hf_lsc : LowerSemicontinuous f :=
              (ENNReal.continuous_truncateToReal hmt).comp_lowerSemicontinuous hw
                (ENNReal.monotone_truncateToReal hmt)
            have hf_eq : ∀ z, min (m : ℝ≥0∞) (w z) = ENNReal.ofReal (f z) := by
              intro z
              rw [hfdef]
              simp only [ENNReal.truncateToReal]
              rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top hmt (min_le_left _ _))]
            simp_rw [hf_eq]
            have hf_nn : 0 ≤ f := fun z => ENNReal.truncateToReal_nonneg
            have hf_meas : Measurable f := hf_lsc.measurable
            simp_rw [lintegral_eq_lintegral_meas_lt _ (Eventually.of_forall hf_nn)
              hf_meas.aemeasurable]
            calc ∫⁻ t in Set.Ioi 0, M.P p0 {a | t < f a}
                ≤ ∫⁻ t in Set.Ioi 0, atTop.liminf (fun n => M.P (xs n) {a | t < f a}) :=
                  lintegral_mono (fun t => hopen _ (lowerSemicontinuous_iff_isOpen_preimage.mp hf_lsc t))
              _ ≤ _ := lintegral_liminf_le (fun n => Antitone.measurable (fun s t hst =>
                  measure_mono (fun ω hω => lt_of_le_of_lt hst hω)))
          have hsup : ∀ q, ∫⁻ z, w z ∂(M.P q) = ⨆ m : ℕ, ∫⁻ z, min (m : ℝ≥0∞) (w z) ∂(M.P q) := by
            intro q
            rw [← lintegral_iSup (fun m => measurable_const.min hw_meas)
              (fun a b hab z => min_le_min_right _ (Nat.cast_le.mpr hab))]
            congr 1
            funext z
            change w z = ⨆ m : ℕ, (m : ℝ≥0∞) ⊓ w z
            rw [← iSup_inf_eq, ENNReal.iSup_natCast, top_inf_eq]
          change y < ∫⁻ z, w z ∂(M.P p0) at hy
          rw [hsup] at hy
          obtain ⟨m, hm⟩ := lt_iSup_iff.mp hy
          have h1 := lt_of_lt_of_le hm (key m)
          have h2 : atTop.liminf (fun n => ∫⁻ z, min (m : ℝ≥0∞) (w z) ∂(M.P (xs n))) ≤ y := by
            refine Filter.liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_)
            exact (lintegral_mono fun z => min_le_right _ _).trans (not_lt.mp (hFx n))
          exact lt_irrefl _ (h1.trans_le h2)
        have hc : LowerSemicontinuousOn (fun p => ENNReal.ofReal (M.c p)) (graphK M) :=
          ENNReal.continuous_ofReal.comp_lowerSemicontinuousOn h23.2.1
            (fun a b hab => ENNReal.ofReal_le_ofReal hab)
        have hβL : LowerSemicontinuousOn
            (fun p => ENNReal.ofReal β * ∫⁻ z, w z ∂(M.P p)) (graphK M) :=
          (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp_lowerSemicontinuousOn hL
            (fun a b hab => show ENNReal.ofReal β * a ≤ ENNReal.ofReal β * b by gcongr)
        have hsum := hc.add hβL
        have hfun : Tf w = fun p => ENNReal.ofReal (M.c p) + ENNReal.ofReal β * ∫⁻ z, w z ∂(M.P p) :=
          funext fun p => hTf w p
        rw [hfun]
        exact hsum
      have hBerge : ∀ h : S × A → ℝ≥0∞, LowerSemicontinuousOn h (graphK M) →
          LowerSemicontinuous (fun x => ⨅ a ∈ M.U x, h (x, a)) := by
        have husc : UpperSemicontinuousMulti M.U := h23.1
        clear hL1 hTf hB hV0 hVs hW hJk
        intro h hh x0 y hy
        obtain ⟨y', hyy', hy'⟩ := exists_between hy
        have key : ∀ a ∈ M.U x0, ∃ N ∈ 𝓝 x0, ∃ O : Set A, IsOpen O ∧ a ∈ O ∧
            ∀ x' ∈ N, ∀ b ∈ O, b ∈ M.U x' → y' < h (x', b) := by
          intro a ha
          have hmem : (x0, a) ∈ graphK M := ha
          have hlt : y' < h (x0, a) :=
            lt_of_lt_of_le hy' (iInf₂_le (f := fun a (_ : a ∈ M.U x0) => h (x0, a)) a ha)
          have hev := hh (x0, a) hmem y' hlt
          rw [eventually_nhdsWithin_iff] at hev
          obtain ⟨u, hu, hu'⟩ := mem_nhds_prod_iff.1 hev
          obtain ⟨v, hv, hsub⟩ := hu'
          obtain ⟨O, hOv, hOo, haO⟩ := mem_nhds_iff.1 hv
          refine ⟨u, hu, O, hOo, haO, fun x' hx' b hb hbU => ?_⟩
          exact hsub (Set.mk_mem_prod hx' (hOv hb)) hbU
        choose N hN O hOo haO hO using key
        obtain ⟨t, ht⟩ := (M.U_compact x0).elim_nhds_subcover' O
          (fun a ha => (hOo a ha).mem_nhds (haO a ha))
        have hG : IsOpen (⋃ a ∈ t, O (a : A) a.2) :=
          isOpen_biUnion (fun a _ => hOo _ _)
        have h1 := husc x0 _ hG ht
        have h2 : ∀ᶠ x' in 𝓝 x0, ∀ a ∈ t, x' ∈ N (a : A) a.2 :=
          (Filter.eventually_all_finset t).2 (fun a _ => hN _ _)
        filter_upwards [h1, h2] with x' hx'1 hx'2
        refine lt_of_lt_of_le hyy' (le_iInf₂ fun b hb => ?_)
        obtain ⟨a, hat, hba⟩ := Set.mem_iUnion₂.1 (hx'1 hb)
        exact (hO _ _ x' (hx'2 a hat) b hba hb).le
      have hsel : ∀ h : S × A → ℝ≥0∞, LowerSemicontinuousOn h (graphK M) →
          ∃ f : StationaryPolicy M, ∀ x, h (x, f.1 x) = ⨅ a ∈ M.U x, h (x, a) := by
        intro h hh
        -- a countable separating family of continuous real functions on `A`
        obtain ⟨φ, hφc, hφsep⟩ : ∃ φ : ℕ → A → ℝ, (∀ n, Continuous (φ n)) ∧
            ∀ a b, (∀ n, φ n a = φ n b) → a = b := by
          by_cases hA : Nonempty A
          · let _ : MetricSpace A := TopologicalSpace.metrizableSpaceMetric A
            refine ⟨fun n a => dist a (denseSeq A n), fun n => continuous_id.dist continuous_const,
              fun a b hab => ?_⟩
            have he : (fun y => dist a y) = fun y => dist b y :=
              Continuous.ext_on (denseRange_denseSeq A) (continuous_const.dist continuous_id)
                (continuous_const.dist continuous_id)
                (by rintro _ ⟨n, rfl⟩; simpa [dist_comm] using hab n)
            have := congrFun he a
            simp only [dist_self] at this
            exact (dist_eq_zero.1 this.symm).symm
          · exact ⟨fun _ _ => 0, fun _ => continuous_const, fun a _ _ => (hA ⟨a⟩).elim⟩
        -- sections of `h` are lower semicontinuous on subsets of `U x`
        have hsec : ∀ x (s : Set A), s ⊆ M.U x → LowerSemicontinuousOn (fun a => h (x, a)) s := by
          intro x s hs a ha y hy
          have h1 := hh (x, a) (hs ha) y hy
          have ht : Tendsto (fun a' : A => (x, a')) (𝓝[s] a) (𝓝[graphK M] (x, a)) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨((continuous_const.prodMk continuous_id).tendsto a).mono_left nhdsWithin_le_nhds,
              ?_⟩
            filter_upwards [self_mem_nhdsWithin] with a' ha' using hs ha'
          exact ht.eventually h1
        -- the "restrict to `C`" modification preserves lower semicontinuity on the graph
        have hres : ∀ (g : S × A → ℝ≥0∞) (C : Set A), IsClosed C → LowerSemicontinuousOn g (graphK M) →
            LowerSemicontinuousOn (fun p => if p.2 ∈ C then g p else ⊤) (graphK M) := by
          intro g C hC hg p hp y hy
          by_cases hpC : p.2 ∈ C
          · simp only [hpC, if_true] at hy
            filter_upwards [hg p hp y hy] with q hq
            split_ifs
            · exact hq
            · exact lt_of_lt_of_le hq le_top
          · simp only [hpC, if_false] at hy
            have hO : {q : S × A | q.2 ∉ C} ∈ 𝓝[graphK M] p :=
              mem_nhdsWithin_of_mem_nhds ((hC.isOpen_compl.preimage continuous_snd).mem_nhds hpC)
            filter_upwards [hO] with q hq
            have hq' : q.2 ∉ C := hq
            simp only [hq', if_false]
            exact hy
        -- the argmin step
        have hstep : ∀ (K : S → Set A) (ψ : A → ℝ), Continuous ψ →
            (∀ x, IsCompact (K x)) → (∀ x, (K x).Nonempty) →
            (∀ C : Set A, IsClosed C → MeasurableSet {x | (K x ∩ C).Nonempty}) →
            (∀ x, IsCompact {a ∈ K x | ∀ b ∈ K x, ψ a ≤ ψ b}) ∧
            (∀ x, ({a ∈ K x | ∀ b ∈ K x, ψ a ≤ ψ b}).Nonempty) ∧
            (∀ C : Set A, IsClosed C →
              MeasurableSet {x | ({a ∈ K x | ∀ b ∈ K x, ψ a ≤ ψ b} ∩ C).Nonempty}) := by
          intro K ψ hψ hKc hKn hKm
          have hmin : ∀ x, ∃ a ∈ K x, IsMinOn ψ (K x) a := fun x =>
            (hKc x).exists_isMinOn (hKn x) hψ.continuousOn
          choose μ hμK hμmin using hmin
          have hiff0 : ∀ x a, (a ∈ K x ∧ ∀ b ∈ K x, ψ a ≤ ψ b) ↔ (a ∈ K x ∧ ψ a ≤ ψ (μ x)) :=
            fun x a => ⟨fun h => ⟨h.1, h.2 _ (hμK x)⟩,
              fun h => ⟨h.1, fun b hb => h.2.trans (isMinOn_iff.1 (hμmin x) b hb)⟩⟩
          have hset : ∀ x, {a ∈ K x | ∀ b ∈ K x, ψ a ≤ ψ b} = K x ∩ ψ ⁻¹' Set.Iic (ψ (μ x)) := by
            intro x; ext a; exact hiff0 x a
          have hmle : ∀ x (q : ℝ), ψ (μ x) ≤ q ↔ (K x ∩ ψ ⁻¹' Set.Iic q).Nonempty := by
            intro x q
            constructor
            · intro hq; exact ⟨μ x, hμK x, hq⟩
            · rintro ⟨a, ha, haq⟩; exact (isMinOn_iff.1 (hμmin x) a ha).trans haq
          have hmeas : Measurable fun x => ψ (μ x) := by
            apply measurable_of_Iic
            intro q
            have : (fun x => ψ (μ x)) ⁻¹' Set.Iic q = {x | (K x ∩ ψ ⁻¹' Set.Iic q).Nonempty} := by
              ext x; exact hmle x q
            rw [this]; exact hKm _ (isClosed_Iic.preimage hψ)
          refine ⟨fun x => ?_, fun x => ⟨μ x, hμK x, isMinOn_iff.1 (hμmin x)⟩, fun C hC => ?_⟩
          · rw [hset x]; exact (hKc x).inter_right (isClosed_Iic.preimage hψ)
          have hkey : ∀ x, ({a ∈ K x | ∀ b ∈ K x, ψ a ≤ ψ b} ∩ C).Nonempty ↔
              ∀ q : ℚ, ψ (μ x) < q → (K x ∩ (C ∩ ψ ⁻¹' Set.Iic (q : ℝ))).Nonempty := by
            intro x
            rw [hset x]
            constructor
            · rintro ⟨a, ⟨haK, ham⟩, haC⟩ q hq
              exact ⟨a, haK, haC, le_trans ham hq.le⟩
            · intro H
              obtain ⟨q0, hq0⟩ := exists_rat_gt (ψ (μ x))
              have hne : (K x ∩ C).Nonempty := by
                obtain ⟨a, haK, haC, _⟩ := H q0 hq0
                exact ⟨a, haK, haC⟩
              obtain ⟨b, ⟨hbK, hbC⟩, hbmin⟩ :=
                ((hKc x).inter_right hC).exists_isMinOn hne hψ.continuousOn
              by_cases hb : ψ b ≤ ψ (μ x)
              · exact ⟨b, ⟨hbK, hb⟩, hbC⟩
              · rw [not_le] at hb
                obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hb
                obtain ⟨c, hcK, hcC, hcq⟩ := H q hq1
                have := isMinOn_iff.1 hbmin c ⟨hcK, hcC⟩
                have hcq' : ψ c ≤ q := hcq
                exact absurd (lt_of_le_of_lt (this.trans hcq') hq2) (lt_irrefl _)
          have : {x | ({a ∈ K x | ∀ b ∈ K x, ψ a ≤ ψ b} ∩ C).Nonempty} =
              ⋂ q : ℚ, ({x | ψ (μ x) < q}ᶜ ∪ {x | (K x ∩ (C ∩ ψ ⁻¹' Set.Iic (q : ℝ))).Nonempty}) := by
            ext x
            simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff]
            rw [hkey x]
            exact forall_congr' fun q => imp_iff_not_or
          rw [this]
          exact MeasurableSet.iInter fun q =>
            ((measurableSet_lt hmeas measurable_const).compl).union
              (hKm _ (hC.inter (isClosed_Iic.preimage hψ)))
        -- the base level: argmin of `h (x, ·)` on `U x`
        have hmin0 : ∀ x, ∃ a ∈ M.U x, IsMinOn (fun a => h (x, a)) (M.U x) a := fun x =>
          (hsec x _ subset_rfl).exists_isMinOn (M.U_nonempty x) (M.U_compact x)
        choose ν hνU hνmin using hmin0
        have hset0 : ∀ x, {a ∈ M.U x | ∀ b ∈ M.U x, h (x, a) ≤ h (x, b)} =
            M.U x ∩ (fun a => h (x, a)) ⁻¹' Set.Iic (h (x, ν x)) := by
          intro x; ext a
          exact ⟨fun H => ⟨H.1, H.2 _ (hνU x)⟩,
            fun H => ⟨H.1, fun b hb => le_trans H.2 (isMinOn_iff.1 (hνmin x) b hb)⟩⟩
        have hbase : (∀ x, IsCompact {a ∈ M.U x | ∀ b ∈ M.U x, h (x, a) ≤ h (x, b)}) ∧
            (∀ x, ({a ∈ M.U x | ∀ b ∈ M.U x, h (x, a) ≤ h (x, b)}).Nonempty) ∧
            (∀ C : Set A, IsClosed C → MeasurableSet
              {x | ({a ∈ M.U x | ∀ b ∈ M.U x, h (x, a) ≤ h (x, b)} ∩ C).Nonempty}) := by
          refine ⟨fun x => ?_, fun x => ⟨ν x, hνU x, isMinOn_iff.1 (hνmin x)⟩, fun C hC => ?_⟩
          · rw [hset0 x]
            exact (hsec x _ subset_rfl).isCompact_inter_preimage_Iic (M.U_compact x) _
          have hm1 := (hBerge _ (hres h C hC hh)).measurable
          have hm0 := (hBerge _ (hres (fun _ => 0) C hC
            (continuous_const.lowerSemicontinuous.lowerSemicontinuousOn _))).measurable
          have hm := (hBerge h hh).measurable
          have e : {x | ({a ∈ M.U x | ∀ b ∈ M.U x, h (x, a) ≤ h (x, b)} ∩ C).Nonempty} =
              {x | (⨅ a ∈ M.U x, (fun p : S × A => if p.2 ∈ C then (0 : ℝ≥0∞) else ⊤) (x, a)) ≤ 0} ∩
              {x | (⨅ a ∈ M.U x, (fun p : S × A => if p.2 ∈ C then h p else ⊤) (x, a)) ≤
                ⨅ a ∈ M.U x, h (x, a)} := by
            ext x
            simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
            constructor
            · rintro ⟨a, ⟨haU, hamin⟩, haC⟩
              refine ⟨?_, ?_⟩
              · refine le_trans (iInf₂_le a haU) ?_
                simp [haC]
              · refine le_trans (iInf₂_le a haU) ?_
                simp only [haC, if_true]
                exact le_iInf₂ fun b hb => hamin b hb
            · rintro ⟨H0, H1⟩
              have hne : (M.U x ∩ C).Nonempty := by
                by_contra hne
                rw [Set.not_nonempty_iff_eq_empty] at hne
                have : (⨅ a ∈ M.U x, (fun p : S × A => if p.2 ∈ C then (0 : ℝ≥0∞) else ⊤) (x, a)) = ⊤ := by
                  simp only [iInf_eq_top]
                  intro a haU
                  have : a ∉ C := fun haC => (Set.eq_empty_iff_forall_notMem.1 hne a ⟨haU, haC⟩)
                  simp [this]
                rw [this] at H0
                exact absurd H0 (by simp)
              obtain ⟨b, ⟨hbU, hbC⟩, hbmin⟩ :=
                (hsec x _ Set.inter_subset_left).exists_isMinOn hne
                  ((M.U_compact x).inter_right hC)
              refine ⟨b, ⟨hbU, fun c hc => ?_⟩, hbC⟩
              refine le_trans ?_ (le_trans H1 (iInf₂_le c hc))
              refine le_iInf₂ fun a haU => ?_
              by_cases haC : a ∈ C
              · simp only [haC, if_true]
                exact isMinOn_iff.1 hbmin a ⟨haU, haC⟩
              · simp [haC]
          rw [e]
          exact (measurableSet_le hm0 measurable_const).inter (measurableSet_le hm1 hm)
        -- the lexicographic argmin sequence
        obtain ⟨K, hK0, hKs⟩ : ∃ K : ℕ → S → Set A,
            K 0 = (fun x => {a ∈ M.U x | ∀ b ∈ M.U x, h (x, a) ≤ h (x, b)}) ∧
            ∀ n, K (n + 1) = fun x => {a ∈ K n x | ∀ b ∈ K n x, φ n a ≤ φ n b} :=
          ⟨fun n => Nat.rec (motive := fun _ => S → Set A)
            (fun x => {a ∈ M.U x | ∀ b ∈ M.U x, h (x, a) ≤ h (x, b)})
            (fun n Kn x => {a ∈ Kn x | ∀ b ∈ Kn x, φ n a ≤ φ n b}) n, rfl, fun n => rfl⟩
        have hKall : ∀ n, (∀ x, IsCompact (K n x)) ∧ (∀ x, (K n x).Nonempty) ∧
            (∀ C : Set A, IsClosed C → MeasurableSet {x | (K n x ∩ C).Nonempty}) := by
          intro n
          induction n with
          | zero => rw [hK0]; exact hbase
          | succ n ih => rw [hKs n]; exact hstep (K n) (φ n) (hφc n) ih.1 ih.2.1 ih.2.2
        have hsub : ∀ n x, K (n + 1) x ⊆ K n x := by
          intro n x a ha; rw [hKs n] at ha; exact ha.1
        have hsubU : ∀ x, K 0 x ⊆ M.U x := by intro x a ha; rw [hK0] at ha; exact ha.1
        have hinter : ∀ x, (⋂ n, K n x).Nonempty := fun x =>
          IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun n => K n x)
            (fun n => hsub n x) (fun n => (hKall n).2.1 x) ((hKall 0).1 x)
            (fun n => ((hKall n).1 x).isClosed)
        choose f hf using hinter
        have huniq : ∀ x a b, a ∈ ⋂ n, K n x → b ∈ ⋂ n, K n x → a = b := by
          intro x a b ha hb
          rw [Set.mem_iInter] at ha hb
          apply hφsep
          intro n
          have ha' := ha (n + 1)
          have hb' := hb (n + 1)
          rw [hKs n] at ha' hb'
          exact le_antisymm (ha'.2 b hb'.1) (hb'.2 a ha'.1)
        have hfU : ∀ x, f x ∈ M.U x := fun x => hsubU x (Set.mem_iInter.1 (hf x) 0)
        refine ⟨⟨f, ?_, hfU⟩, fun x => ?_⟩
        · apply measurable_of_isClosed
          intro C hC
          have e : f ⁻¹' C = ⋂ n, {x | (K n x ∩ C).Nonempty} := by
            ext x
            simp only [Set.mem_preimage, Set.mem_iInter, Set.mem_setOf_eq]
            constructor
            · intro hx n; exact ⟨f x, Set.mem_iInter.1 (hf x) n, hx⟩
            · intro H
              obtain ⟨b, hb⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
                (fun n => K n x ∩ C) (fun n => Set.inter_subset_inter_left _ (hsub n x)) H
                (((hKall 0).1 x).inter_right hC) (fun n => ((hKall n).1 x).isClosed.inter hC)
              rw [Set.mem_iInter] at hb
              have : b = f x := huniq x b (f x) (Set.mem_iInter.2 fun n => (hb n).1) (hf x)
              rw [← this]; exact (hb 0).2
          rw [e]; exact MeasurableSet.iInter fun n => (hKall n).2.2 C hC
        · have h0 := Set.mem_iInter.1 (hf x) 0
          rw [hK0] at h0
          exact le_antisymm (le_iInf₂ fun b hb => h0.2 b hb) (iInf₂_le _ h0.1)
      -- probabilistic substrate
      have hdisc : ∀ π x, discCost M π β x = ⨆ k, Jk π k x := by
        intro π x
        simp only [hJk]
        unfold discCost
        simp_rw [ENNReal.tsum_eq_iSup_nat]
        refine lintegral_iSup (fun k => ?_) (fun n m hnm ω => ?_)
        · exact Finset.measurable_sum _ (fun t _ => ENNReal.measurable_ofReal.comp
            (measurable_const.mul (M.c_meas.comp (measurable_pi_apply t))))
        · exact Finset.sum_le_sum_of_subset (Finset.range_mono hnm)
      have hLB : ∀ (π : Policy M) (v : ℕ → S → ℝ≥0∞), v 0 = 0 → (∀ m, Measurable (v m)) →
          (∀ t hist, ∀ᵐ a ∂(π.rule t hist), ∀ m, v (m + 1) hist.2 ≤ Tf (v m) (hist.2, a)) →
          ∀ k x, v k x ≤ Jk π k x := by
        intro π v hv0 hv hpol k x
        have hTfm : ∀ m, Measurable (Tf (v m)) := by
          intro m
          have e : Tf (v m) = fun p => ENNReal.ofReal (M.c p) + ENNReal.ofReal β * ∫⁻ y, v m y ∂(M.P p) :=
            funext (hTf _)
          rw [e]
          exact (ENNReal.measurable_ofReal.comp M.c_meas).add
            (measurable_const.mul ((hv m).lintegral_kernel))
        have hv1 : ∀ m, Measurable fun p : S × A => v m p.1 := fun m => (hv m).comp measurable_fst
        have hinit : IsProbabilityMeasure (initMeasure π x) := by
          unfold initMeasure; exact Measure.isProbabilityMeasure_map measurable_prodMk_left.aemeasurable
        have hK1 : ∀ t, IsMarkovKernel (M.P.comap (lastPair (S := S) (A := A) t) (measurable_pi_apply _)) :=
          fun t => Kernel.IsMarkovKernel.comap _ _
        have hK2 : ∀ t, IsMarkovKernel ((π.rule (t + 1)).comap
            (fun p : (Π _ : Finset.Iic t, S × A) × S => (histFin t p.1, p.2))
            (((measurable_histFin t).comp measurable_fst).prodMk measurable_snd)) :=
          fun t => Kernel.IsMarkovKernel.comap _ _
        -- law of the first pair
        have h0 : ∀ g : S × A → ℝ≥0∞, Measurable g →
            ∫⁻ ω, g (ω 0) ∂(pathMeasure M π x) = ∫⁻ p, g p ∂(initMeasure π x) := by
          intro g hg
          have hg0 : Measurable fun ω : ℕ → S × A => g (ω 0) := hg.comp (measurable_pi_apply 0)
          have hin : ∀ y : (Π _ : Finset.Iic 0, S × A), ∫⁻ ω : ℕ → S × A, g (ω 0)
              ∂(Kernel.traj (X := fun _ => S × A) (stepKernel M π) 0 y) = g (y ⟨0, by simp⟩) := by
            intro y
            have h1 := Kernel.traj_map_frestrictLe_of_le (X := fun _ => S × A)
              (κ := stepKernel M π) (le_refl 0)
            have hm : Measurable fun z : (Π i : Finset.Iic 0, S × A) => g (z ⟨0, by simp⟩) :=
              hg.comp (measurable_pi_apply _)
            have h2 : ∫⁻ ω : ℕ → S × A, g (ω 0) ∂(Kernel.traj (X := fun _ => S × A)
                  (stepKernel M π) 0 y) =
                ∫⁻ z : (Π _ : Finset.Iic 0, S × A), g (z ⟨0, by simp⟩) ∂((Kernel.traj
                  (X := fun _ => S × A) (stepKernel M π) 0 y).map (Preorder.frestrictLe 0)) :=
              by rw [lintegral_map hm (Preorder.measurable_frestrictLe 0)]; rfl
            rw [h2]
            rw [← Kernel.map_apply _ (Preorder.measurable_frestrictLe 0), h1,
              Kernel.deterministic_apply, lintegral_dirac' _ hm]
            rfl
          unfold pathMeasure Kernel.trajMeasure
          rw [Measure.lintegral_bind (Kernel.aemeasurable _) hg0.aemeasurable]
          simp_rw [hin]
          rw [lintegral_map (f := fun a : (Π _ : Finset.Iic 0, S × A) => g (a ⟨0, by simp⟩))
            (hg.comp (measurable_pi_apply _)) (MeasurableEquiv.measurable _)]
          rfl
        -- one-step law
        have hstep : ∀ t (g : S × A → ℝ≥0∞), Measurable g →
            ∫⁻ ω, g (ω (t + 1)) ∂(pathMeasure M π x) =
              ∫⁻ ω, ∫⁻ z, g z ∂(stepKernel M π t (Preorder.frestrictLe t ω)) ∂(pathMeasure M π x) := by
          intro t g hg
          have hmap : ∫⁻ ω, g (ω (t+1)) ∂(pathMeasure M π x) =
              ∫⁻ p, g p.2 ∂((pathMeasure M π x).map
                (fun ω => (Preorder.frestrictLe t ω, ω (t + 1)))) :=
            (lintegral_map (hg.comp measurable_snd)
              ((Preorder.measurable_frestrictLe t).prodMk (measurable_pi_apply _))).symm
          rw [hmap, pathMeasure,
            ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
            Measure.lintegral_compProd (f := fun p => g p.2) (hg.comp measurable_snd)]
          rw [lintegral_map (Measurable.lintegral_kernel (κ := stepKernel M π t) hg)
            (Preorder.measurable_frestrictLe t)]
        -- pointwise policy inequality
        have hpt : ∀ t h m, ∫⁻ z, v (m + 1) z.1 ∂(stepKernel M π t h) ≤
            ∫⁻ z, Tf (v m) z ∂(stepKernel M π t h) := by
          intro t h m
          rw [stepKernel, Kernel.lintegral_compProd (f := fun z : S × A => v (m + 1) z.1) _ _ _
            (hv1 _),
            Kernel.lintegral_compProd _ _ _ (hTfm m)]
          refine lintegral_mono fun y => ?_
          simp only [Kernel.comap_apply]
          exact lintegral_mono_ae ((hpol (t + 1) (histFin t h, y)).mono fun a ha => ha m)
        have hmarg : ∀ t h m, ∫⁻ z, v m z.1 ∂(stepKernel M π t h) =
            ∫⁻ y, v m y ∂(M.P (lastPair t h)) := by
          intro t h m
          rw [stepKernel, Kernel.lintegral_compProd (f := fun z : S × A => v m z.1) _ _ _
            (hv1 m)]
          simp only [Kernel.comap_apply, lintegral_const, measure_univ, mul_one]
          rfl
        have hA : ∀ j m, ∫⁻ ω, v (m + 1) (ω j).1 ∂(pathMeasure M π x) ≤
            ∫⁻ ω, Tf (v m) (ω j) ∂(pathMeasure M π x) := by
          intro j m
          cases j with
          | zero =>
            rw [h0 _ (hv1 _), h0 _ (hTfm m), initMeasure,
              lintegral_map (hv1 _) measurable_prodMk_left,
              lintegral_map (hTfm m) measurable_prodMk_left]
            exact lintegral_mono_ae ((hpol 0 (fun j => j.elim0, x)).mono fun a ha => ha m)
          | succ t =>
            rw [hstep t _ (hv1 _), hstep t _ (hTfm m)]
            exact lintegral_mono fun ω => hpt t _ m
        have hcm : ∀ j, Measurable fun ω : ℕ → S × A => ENNReal.ofReal (M.c (ω j)) :=
          fun j => (ENNReal.measurable_ofReal.comp M.c_meas).comp (measurable_pi_apply j)
        have hB' : ∀ j m, ∫⁻ ω, Tf (v m) (ω j) ∂(pathMeasure M π x) =
            ∫⁻ ω, ENNReal.ofReal (M.c (ω j)) ∂(pathMeasure M π x) +
              ENNReal.ofReal β * ∫⁻ ω, v m (ω (j + 1)).1 ∂(pathMeasure M π x) := by
          intro j m
          have hPm : Measurable fun ω : ℕ → S × A => ∫⁻ y, v m y ∂(M.P (ω j)) :=
            ((hv m).lintegral_kernel).comp (measurable_pi_apply j)
          simp_rw [hTf]
          rw [lintegral_add_left (hcm j), lintegral_const_mul _ hPm,
            hstep j _ (hv1 m)]
          simp_rw [hmarg]
          rfl
        have hgm : ∀ t, Measurable fun ω : ℕ → S × A => ENNReal.ofReal (β ^ t * M.c (ω t)) :=
          fun t => ENNReal.measurable_ofReal.comp
            (measurable_const.mul (M.c_meas.comp (measurable_pi_apply t)))
        have hS : ∀ j, ∫⁻ ω, ∑ t ∈ Finset.range (j + 1), ENNReal.ofReal (β ^ t * M.c (ω t))
              ∂(pathMeasure M π x) =
            ∫⁻ ω, ∑ t ∈ Finset.range j, ENNReal.ofReal (β ^ t * M.c (ω t)) ∂(pathMeasure M π x) +
              ENNReal.ofReal (β ^ j) * ∫⁻ ω, ENNReal.ofReal (M.c (ω j)) ∂(pathMeasure M π x) := by
          intro j
          simp_rw [Finset.sum_range_succ]
          rw [lintegral_add_left (Finset.measurable_sum _ fun t _ => hgm t)]
          congr 1
          simp_rw [ENNReal.ofReal_mul (pow_nonneg hβ0.le j)]
          exact lintegral_const_mul _ (hcm j)
        have claim : ∀ j, j ≤ k → v k x ≤
            ∫⁻ ω, ∑ t ∈ Finset.range j, ENNReal.ofReal (β ^ t * M.c (ω t)) ∂(pathMeasure M π x) +
              ENNReal.ofReal (β ^ j) * ∫⁻ ω, v (k - j) (ω j).1 ∂(pathMeasure M π x) := by
          intro j
          induction j with
          | zero =>
            intro _
            rw [h0 _ (hv1 _), initMeasure,
              lintegral_map (hv1 _) measurable_prodMk_left]
            simp
          | succ j ih =>
            intro hj
            obtain ⟨m, hm⟩ : ∃ m, k - j = m + 1 := ⟨k - j - 1, by omega⟩
            have hm' : k - (j + 1) = m := by omega
            have h1 := ih (by omega)
            rw [hm] at h1
            rw [hm', hS j]
            calc v k x ≤ _ := h1
              _ ≤ ∫⁻ ω, ∑ t ∈ Finset.range j, ENNReal.ofReal (β ^ t * M.c (ω t)) ∂(pathMeasure M π x) +
                  ENNReal.ofReal (β ^ j) * (∫⁻ ω, ENNReal.ofReal (M.c (ω j)) ∂(pathMeasure M π x) +
                    ENNReal.ofReal β * ∫⁻ ω, v m (ω (j + 1)).1 ∂(pathMeasure M π x)) := by
                rw [← hB' j m]
                exact add_le_add le_rfl (mul_le_mul' le_rfl (hA j m))
              _ = _ := by
                rw [pow_succ, ENNReal.ofReal_mul (pow_nonneg hβ0.le j)]
                ring
        have hk := claim k le_rfl
        rw [Nat.sub_self, hv0] at hk
        simpa [hJk] using hk
      have hUB : ∀ (f : StationaryPolicy M) (v : S → ℝ≥0∞), Measurable v →
          (∀ x, Tf v (x, f.1 x) ≤ v x) → ∀ k x, Jk f.toPolicy k x ≤ v x := by
        intro f v hv hfv k x
        have hf : Measurable f.1 := f.2.1
        have hinit : IsProbabilityMeasure (initMeasure f.toPolicy x) := by
          unfold initMeasure
          exact Measure.isProbabilityMeasure_map (by fun_prop)
        have hP : IsProbabilityMeasure (pathMeasure M f.toPolicy x) := by
          unfold pathMeasure; infer_instance
        have hA0 : ∀ φ : S × A → ℝ≥0∞, Measurable φ →
            ∫⁻ ω, φ (ω 0) ∂(pathMeasure M f.toPolicy x) = φ (x, f.1 x) := by
          intro φ hφ
          have h1 : (pathMeasure M f.toPolicy x).map (Preorder.frestrictLe (π := fun _ : ℕ => S × A) 0) =
              (initMeasure f.toPolicy x).map
                (MeasurableEquiv.piUnique (fun _ : Finset.Iic (0:ℕ) => S × A)).symm := by
            unfold pathMeasure Kernel.trajMeasure
            rw [Measure.map_comp _ _ (by fun_prop), Kernel.traj_map_frestrictLe, Kernel.partialTraj_self,
              Measure.id_comp]
          have hφ0 : Measurable (fun h : (Finset.Iic (0:ℕ)) → S × A => φ (h ⟨0, Finset.mem_Iic.2 le_rfl⟩)) :=
            hφ.comp (measurable_pi_apply _)
          have h2 : ∫⁻ ω, φ (ω 0) ∂(pathMeasure M f.toPolicy x) =
              ∫⁻ h, φ (h ⟨0, Finset.mem_Iic.2 le_rfl⟩)
                ∂((pathMeasure M f.toPolicy x).map (Preorder.frestrictLe (π := fun _ : ℕ => S × A) 0)) := by
            rw [lintegral_map hφ0 (by fun_prop)]; rfl
          have h3 : ∀ a : S × A, (MeasurableEquiv.piUnique (fun _ : Finset.Iic (0:ℕ) => S × A)).symm a
              ⟨0, Finset.mem_Iic.2 le_rfl⟩ = a := fun a =>
            (MeasurableEquiv.piUnique (fun _ : Finset.Iic (0:ℕ) => S × A)).apply_symm_apply a
          rw [h2, h1, lintegral_map hφ0 (by fun_prop)]
          simp only [h3]
          unfold initMeasure
          rw [lintegral_map hφ (by fun_prop)]
          change ∫⁻ a, _ ∂(Measure.dirac (f.1 x)) = _
          exact lintegral_dirac' _ (hφ.comp measurable_prodMk_left)
        have hA1 : ∀ (t : ℕ) (φ : S × A → ℝ≥0∞), Measurable φ →
            ∫⁻ ω, φ (ω (t+1)) ∂(pathMeasure M f.toPolicy x) =
              ∫⁻ ω, ∫⁻ y, φ (y, f.1 y) ∂(M.P (ω t)) ∂(pathMeasure M f.toPolicy x) := by
          intro t φ hφ
          have h1 : ((pathMeasure M f.toPolicy x).map (Preorder.frestrictLe (π := fun _ : ℕ => S × A) t)
              ⊗ₘ (stepKernel M f.toPolicy t)) =
              (pathMeasure M f.toPolicy x).map
                (fun ω => (Preorder.frestrictLe (π := fun _ : ℕ => S × A) t ω, ω (t+1))) :=
            Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
          have hφ2 : Measurable (fun q : (Finset.Iic t → S × A) × S × A => φ q.2) :=
            hφ.comp measurable_snd
          have h2 : ∫⁻ ω, φ (ω (t+1)) ∂(pathMeasure M f.toPolicy x) = ∫⁻ q, φ q.2
              ∂((pathMeasure M f.toPolicy x).map
                (fun ω => (Preorder.frestrictLe (π := fun _ : ℕ => S × A) t ω, ω (t+1)))) := by
            rw [lintegral_map hφ2 (by fun_prop)]
          rw [h2, ← h1, Measure.lintegral_compProd hφ2, lintegral_map _ (by fun_prop)]
          · refine lintegral_congr (fun ω => ?_)
            have k1 : IsMarkovKernel (M.P.comap (lastPair (S := S) (A := A) t) (measurable_pi_apply _)) :=
              Kernel.IsMarkovKernel.comap _ _
            have k2 : IsMarkovKernel ((f.toPolicy.rule (t + 1)).comap
                (fun p : (Π _ : Finset.Iic t, S × A) × S => (histFin t p.1, p.2))
                (((measurable_histFin t).comp measurable_fst).prodMk measurable_snd)) :=
              Kernel.IsMarkovKernel.comap _ _
            unfold stepKernel
            rw [Kernel.lintegral_compProd _ _ _ hφ]
            refine lintegral_congr (fun y => ?_)
            change ∫⁻ a, φ (y, a) ∂(Measure.dirac (f.1 y)) = _
            exact lintegral_dirac' _ (hφ.comp measurable_prodMk_left)
          · exact hφ2.lintegral_kernel_prod_right'
        have hC : ∀ (t : ℕ) (φ : S × A → ℝ≥0∞), Measurable φ →
            ∫⁻ ω, φ (ω t) ∂(pathMeasure M f.toPolicy x) =
              ∫⁻ ω, φ ((ω t).1, f.1 (ω t).1) ∂(pathMeasure M f.toPolicy x) := by
          intro t φ hφ
          have hφ' : Measurable (fun p : S × A => φ (p.1, f.1 p.1)) :=
            hφ.comp (measurable_fst.prodMk (hf.comp measurable_fst))
          cases t with
          | zero => rw [hA0 φ hφ, hA0 _ hφ']
          | succ t => rw [hA1 t φ hφ, hA1 t _ hφ']
        have hcm : ∀ t, Measurable (fun ω : ℕ → S × A => ENNReal.ofReal (M.c (ω t))) := fun t =>
          ENNReal.measurable_ofReal.comp (M.c_meas.comp (measurable_pi_apply t))
        have hSm : ∀ j, Measurable (fun ω : ℕ → S × A =>
            ∑ t ∈ Finset.range j, ENNReal.ofReal (β ^ t * M.c (ω t))) := fun j =>
          Finset.measurable_sum _ (fun t _ => ENNReal.measurable_ofReal.comp
            (measurable_const.mul (M.c_meas.comp (measurable_pi_apply t))))
        have hvm : ∀ t, Measurable (fun ω : ℕ → S × A => v (ω t).1) := fun t =>
          hv.comp (measurable_fst.comp (measurable_pi_apply t))
        have hTfm : Measurable (Tf v) := by
          have : Tf v = fun p => ENNReal.ofReal (M.c p) + ENNReal.ofReal β * ∫⁻ y, v y ∂(M.P p) :=
            funext (hTf v)
          rw [this]
          exact (ENNReal.measurable_ofReal.comp M.c_meas).add (measurable_const.mul hv.lintegral_kernel)
        have hG : ∀ j, ∫⁻ ω, (∑ t ∈ Finset.range j, ENNReal.ofReal (β ^ t * M.c (ω t))) +
            ENNReal.ofReal (β ^ j) * v (ω j).1 ∂(pathMeasure M f.toPolicy x) ≤ v x := by
          intro j
          induction j with
          | zero =>
            simp only [Finset.range_zero, Finset.sum_empty, pow_zero, ENNReal.ofReal_one, one_mul,
              zero_add]
            rw [hA0 (fun p => v p.1) (hv.comp measurable_fst)]
          | succ j ih =>
            refine le_trans ?_ ih
            have hpt : ∀ ω : ℕ → S × A, (∑ t ∈ Finset.range (j+1), ENNReal.ofReal (β ^ t * M.c (ω t))) +
                ENNReal.ofReal (β ^ (j+1)) * v (ω (j+1)).1 =
                (∑ t ∈ Finset.range j, ENNReal.ofReal (β ^ t * M.c (ω t))) +
                ENNReal.ofReal (β ^ j) * (ENNReal.ofReal (M.c (ω j)) +
                  ENNReal.ofReal β * v (ω (j+1)).1) := by
              intro ω
              rw [Finset.sum_range_succ, ENNReal.ofReal_mul (pow_nonneg hβ0.le j), pow_succ,
                ENNReal.ofReal_mul (pow_nonneg hβ0.le j)]
              ring
            have hm2 : Measurable (fun ω : ℕ → S × A => ENNReal.ofReal (M.c (ω j)) +
                ENNReal.ofReal β * v (ω (j+1)).1) := (hcm j).add (measurable_const.mul (hvm (j+1)))
            rw [lintegral_congr hpt, lintegral_add_left (hSm j), lintegral_const_mul _ hm2,
              lintegral_add_left (hcm j),
              lintegral_const_mul _ (hvm (j+1)), hA1 j (fun p => v p.1) (hv.comp measurable_fst),
              lintegral_add_left (hSm j), lintegral_const_mul _ (hvm j)]
            gcongr
            have hT : ∫⁻ ω, Tf v (ω j) ∂(pathMeasure M f.toPolicy x) =
                ∫⁻ ω, ENNReal.ofReal (M.c (ω j)) ∂(pathMeasure M f.toPolicy x) +
                  ENNReal.ofReal β * ∫⁻ ω, ∫⁻ y, v y ∂(M.P (ω j)) ∂(pathMeasure M f.toPolicy x) := by
              simp only [hTf]
              have hm3 : Measurable (fun ω : ℕ → S × A => ∫⁻ y, v y ∂(M.P (ω j))) :=
                hv.lintegral_kernel.comp (measurable_pi_apply j)
              rw [lintegral_add_left (hcm j), lintegral_const_mul _ hm3]
            rw [← hT, hC j _ hTfm]
            exact lintegral_mono (fun ω => hfv _)
        rw [hJk]
        refine le_trans (lintegral_mono (fun ω => le_self_add)) (hG k)
      ------------------------------------------------------------------
      have hTfmono : ∀ v v' : S → ℝ≥0∞, v ≤ v' → ∀ p, Tf v p ≤ Tf v' p := by
        intro v v' h p
        rw [hTf, hTf]
        gcongr
        exact h _
      have hBmono : ∀ v v' : S → ℝ≥0∞, v ≤ v' → ∀ x, B v x ≤ B v' x := by
        intro v v' h x
        rw [hB, hB]
        exact iInf₂_mono fun a _ => hTfmono v v' h _
      have hVmono : Monotone V := by
        refine monotone_nat_of_le_succ fun k => ?_
        induction k with
        | zero => rw [hV0]; exact fun _ => zero_le
        | succ k ih =>
          have := hBmono _ _ ih
          rw [← hVs, ← hVs] at this
          exact this
      have hVeq : ∀ k, V (k + 1) = fun x => ⨅ a ∈ M.U x, Tf (V k) (x, a) := by
        intro k; funext x; rw [hVs, hB]
      have hVlsc : ∀ k, LowerSemicontinuous (V k) := by
        intro k
        induction k with
        | zero => rw [hV0]; exact lowerSemicontinuous_const
        | succ k ih => rw [hVeq]; exact hBerge _ (hL1 _ ih)
      have hVmeas : ∀ k, Measurable (V k) := fun k => (hVlsc k).measurable
      have hWfun : W = fun x => ⨆ k, V k x := funext hW
      have hWlsc : LowerSemicontinuous W := by
        rw [hWfun]; exact lowerSemicontinuous_iSup fun k => hVlsc k
      have hWmeas : Measurable W := hWlsc.measurable
      have hTfsup : ∀ u : ℕ → S → ℝ≥0∞, (∀ m, Measurable (u m)) → Monotone u →
          ∀ p, Tf (fun y => ⨆ m, u m y) p = ⨆ m, Tf (u m) p := by
        intro u hu hmono p
        simp only [hTf]
        rw [lintegral_iSup hu hmono, ENNReal.mul_iSup, ENNReal.add_iSup]
      have hlscx : ∀ (g : S × A → ℝ≥0∞), LowerSemicontinuousOn g (graphK M) → ∀ x,
          LowerSemicontinuousOn (fun a => g (x, a)) (M.U x) := by
        intro g hg x a ha y hy
        have h1 := hg (x, a) ha y hy
        have h2 : Tendsto (fun a' : A => (x, a')) (𝓝[M.U x] a) (𝓝[graphK M] (x, a)) :=
          ((Continuous.prodMk_right x).continuousWithinAt).tendsto_nhdsWithin
            (fun a' ha' => ha')
        exact h2.eventually h1
      have hBW : ∀ x, B W x = W x := by
        intro x
        apply le_antisymm
        · -- compactness
          have hmin : ∀ k, ∃ a ∈ M.U x, V (k + 1) x = Tf (V k) (x, a) := by
            intro k
            obtain ⟨a, ha, hmin⟩ := (hlscx _ (hL1 _ (hVlsc k)) x).exists_isMinOn
              (M.U_nonempty x) (M.U_compact x)
            refine ⟨a, ha, le_antisymm ?_ ?_⟩
            · rw [hVs, hB]; exact iInf₂_le a ha
            · rw [hVs, hB]; exact le_iInf₂ fun a' ha' => hmin ha'
          choose a ha haeq using hmin
          obtain ⟨a0, ha0, φ, hφ, hlim⟩ := (M.U_compact x).tendsto_subseq ha
          have hle : ∀ m, Tf (V m) (x, a0) ≤ W x := by
            intro m
            by_contra hcon
            push Not at hcon
            have hev := (hlscx _ (hL1 _ (hVlsc m)) x) a0 ha0 (W x) hcon
            have hlim' : Tendsto (a ∘ φ) atTop (𝓝[M.U x] a0) :=
              tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => ha (φ n)⟩
            have hev2 := hlim'.eventually hev
            have hev3 : ∀ᶠ n in atTop, m ≤ φ n := hφ.tendsto_atTop.eventually (eventually_ge_atTop m)
            obtain ⟨n, hn1, hn2⟩ := (hev2.and hev3).exists
            have : Tf (V m) (x, a (φ n)) ≤ W x := by
              calc Tf (V m) (x, a (φ n)) ≤ Tf (V (φ n)) (x, a (φ n)) :=
                    hTfmono _ _ (hVmono hn2) _
                _ = V (φ n + 1) x := (haeq _).symm
                _ ≤ W x := by rw [hW]; exact le_iSup (fun k => V k x) _
            exact absurd this (not_le.2 hn1)
          calc B W x ≤ Tf W (x, a0) := by rw [hB]; exact iInf₂_le a0 ha0
            _ = ⨆ m, Tf (V m) (x, a0) := by rw [hWfun]; exact hTfsup V hVmeas hVmono _
            _ ≤ W x := iSup_le hle
        · rw [hW]
          refine iSup_le fun k => ?_
          cases k with
          | zero => rw [hV0]; exact zero_le
          | succ k =>
            rw [hVs]
            exact hBmono _ _ (fun y => by rw [hW]; exact le_iSup (fun k => V k y) k) x
      have hadm : ∀ (π : Policy M) t hist, ∀ᵐ a ∂(π.rule t hist), a ∈ M.U hist.2 := by
        intro π t hist
        rw [ae_iff]
        exact π.adm t hist
      have hWle : ∀ (π : Policy M) x, W x ≤ discCost M π β x := by
        intro π x
        rw [hdisc, hW]
        refine iSup_le fun k => le_iSup_of_le k ?_
        refine hLB π V hV0 hVmeas (fun t hist => ?_) k x
        filter_upwards [hadm π t hist] with a ha m
        rw [hVs, hB]
        exact iInf₂_le a ha
      obtain ⟨fopt, hfopt⟩ := hsel (Tf W) (hL1 W hWlsc)
      have hfoptW : ∀ x, Tf W (x, fopt.1 x) = W x := by
        intro x; rw [hfopt, ← hB, hBW]
      have hJf_le : ∀ (f : StationaryPolicy M) (v : S → ℝ≥0∞), Measurable v →
          (∀ x, Tf v (x, f.1 x) ≤ v x) → ∀ x, discCost M f.toPolicy β x ≤ v x := by
        intro f v hv h x
        rw [hdisc]
        exact iSup_le fun k => hUB f v hv h k x
      have hJstar : ∀ x, discValue M β x = W x := by
        intro x
        apply le_antisymm
        · exact (iInf_le _ fopt.toPolicy).trans
            (hJf_le fopt W hWmeas (fun y => (hfoptW y).le) x)
        · exact le_iInf fun π => hWle π x
      have hJfun : discValue M β = W := funext hJstar
      -- policy evaluation for stationary policies
      have hJf : ∀ f : StationaryPolicy M, ∀ x,
          Tf (fun y => discCost M f.toPolicy β y) (x, f.1 x) = discCost M f.toPolicy β x := by
        intro f
        obtain ⟨u, hu0, hus⟩ : ∃ u : ℕ → S → ℝ≥0∞, u 0 = 0 ∧ ∀ m x, u (m + 1) x = Tf (u m) (x, f.1 x) :=
          ⟨fun m => (fun v x => Tf v (x, f.1 x))^[m] 0, rfl,
            fun m x => congrFun (Function.iterate_succ_apply' _ m 0) x⟩
        have hfm : Measurable fun x => (x, f.1 x) := measurable_id.prodMk f.2.1
        have humeas : ∀ m, Measurable (u m) := by
          intro m
          induction m with
          | zero => rw [hu0]; exact measurable_const
          | succ m ih =>
            have : u (m + 1) = fun x => ENNReal.ofReal (M.c (x, f.1 x)) +
                ENNReal.ofReal β * ∫⁻ y, u m y ∂(M.P (x, f.1 x)) := by
              funext x; rw [hus, hTf]
            rw [this]
            exact ((M.c_meas.comp hfm).ennreal_ofReal).add
              (((ih.lintegral_kernel (κ := M.P)).comp hfm).const_mul _)
        have humono : Monotone u := by
          refine monotone_nat_of_le_succ fun m => ?_
          induction m with
          | zero => rw [hu0]; exact fun _ => zero_le
          | succ m ih => intro x; rw [hus (m + 1), hus m]; exact hTfmono _ _ ih _
        have hule : ∀ m x, u m x ≤ Jk f.toPolicy m x := by
          refine hLB f.toPolicy u hu0 humeas (fun t hist => ?_)
          have : f.toPolicy.rule t hist = Measure.dirac (f.1 hist.2) := by
            simp [StationaryPolicy.toPolicy, Kernel.deterministic_apply]
          rw [this, ae_dirac_eq]
          exact Filter.eventually_pure.2 fun m => (hus m hist.2).le
        have hUfix : ∀ x, Tf (fun y => ⨆ m, u m y) (x, f.1 x) = ⨆ m, u m x := by
          intro x
          rw [hTfsup u humeas humono]
          apply le_antisymm
          · exact iSup_le fun m => by rw [← hus]; exact le_iSup (fun m => u m x) (m + 1)
          · refine iSup_le fun m => ?_
            cases m with
            | zero => rw [hu0]; exact zero_le
            | succ m => rw [hus]; exact le_iSup (fun m => Tf (u m) (x, f.1 x)) m
        have heq : (fun y => discCost M f.toPolicy β y) = fun y => ⨆ m, u m y := by
          funext y
          apply le_antisymm
          · exact hJf_le f _ (Measurable.iSup humeas) (fun x => (hUfix x).le) y
          · rw [hdisc]; exact iSup_mono fun m => hule m y
        intro x
        simp only [heq]
        exact hUfix x
      ------------------------------------------------------------------
      -- EReal conversions
      have hcoeInf : ∀ (s : Set A) (g : A → ℝ≥0∞),
          ((⨅ a ∈ s, g a : ℝ≥0∞) : EReal) = ⨅ a ∈ s, (g a : EReal) := by
        intro s g
        apply le_antisymm
        · exact le_iInf₂ fun a ha => EReal.coe_ennreal_le_coe_ennreal_iff.2 (iInf₂_le a ha)
        · set m := ⨅ a ∈ s, (g a : EReal) with hm
          have hm0 : 0 ≤ m := le_iInf₂ fun a _ => EReal.coe_ennreal_nonneg _
          rw [← EReal.coe_toENNReal hm0]
          refine EReal.coe_ennreal_le_coe_ennreal_iff.2 (le_iInf₂ fun a ha => ?_)
          have : m ≤ (g a : EReal) := iInf₂_le a ha
          simpa using EReal.toENNReal_le_toENNReal this
      have hext : ∀ (μ : Measure S) (v : S → ℝ≥0∞),
          extIntegral μ (fun y => (v y : EReal)) = ((∫⁻ y, v y ∂μ : ℝ≥0∞) : EReal) := by
        intro μ v
        unfold extIntegral
        have : ∀ y, (-(v y : EReal)).toENNReal = 0 := fun y =>
          EReal.toENNReal_of_nonpos (by simpa using EReal.coe_ennreal_nonneg (v y))
        simp only [EReal.toENNReal_coe, this, lintegral_zero, EReal.coe_ennreal_zero, sub_zero]
      have hterm : ∀ (v : S → ℝ≥0∞) x a, a ∈ M.U x →
          (M.c (x, a) : EReal) + (β : EReal) * extIntegral (M.P (x, a)) (fun y => (v y : EReal)) =
            (Tf v (x, a) : EReal) := by
        intro v x a ha
        rw [hext, hTf, EReal.coe_ennreal_add, EReal.coe_ennreal_mul, EReal.coe_ennreal_ofReal,
          EReal.coe_ennreal_ofReal, max_eq_left (M.c_nonneg x a ha), max_eq_left hβ0.le]
      have hBell : ∀ (v : S → ℝ≥0∞) x,
          discBellman M β (fun y => (v y : EReal)) x = (B v x : EReal) := by
        intro v x
        unfold discBellman
        rw [hB, hcoeInf]
        exact iInf_congr fun a => iInf_congr fun ha => hterm v x a ha
      ------------------------------------------------------------------
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro x
        rw [hJfun, hBell, hBW]
      · intro f
        rw [hJfun]
        constructor
        · intro hopt x
          have hJW : (fun y => discCost M f.toPolicy β y) = W := by
            funext y; rw [hopt y, hJstar]
          rw [hterm W x _ (f.2.2 x), hBell, hBW, ← hJW, hJf f x]
        · intro h x
          have h' : ∀ x, Tf W (x, f.1 x) = W x := by
            intro x
            have := h x
            rw [hterm W x _ (f.2.2 x), hBell, hBW] at this
            exact_mod_cast this
          apply le_antisymm
          · rw [hJstar]; exact hJf_le f W hWmeas (fun y => (h' y).le) x
          · exact iInf_le _ _
      · refine ⟨fopt, fun x => le_antisymm ?_ (iInf_le _ _)⟩
        rw [hJstar]; exact hJf_le fopt W hWmeas (fun y => (hfoptW y).le) x
      · intro g _ hgb x0
        obtain ⟨C, hC⟩ := hgb
        have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC x0)
        have hextmono : ∀ (μ : Measure S) (u u' : S → EReal), (∀ y, u y ≤ u' y) →
            extIntegral μ u ≤ extIntegral μ u' := by
          intro μ u u' h
          unfold extIntegral
          exact EReal.sub_le_sub (EReal.coe_ennreal_le_coe_ennreal_iff.2
              (lintegral_mono fun y => EReal.toENNReal_le_toENNReal (h y)))
            (EReal.coe_ennreal_le_coe_ennreal_iff.2
              (lintegral_mono fun y => EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 (h y))))
        have hextup : ∀ (μ : Measure S), IsProbabilityMeasure μ → ∀ (v : S → ℝ≥0∞) (s : ℝ), 0 ≤ s →
            extIntegral μ (fun y => (v y : EReal) + s) = ((∫⁻ y, v y ∂μ : ℝ≥0∞) : EReal) + s := by
          intro μ _ v s hs
          have : (fun y => (v y : EReal) + s) = fun y => ((v y + ENNReal.ofReal s : ℝ≥0∞) : EReal) := by
            funext y; rw [EReal.coe_ennreal_add, EReal.coe_ennreal_ofReal, max_eq_left hs]
          rw [this, hext, lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
            EReal.coe_ennreal_add, EReal.coe_ennreal_ofReal, max_eq_left hs]
        have hextdown : ∀ (μ : Measure S), IsProbabilityMeasure μ → ∀ (v : S → ℝ≥0∞) (s : ℝ), 0 ≤ s →
            ((∫⁻ y, v y ∂μ : ℝ≥0∞) : EReal) - s ≤ extIntegral μ (fun y => (v y : EReal) - s) := by
          intro μ _ v s hs
          set c := ENNReal.ofReal s with hcdef
          have hcs : (c : EReal) = s := by rw [hcdef, EReal.coe_ennreal_ofReal, max_eq_left hs]
          have h1 : ∀ y, ((v y : EReal) - s).toENNReal = v y - c := by
            intro y
            rw [← hcs, EReal.toENNReal_sub (EReal.coe_ennreal_nonneg _), EReal.toENNReal_coe,
              EReal.toENNReal_coe]
          have h2 : ∀ y, (-((v y : EReal) - s)).toENNReal = c - v y := by
            intro y
            rw [EReal.neg_sub (Or.inl (EReal.coe_ennreal_ne_bot _)) (Or.inr (EReal.coe_ne_top s)),
              add_comm, ← sub_eq_add_neg, ← hcs, EReal.toENNReal_sub (EReal.coe_ennreal_nonneg _),
              EReal.toENNReal_coe, EReal.toENNReal_coe]
          unfold extIntegral
          simp only [h1, h2]
          have hN : ∫⁻ y, c - v y ∂μ ≤ c := by
            calc ∫⁻ y, c - v y ∂μ ≤ ∫⁻ _y, c ∂μ := lintegral_mono fun y => tsub_le_self
              _ = c := by rw [lintegral_const, measure_univ, mul_one]
          have hkey : ∫⁻ y, v y ∂μ + ∫⁻ y, c - v y ∂μ ≤ ∫⁻ y, v y - c ∂μ + c := by
            calc ∫⁻ y, v y ∂μ + ∫⁻ y, c - v y ∂μ ≤ ∫⁻ y, (v y + (c - v y)) ∂μ := le_lintegral_add _ _
              _ = ∫⁻ y, ((v y - c) + c) ∂μ := by
                  congr 1; funext y; rw [add_tsub_eq_max, tsub_add_eq_max, max_comm]
              _ = ∫⁻ y, v y - c ∂μ + c := by
                  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
          have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
          have hNt : ∫⁻ y, c - v y ∂μ ≠ ⊤ := ne_top_of_le_ne_top hct hN
          rw [← hcs]
          rcases eq_or_ne (∫⁻ y, v y - c ∂μ) ⊤ with hA | hA
          · rw [hA, ← EReal.coe_ennreal_toReal hNt]
            simp
          · have hI : ∫⁻ y, v y ∂μ ≠ ⊤ := by
              intro hI
              rw [hI, top_add] at hkey
              exact (ENNReal.add_ne_top.2 ⟨hA, hct⟩) (top_le_iff.1 hkey)
            rw [← EReal.coe_ennreal_toReal hNt, ← EReal.coe_ennreal_toReal hA,
              ← EReal.coe_ennreal_toReal hI, ← EReal.coe_ennreal_toReal hct, ← EReal.coe_sub,
              ← EReal.coe_sub, EReal.coe_le_coe_iff]
            have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hA, hct⟩) hkey
            rw [ENNReal.toReal_add hI hNt, ENNReal.toReal_add hA hct] at this
            linarith
        -- one Bellman step
        have hTstep : ∀ (v : S → ℝ≥0∞), LowerSemicontinuous v → ∀ (u : S → EReal) (s : ℝ), 0 ≤ s →
            (∀ y, (v y : EReal) - s ≤ u y) → (∀ y, u y ≤ (v y : EReal) + s) → ∀ x,
            (B v x : EReal) - ((β * s : ℝ) : EReal) ≤ discBellman M β u x ∧
              discBellman M β u x ≤ (B v x : EReal) + ((β * s : ℝ) : EReal) := by
          intro v hv u s hs hlo hhi x
          have hact : ∀ a ∈ M.U x,
              (Tf v (x, a) : EReal) - ((β * s : ℝ) : EReal) ≤
                  (M.c (x, a) : EReal) + (β : EReal) * extIntegral (M.P (x, a)) u ∧
              (M.c (x, a) : EReal) + (β : EReal) * extIntegral (M.P (x, a)) u ≤
                  (Tf v (x, a) : EReal) + ((β * s : ℝ) : EReal) := by
            intro a ha
            set E := extIntegral (M.P (x, a)) u with hEdef
            have hEl : ((∫⁻ y, v y ∂(M.P (x, a)) : ℝ≥0∞) : EReal) - s ≤ E :=
              (hextdown _ inferInstance v s hs).trans (hextmono _ _ _ hlo)
            have hEu : E ≤ ((∫⁻ y, v y ∂(M.P (x, a)) : ℝ≥0∞) : EReal) + s :=
              (hextmono _ _ _ hhi).trans (hextup _ inferInstance v s hs).le
            rw [← hterm v x a ha, hext]
            set I := ∫⁻ y, v y ∂(M.P (x, a)) with hIdef
            have hc0 := M.c_nonneg x a ha
            rcases eq_or_ne I ⊤ with hIt | hIt
            · rw [hIt] at hEl
              have hE : E = ⊤ := by
                have : ((⊤ : ℝ≥0∞) : EReal) - s = ⊤ := by simp
                rw [this] at hEl; exact top_le_iff.1 hEl
              rw [hE, hIt]
              have hβE : (β : EReal) * ⊤ = ⊤ := EReal.coe_mul_top_of_pos hβ0
              simp [hβE]
              rw [← EReal.coe_mul, EReal.top_add_coe]
            · have hEt : E ≠ ⊤ := by
                intro h; rw [h, ← EReal.coe_ennreal_toReal hIt] at hEu
                exact absurd hEu (by rw [← EReal.coe_add]; exact not_le.2 (EReal.coe_lt_top _))
              have hEb : E ≠ ⊥ := by
                intro h; rw [h, ← EReal.coe_ennreal_toReal hIt, ← EReal.coe_sub] at hEl
                exact absurd hEl (not_le.2 (EReal.bot_lt_coe _))
              rw [← EReal.coe_toReal hEt hEb] at hEl hEu ⊢
              rw [← EReal.coe_ennreal_toReal hIt] at hEl hEu ⊢
              rw [← EReal.coe_sub, EReal.coe_le_coe_iff] at hEl
              rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hEu
              rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_sub,
                ← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
              constructor
              · nlinarith
              · nlinarith
          constructor
          · unfold discBellman
            refine le_iInf₂ fun a ha => le_trans ?_ (hact a ha).1
            refine EReal.sub_le_sub ?_ le_rfl
            rw [hB]
            exact EReal.coe_ennreal_le_coe_ennreal_iff.2 (iInf₂_le a ha)
          · obtain ⟨a, ha, hmin⟩ := (hlscx _ (hL1 _ hv) x).exists_isMinOn
              (M.U_nonempty x) (M.U_compact x)
            have hBa : B v x = Tf v (x, a) := by
              rw [hB]
              exact le_antisymm (iInf₂_le a ha) (le_iInf₂ fun a' ha' => hmin ha')
            unfold discBellman
            rw [hBa]
            exact (iInf₂_le a ha).trans (hact a ha).2
        have hbounds : ∀ k y,
            (V k y : EReal) - ((β ^ k * C : ℝ) : EReal) ≤ (discBellman M β)^[k] (fun y => (g y : EReal)) y ∧
            (discBellman M β)^[k] (fun y => (g y : EReal)) y ≤ (V k y : EReal) + ((β ^ k * C : ℝ) : EReal) := by
          intro k
          induction k with
          | zero =>
            intro y
            have := abs_le.1 (hC y)
            simp only [hV0, Pi.zero_apply, pow_zero, one_mul, Function.iterate_zero, id,
              EReal.coe_ennreal_zero, zero_sub, zero_add]
            constructor
            · rw [← EReal.coe_neg, EReal.coe_le_coe_iff]; linarith
            · rw [EReal.coe_le_coe_iff]; linarith
          | succ k ih =>
            intro y
            rw [Function.iterate_succ_apply', hVs]
            have := hTstep (V k) (hVlsc k) _ (β ^ k * C) (by positivity) (fun y => (ih y).1)
              (fun y => (ih y).2) y
            have he : β * (β ^ k * C) = β ^ (k + 1) * C := by ring
            rw [he] at this
            exact this
        have hVt : Tendsto (fun k => (V k x0 : EReal)) atTop (𝓝 (W x0 : EReal)) := by
          have : Tendsto (fun k => V k x0) atTop (𝓝 (W x0)) := by
            rw [hW]; exact tendsto_atTop_iSup fun i j hij => hVmono hij x0
          exact (continuous_coe_ennreal_ereal.tendsto _).comp this
        have hr : Tendsto (fun k : ℕ => ((β ^ k * C : ℝ) : EReal)) atTop (𝓝 ((0 : ℝ) : EReal)) := by
          have : Tendsto (fun k : ℕ => β ^ k * C) atTop (𝓝 0) := by
            simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).mul_const C
          exact (continuous_coe_real_ereal.tendsto _).comp this
        have hrn : Tendsto (fun k : ℕ => ((-(β ^ k * C) : ℝ) : EReal)) atTop (𝓝 ((0 : ℝ) : EReal)) := by
          have : Tendsto (fun k : ℕ => -(β ^ k * C)) atTop (𝓝 0) := by
            simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).mul_const C).neg
          exact (continuous_coe_real_ereal.tendsto _).comp this
        have hadd : ∀ (r : ℕ → ℝ), Tendsto (fun k : ℕ => ((r k : ℝ) : EReal)) atTop (𝓝 ((0 : ℝ) : EReal)) →
            Tendsto (fun k => (V k x0 : EReal) + ((r k : ℝ) : EReal)) atTop (𝓝 (W x0 : EReal)) := by
          intro r hr'
          have hc := (EReal.continuousAt_add (p := ((W x0 : EReal), ((0 : ℝ) : EReal)))
            (Or.inr (EReal.coe_ne_bot 0)) (Or.inr (EReal.coe_ne_top 0))).tendsto.comp
              (hVt.prodMk_nhds hr')
          have h0 : ((W x0 : EReal) + ((0 : ℝ) : EReal)) = W x0 := by simp
          rw [h0] at hc
          exact hc
        rw [hJstar]
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le (hadd _ hrn) (hadd _ hr)
          (fun k => ?_) (fun k => (hbounds k x0).2)
        have := (hbounds k x0).1
        simpa [sub_eq_add_neg] using this
      · exact ⟨fun x => zero_le, hJfun ▸ hWlsc⟩
