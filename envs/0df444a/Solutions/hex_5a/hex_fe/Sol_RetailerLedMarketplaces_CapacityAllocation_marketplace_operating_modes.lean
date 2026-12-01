-- Prove2me | solution 1 for RetailerLedMarketplaces.CapacityAllocation.marketplace_operating_modes
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:27:35.666934+00:00
-- url     : https://prove2.me/submissions/b6b441df-54dc-4fdd-bdbc-e8ff600b32d2

import Theorems.hex_86.hex_e2.Thm_RetailerLedMarketplaces_CapacityAllocation_pricing_continuation
import Theorems.hex_29.hex_d4.Thm_RetailerLedMarketplaces_CapacityAllocation_seller_entry
import Theorems.hex_68.hex_ec.Thm_RetailerLedMarketplaces_CapacityAllocation_marginal_profit
import Theorems.hex_01.hex_a5.Thm_RetailerLedMarketplaces_CapacityAllocation_crossover
import Theorems.hex_df.hex_a6.Thm_RetailerLedMarketplaces_CapacityAllocation_cdf_quantile
import Theorems.hex_bb.hex_83.Thm_RetailerLedMarketplaces_CapacityAllocation_profit_decomposition
import Theorems.hex_cc.hex_92.Thm_RetailerLedMarketplaces_CapacityAllocation_mode_two_thresholds
import Theorems.hex_5b.hex_0e.Thm_RetailerLedMarketplaces_CapacityAllocation_optimal_response_equilibrium
import Theorems.hex_73.hex_59.Thm_Bathtub_setLIntegral_le_of_level

open MeasureTheory Set RetailerMarketplace.Entry Filter
noncomputable section

open RetailerLedMarketplaces.CapacityAllocation in
theorem solution (p : Parameters) (hsteer : 1 / 2 ≤ p.lam)
    (d : ProductLaw p.c) :
    ∃ kb : ℝ, kb ∈ Icc 0 1 ∧ kb = capacityThreshold p d ∧
      (p.f < 1 → kb = 1 - cdf d (crossoverReal p)) ∧
      (p.f = 0 → kb = 1) ∧ (p.f = 1 → kb = 0) ∧
      ∀ k ∈ Icc (0 : ℝ) 1, ∃ a : Set ℝ,
        IsEquilibrium p d k (sellerEntry p) a ∧
        RetailerOptimal p d k (sellerEntry p) a ∧
        d.measure a = ENNReal.ofReal k ∧
        (∀ v ∈ Ici p.c, PricingReport p v) ∧
        d.measure (upperTail p (capacityQuantile p d k)) = ENNReal.ofReal k ∧
        (k = 0 → a = ∅ ∧ capacityQuantile p d k = ⊤) ∧
        (k = 1 → capacityQuantile p d k = (p.c : EReal)) ∧
        (0 < k → ∃ q : ℝ, capacityQuantile p d k = (q : EReal) ∧
          p.c ≤ q ∧ cdf d q = 1 - k) ∧
        (p.f < 1 → sellerEntry p = Ici (sellerThresholdReal p) ∧
          (k ≤ kb → a = upperTail p (modeOneCutoff p d k) ∧
            (sellerThresholdReal p : EReal) ≤ modeOneCutoff p d k ∧
            SameProducts p d a (upperTail p (capacityQuantile p d k)) ∧
            ∀ v ∈ Ici p.c, configuration (sellerEntry p) a v =
              if v < sellerThresholdReal p then .empty
              else if (v : EReal) < modeOneCutoff p d k then .sbt else .sbmt) ∧
          (kb < k → ∃ l h : ℝ, ThresholdSystem p d k l h ∧
            a = modeTwoAssortment p l h ∧
            (k = 1 → l = p.c ∧ h = sellerThresholdReal p) ∧
            ∀ v ∈ Ici p.c, configuration (sellerEntry p) a v =
              if v < l then .empty else if v < sellerThresholdReal p then .sbm
              else if v < h then .sbt else .sbmt)) ∧
        (p.f = 1 → sellerEntry p = ∅ ∧ sellerThreshold p = ⊤ ∧
          a = upperTail p (capacityQuantile p d k) ∧
          (∃ vL vH : EReal, vL = capacityQuantile p d k ∧ vH = ⊤ ∧
            a = upperTail p vL ∧ upperTail p vH = ∅) ∧
          ∀ v ∈ Ici p.c, configuration (sellerEntry p) a v =
            if capacityQuantile p d k ≤ (v : EReal) then .sbm else .empty) := by
  classical
  haveI := d.probability
  have f0 : 0 ≤ p.f := p.fee_range.1
  have f1 : p.f ≤ 1 := p.fee_range.2
  have hrep := RetailerLedMarketplaces.CapacityAllocation.pricing_continuation p
  have hse := RetailerLedMarketplaces.CapacityAllocation.seller_entry p
  obtain ⟨hsing, hcont, hGmono, hGbnd, hGbelow, hIci, hIco, hq⟩ :=
    RetailerLedMarketplaces.CapacityAllocation.cdf_quantile p d
  have hEq := (RetailerLedMarketplaces.CapacityAllocation.optimal_response_equilibrium p hsteer
    d)
  obtain ⟨-, -, hdec⟩ := RetailerLedMarketplaces.CapacityAllocation.profit_decomposition p
    hsteer d (sellerEntry p) hse.1 hse.2.1
  -- a sufficient condition for retailer optimality
  have hRO : ∀ k : ℝ, ∀ a : Set ℝ, MeasurableSet a → a ⊆ Ici p.c →
      d.measure a ≤ ENNReal.ofReal k →
      (∀ b : Set ℝ, MeasurableSet b → b ⊆ Ici p.c → d.measure b ≤ ENNReal.ofReal k →
        ∫⁻ v in b, ENNReal.ofReal
            (if v ∈ sellerEntry p then entryGain p v else piSBM p.c v) ∂d.measure ≤
          ∫⁻ v in a, ENNReal.ofReal
            (if v ∈ sellerEntry p then entryGain p v else piSBM p.c v) ∂d.measure) →
      RetailerOptimal p d k (sellerEntry p) a := by
    intro k a ha hac hak hbt
    obtain ⟨hm, hnn, hda⟩ := hdec a ha hac
    refine ⟨⟨ha, hac, hak⟩, hm, hnn, fun b hb => ?_⟩
    obtain ⟨hbm, hbc, hbk⟩ := hb
    rw [(hdec b hbm hbc).2.2, hda]
    exact add_le_add le_rfl (hbt b hbm hbc hbk)
  -- the empty assortment is optimal at zero capacity
  have hzero_cap : ∀ b : Set ℝ, d.measure b ≤ ENNReal.ofReal 0 →
      ∀ g : ℝ → ENNReal, ∫⁻ v in b, g v ∂d.measure ≤ ∫⁻ v in (∅ : Set ℝ), g v ∂d.measure := by
    intro b hb g
    rw [ENNReal.ofReal_zero, nonpos_iff_eq_zero] at hb
    rw [Measure.restrict_eq_zero.2 hb]
    simp
  have htop : upperTail p (⊤ : EReal) = ∅ := by ext v; simp [upperTail]
  have hupper : ∀ q : ℝ, p.c ≤ q → upperTail p (q : EReal) = Ici q := by
    intro q hq'
    ext v
    simp only [upperTail, mem_setOf_eq, mem_Ici, EReal.coe_le_coe_iff]
    exact ⟨fun h => h.2, fun h => ⟨le_trans hq' h, h⟩⟩
  have hkb01 : capacityThreshold p d ∈ Icc 0 1 := by
    rcases f1.lt_or_eq with hf | hf
    · exact (RetailerLedMarketplaces.CapacityAllocation.crossover p hsteer hf d).2.2.2.2.2.2.2.2.2.1
    · unfold capacityThreshold; rw [if_pos hf]; exact ⟨le_rfl, zero_le_one⟩
  refine ⟨capacityThreshold p d, hkb01, rfl, fun hf => ?_, fun hf => ?_, fun hf => ?_, ?_⟩
  · unfold capacityThreshold; rw [if_neg hf.ne]
  · exact (RetailerLedMarketplaces.CapacityAllocation.crossover p hsteer (by linarith) d
      ).2.2.2.2.2.2.2.2.2.2.2.1 (Or.inl hf)
  · unfold capacityThreshold; rw [if_pos hf]
  intro k hk
  obtain ⟨hQmass, hQ0, hQ1, hQpos, hQle⟩ := hq k hk
  have hQpos' : 0 < k → ∃ q : ℝ, capacityQuantile p d k = (q : EReal) ∧ p.c ≤ q ∧
      cdf d q = 1 - k := fun h => by
    obtain ⟨q, h1, h2, h3, -⟩ := hQpos h; exact ⟨q, h1, h2, h3⟩
  have hQ0' : k = 0 → capacityQuantile p d k = ⊤ := fun h => (hQ0 h).1
  rcases f1.lt_or_eq with hf | hf
  · ---------------- marketplace active: f < 1
    have hE : sellerEntry p = Ici (sellerThresholdReal p) := hse.2.2.1 hf
    obtain ⟨hD, hN, hform, hgz, hgpos, hsmono, -, -, -⟩ :=
      RetailerLedMarketplaces.CapacityAllocation.marginal_profit p hsteer hf
    obtain ⟨-, hcvT, hvTvS, hcross, -, hbeat, -, -, hkb, -, -, -, -, -, -⟩ :=
      RetailerLedMarketplaces.CapacityAllocation.crossover p hsteer hf d
    have hmono : MonotoneOn (entryGain p) (Ici (sellerThresholdReal p)) := hsmono.monotoneOn
    have hgain : ∀ v, (if v ∈ sellerEntry p then entryGain p v else piSBM p.c v) =
        if sellerThresholdReal p ≤ v then entryGain p v else v - p.c := by
      intro v; rw [hE]; simp [piSBM, mem_Ici]
    have hST : sellerThreshold p = (sellerThresholdReal p : EReal) := by
      unfold sellerThreshold; rw [if_neg hf.ne]
    by_cases hmode : k ≤ capacityThreshold p d
    · ------------- Mode I
      set m := modeOneCutoff p d k with hm
      have hvTm : (sellerThresholdReal p : EReal) ≤ m := by
        rw [hm, modeOneCutoff, hST]; exact le_max_right _ _
      -- configuration for any upper tail above v_T
      have hconf : ∀ v ∈ Ici p.c, configuration (sellerEntry p) (upperTail p m) v =
          if v < sellerThresholdReal p then .empty
          else if (v : EReal) < m then .sbt else .sbmt := by
        intro v hv
        have hv' : p.c ≤ v := hv
        rw [hE]
        unfold configuration upperTail
        by_cases h1 : v < sellerThresholdReal p
        · have h2 : ¬ m ≤ (v : EReal) := by
            intro h
            have := le_trans hvTm h
            rw [EReal.coe_le_coe_iff] at this
            linarith
          simp [h1, h2, not_le.2 h1]
        · by_cases h2 : (v : EReal) < m
          · simp [h1, not_le.2 h2, not_lt.1 h1]
          · simp [h1, not_lt.1 h2, not_lt.1 h1, hv']
      -- mass, optimality and same-products, by capacity case
      have hcore : d.measure (upperTail p m) = ENNReal.ofReal k ∧
          RetailerOptimal p d k (sellerEntry p) (upperTail p m) ∧
          SameProducts p d (upperTail p m) (upperTail p (capacityQuantile p d k)) ∧
          (k = 0 → upperTail p m = ∅) := by
        rcases hk.1.lt_or_eq with hk0 | hk0
        · rcases hk.2.lt_or_eq with hk1 | hk1
          · -- interior capacity: m = q ≥ v*
            obtain ⟨q, hQq, hcq, hGq⟩ := hQpos' hk0
            have hGvS : cdf d (crossoverReal p) ≤ 1 - k := by
              rw [hkb] at hmode; linarith
            have hvSq : crossoverReal p ≤ q := by
              have := hQle hk1 (crossoverReal p) (le_trans hcvT hvTvS) hGvS
              rw [hQq, EReal.coe_le_coe_iff] at this; exact this
            have hmq : m = (q : EReal) := by
              rw [hm, modeOneCutoff, hST, hQq]
              exact max_eq_left (EReal.coe_le_coe_iff.2 (le_trans hvTvS hvSq))
            have hA : upperTail p m = Ici q := by rw [hmq, hupper q hcq]
            have hmass : d.measure (upperTail p m) = ENNReal.ofReal k := by
              rw [hmq, ← hQq]; exact hQmass
            refine ⟨hmass, ?_, ?_, fun h => absurd h hk0.ne'⟩
            · refine hRO k _ (by rw [hA]; exact measurableSet_Ici)
                (by rw [hA]; exact Ici_subset_Ici.2 hcq) hmass.le fun b hbm hbc hbk => ?_
              refine Bathtub.setLIntegral_le_of_level d.measure _ _ _
                (by rw [hA]; exact measurableSet_Ici) hbm (ENNReal.ofReal (entryGain p q))
                (Eventually.of_forall fun x hxa _ => ?_)
                (Eventually.of_forall fun x hxb hxa => ?_) (Or.inl (hmass ▸ hbk))
              · rw [hA] at hxa
                have hx : q ≤ x := hxa
                have hvx : sellerThresholdReal p ≤ x := le_trans (le_trans hvTvS hvSq) hx
                apply ENNReal.ofReal_le_ofReal
                rw [hgain, if_pos hvx]
                exact hmono (le_trans hvTvS hvSq) hvx hx
              · rw [hA] at hxa
                have hx : x < q := not_le.1 hxa
                have hxc : p.c ≤ x := hbc hxb
                apply ENNReal.ofReal_le_ofReal
                rw [hgain]
                split_ifs with hvx
                · exact hmono hvx (le_trans hvTvS hvSq) hx.le
                · have h1 := hbeat (crossoverReal p) x le_rfl ⟨hxc, not_le.1 hvx⟩
                  have h2 := hmono hvTvS (le_trans hvTvS hvSq) hvSq
                  rw [piSBM] at h1
                  linarith
            · unfold SameProducts
              rw [hQq, ← hmq]
              simp
          · -- full capacity: then k̲ = 1 and [c, v*) is null
            subst hk1
            have hkb1 : capacityThreshold p d = 1 := le_antisymm hkb01.2 hmode
            have hGvS : cdf d (crossoverReal p) = 0 := by rw [hkb] at hkb1; linarith
            have hGvT : cdf d (sellerThresholdReal p) = 0 :=
              le_antisymm (hGvS ▸ hGmono hvTvS) (hGbnd _).1
            have hnull : d.measure (Ico p.c (sellerThresholdReal p)) = 0 := by
              rw [hIco _ _ hcvT, hGvT, hGbelow p.c le_rfl]; simp
            have hmvT : m = (sellerThresholdReal p : EReal) := by
              rw [hm, modeOneCutoff, hST, hQ1 rfl]
              exact max_eq_right (EReal.coe_le_coe_iff.2 hcvT)
            have hA : upperTail p m = Ici (sellerThresholdReal p) := by
              rw [hmvT, hupper _ hcvT]
            have hmass : d.measure (upperTail p m) = ENNReal.ofReal 1 := by
              rw [hA, hIci, hGvT]; simp
            refine ⟨hmass, ?_, ?_, fun h => absurd h one_ne_zero⟩
            · refine hRO 1 _ (by rw [hA]; exact measurableSet_Ici)
                (by rw [hA]; exact Ici_subset_Ici.2 hcvT) hmass.le fun b hbm hbc hbk => ?_
              have hae : ∀ᵐ x ∂d.measure, x ∉ Ico p.c (sellerThresholdReal p) :=
                measure_eq_zero_iff_ae_notMem.1 hnull
              refine Bathtub.setLIntegral_le_of_level d.measure _ _ _
                (by rw [hA]; exact measurableSet_Ici) hbm 0
                (Eventually.of_forall fun x _ _ => zero_le)
                (hae.mono fun x hx hxb hxa => ?_) (Or.inr rfl)
              exfalso
              rw [hA] at hxa
              exact hx ⟨hbc hxb, not_le.1 hxa⟩
            · unfold SameProducts
              rw [hA, hQ1 rfl, hupper p.c le_rfl]
              apply measure_mono_null _ hnull
              rintro x (⟨hx1, hx2⟩ | ⟨hx1, hx2⟩)
              · exact absurd (le_trans hcvT hx1) hx2
              · exact ⟨hx1, not_le.1 hx2⟩
        · -- zero capacity
          subst hk0
          have hmtop : m = ⊤ := by rw [hm, modeOneCutoff, hQ0' rfl]; exact max_eq_left le_top
          have hA : upperTail p m = ∅ := by rw [hmtop, htop]
          refine ⟨by rw [hA]; simp, ?_, ?_, fun _ => hA⟩
          · refine hRO 0 _ (by rw [hA]; exact MeasurableSet.empty)
              (by rw [hA]; exact empty_subset _) (by rw [hA]; simp) fun b _ _ hbk => ?_
            rw [hA]; exact hzero_cap b hbk _
          · unfold SameProducts
            rw [hA, hQ0' rfl, htop]; simp
      obtain ⟨hmass, hopt, hsame, hk0a⟩ := hcore
      refine ⟨upperTail p m, (hEq k).2 _ hopt, hopt, hmass, hrep, hQmass,
        fun h => ⟨hk0a h, hQ0' h⟩, hQ1, hQpos', fun _ => ⟨hE, fun _ => ⟨rfl, hvTm, hsame, hconf⟩,
          fun h => absurd hmode (not_le.2 h)⟩, fun h => absurd h hf.ne⟩
    · ------------- Mode II
      push Not at hmode
      obtain ⟨⟨l, h, hsys, hmass, hopt, heq, hk1, hconf⟩, -, -⟩ :=
        RetailerLedMarketplaces.CapacityAllocation.mode_two_thresholds p hsteer hf d k hk hmode
      have hk0 : k ≠ 0 := by intro h; rw [h] at hmode; linarith [hkb01.1]
      refine ⟨modeTwoAssortment p l h, heq, hopt, hmass, hrep, hQmass,
        fun h' => absurd h' hk0, hQ1, hQpos', fun _ => ⟨hE, fun h' => absurd h' (not_le.2 hmode),
          fun _ => ⟨l, h, hsys, rfl, hk1, hconf⟩⟩, fun h' => absurd h' hf.ne⟩
  · ---------------- foreclosed marketplace: f = 1
    have hE : sellerEntry p = ∅ := (hse.2.2.2.1 hf).1
    have hST : sellerThreshold p = ⊤ := (hse.2.2.2.1 hf).2
    have hgain : ∀ v, (if v ∈ sellerEntry p then entryGain p v else piSBM p.c v) = v - p.c := by
      intro v; rw [hE]; simp [piSBM]
    set Q := capacityQuantile p d k with hQ
    have hcore : RetailerOptimal p d k (sellerEntry p) (upperTail p Q) := by
      rcases hk.1.lt_or_eq with hk0 | hk0
      · obtain ⟨q, hQq, hcq, -⟩ := hQpos' hk0
        have hA : upperTail p Q = Ici q := by rw [hQq, hupper q hcq]
        refine hRO k _ (by rw [hA]; exact measurableSet_Ici)
          (by rw [hA]; exact Ici_subset_Ici.2 hcq) hQmass.le fun b hbm hbc hbk => ?_
        refine Bathtub.setLIntegral_le_of_level d.measure _ _ _
          (by rw [hA]; exact measurableSet_Ici) hbm (ENNReal.ofReal (q - p.c))
          (Eventually.of_forall fun x hxa _ => ?_)
          (Eventually.of_forall fun x hxb hxa => ?_) (Or.inl (hQmass ▸ hbk))
        · rw [hA] at hxa
          have hx : q ≤ x := hxa
          apply ENNReal.ofReal_le_ofReal
          rw [hgain]; linarith
        · rw [hA] at hxa
          have hx : x < q := not_le.1 hxa
          apply ENNReal.ofReal_le_ofReal
          rw [hgain]; linarith
      · subst hk0
        have hA : upperTail p Q = ∅ := by rw [hQ0' rfl, htop]
        refine hRO 0 _ (by rw [hA]; exact MeasurableSet.empty)
          (by rw [hA]; exact empty_subset _) (by rw [hA]; simp) fun b _ _ hbk => ?_
        rw [hA]; exact hzero_cap b hbk _
    refine ⟨upperTail p Q, (hEq k).2 _ hcore, hcore, hQmass, hrep, hQmass,
      fun h => ⟨by rw [hQ0' h, htop], hQ0' h⟩, hQ1, hQpos', fun h => absurd h (by
        rw [hf]; exact lt_irrefl 1), fun _ => ⟨hE, hST, rfl, ⟨Q, ⊤, rfl, rfl, rfl, htop⟩, ?_⟩⟩
    intro v hv
    have hv' : p.c ≤ v := hv
    rw [hE]
    unfold configuration upperTail
    by_cases h1 : Q ≤ (v : EReal)
    · simp [h1, hv']
    · simp [h1]
