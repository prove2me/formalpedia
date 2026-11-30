-- Prove2me | solution 1 for SmithRegenerative.Moments.Supplement.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:35:27.969201+00:00
-- url     : https://prove2.me/submissions/233477c4-ac29-48ad-aff0-f987366636d9

import Mathlib
import Definitions.hex_b5.hex_dc.Def_SmithRegenerative_Moments_Supplement_Equilibrium

open SmithRegenerative
open SmithRegenerative.Moments
open SmithRegenerative.Moments.Supplement

open MeasureTheory Filter Topology

/-- Smith (1955), Theorem 4, p. 19; Definitions 4–5, (3·7·1)–(3·7·2).
Formalization Note: a measurable state process on the same probability space is
sufficient; no equilibrium condition is used or imposed by this theorem. Both
positive finite-entry probability and finite cycle mean are conclusions. -/
theorem solution {Ω X Z : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (R : ExtendedRenewal Ω Z) (x : ℝ → Ω → X) (hx : ∀ t, Measurable (x t))
    (z : Z) (h : ∃ A : Set X, MeasurableSet A ∧ AlphaSet R x z A ∧ NonNull R x z A) :
    0 < R.K z (Set.Iio ⊤) ∧ extendedMean R.F < ⊤ := by
      obtain ⟨A, hA, ⟨τ, ε, hτ, hε, hev⟩, hnn⟩ := h
      have := R.probability z
      have reduce : Tendsto (fun t : ℝ =>
          (R.P z {ω | extCount R.τ t ω < extCount R.τ (t + τ) ω}).toReal) atTop (𝓝 0) → False := by
        intro hT
        apply hnn
        have hT' : Tendsto (fun t : ℝ =>
            ε⁻¹ * (R.P z {ω | extCount R.τ t ω < extCount R.τ (t + τ) ω}).toReal) atTop (𝓝 0) := by
          simpa using hT.const_mul ε⁻¹
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT' ?_ ?_
        · exact Eventually.of_forall (fun t => ENNReal.toReal_nonneg)
        · filter_upwards [hev] with t ht
          have h2 : (R.P z {ω | x t ω ∈ A ∧ extCount R.τ t ω < extCount R.τ (t + τ) ω}).toReal ≤
              (R.P z {ω | extCount R.τ t ω < extCount R.τ (t + τ) ω}).toReal :=
            ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (fun ω hω => hω.2))
          rw [le_inv_mul_iff₀ hε]
          linarith
      constructor
      · by_contra hK
        have hK0 : R.K z (Set.Iio ⊤) = 0 := by
          simpa [pos_iff_ne_zero] using hK
        have hnull : R.P z {ω | R.τ 0 ω < ⊤} = 0 := by
          rw [← R.delay_law z, Measure.map_apply (R.measurable 0) measurableSet_Iio] at hK0
          exact hK0
        apply reduce
        have hzero : ∀ t, R.P z {ω | extCount R.τ t ω < extCount R.τ (t + τ) ω} = 0 := by
          intro t
          apply measure_mono_null _ hnull
          intro ω hω
          by_contra hne
          have htop : R.τ 0 ω = ⊤ := by simpa using hne
          have hc : ∀ s, extCount R.τ s ω = 0 := by
            intro s
            unfold extCount
            rw [Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
            rintro n ⟨_, hn⟩
            have : extEpoch R.τ n ω = ⊤ := by
              unfold extEpoch
              rw [Finset.sum_range_succ']
              simp [htop]
            rw [this] at hn
            exact ENNReal.ofReal_ne_top (top_le_iff.mp hn)
          simp only [Set.mem_setOf_eq, hc] at hω
          exact lt_irrefl _ hω
        simp [hzero]
      · by_contra hμ
        apply reduce
        have hSmeas : ∀ n, Measurable (extEpoch R.τ n) := by
          intro n
          unfold extEpoch
          exact Finset.measurable_sum _ (fun i _ => R.measurable i)
        -- a window event forces a finite epoch beyond t
        have hsub : ∀ t : ℝ, 0 ≤ t →
            {ω | extCount R.τ t ω < extCount R.τ (t + τ) ω} ⊆
              {ω | ∃ n, ENNReal.ofReal t < extEpoch R.τ n ω ∧
                extEpoch R.τ n ω ≤ ENNReal.ofReal (t + τ)} := by
          intro t ht ω hω
          simp only [Set.mem_setOf_eq] at hω ⊢
          by_contra hno
          push_neg at hno
          apply absurd hω
          apply not_lt.mpr
          unfold extCount
          apply Set.encard_le_encard
          rintro n ⟨_, hn⟩
          exact ⟨ht, not_lt.mp (fun hlt => absurd hn (not_le.mpr (hno n hlt)))⟩
        have hmain : Tendsto (fun t : ℝ => R.P z {ω | ∃ n, ENNReal.ofReal t < extEpoch R.τ n ω ∧
              extEpoch R.τ n ω ≤ ENNReal.ofReal (t + τ)}) atTop (𝓝 0) := by
         by_cases hq : R.F {⊤} = 0
         · -- proper cycle law with infinite mean: Blackwell's renewal theorem (μ = ∞ case)
           have hFprob := R.cycle_probability
           let V : ℝ → ℝ → ENNReal := fun a b => ∑' n, R.P z
             {ω | ENNReal.ofReal a < extEpoch R.τ n ω ∧ extEpoch R.τ n ω ≤ ENNReal.ofReal b}
           let r : ℝ → ENNReal := fun L => R.F (Set.Ioi (ENNReal.ofReal L))
           -- (A) last-renewal counting bound: disjoint windows before `t`, each followed by a
           -- cycle longer than the distance to `t`, are disjoint events inside {S n ≤ t < S (n+1)}.
           have hA : ∀ (t : ℝ) (M : ℕ) (a b : ℕ → ℝ),
               (∀ j < M, 0 ≤ a j ∧ b j ≤ t) → (∀ i j, i < j → j < M → b j ≤ a i) →
               ∑ j ∈ Finset.range M, r (t - a j) * V (a j) (b j) ≤ 1 := by
             intro t M a b hab hdisj
             have hindep : ∀ (n : ℕ) (B C : Set ENNReal), MeasurableSet B → MeasurableSet C →
                 R.P z ((extEpoch R.τ n) ⁻¹' B ∩ (R.τ (n + 1)) ⁻¹' C) =
                   R.P z ((extEpoch R.τ n) ⁻¹' B) * R.F C := by
               intro n B C hB hC
               have hI := (R.independent z).indepFun_finsetSum_of_notMem R.measurable
                 (s := Finset.range (n + 1)) (i := n + 1) (by simp)
               have h1 := hI.measure_inter_preimage_eq_mul B C hB hC
               have hfun : (∑ j ∈ Finset.range (n + 1), R.τ j) = extEpoch R.τ n := by
                 funext ω; simp [extEpoch, Finset.sum_apply]
               rw [hfun] at h1
               rw [h1, ← R.cycle_law z n, Measure.map_apply (R.measurable _) hC]
             let E : ℕ → ℕ → Set Ω := fun n j =>
               {ω | ENNReal.ofReal (a j) < extEpoch R.τ n ω ∧ extEpoch R.τ n ω ≤ ENNReal.ofReal (b j)}
             let G : ℕ → ℕ → Set Ω := fun n j =>
               E n j ∩ {ω | ENNReal.ofReal (t - a j) < R.τ (n + 1) ω}
             have hEmeas : ∀ n j, MeasurableSet (E n j) := fun n j =>
               (measurableSet_lt measurable_const (hSmeas n)).inter
                 (measurableSet_le (hSmeas n) measurable_const)
             have hGmeas : ∀ n j, MeasurableSet (G n j) := fun n j =>
               (hEmeas n j).inter (measurableSet_lt measurable_const (R.measurable _))
             have hGP : ∀ n j, R.P z (G n j) = r (t - a j) * R.P z (E n j) := by
               intro n j
               rw [mul_comm]
               exact hindep n (Set.Ioc (ENNReal.ofReal (a j)) (ENNReal.ofReal (b j)))
                 (Set.Ioi (ENNReal.ofReal (t - a j))) measurableSet_Ioc measurableSet_Ioi
             have hstep : ∀ n ω, extEpoch R.τ (n + 1) ω = extEpoch R.τ n ω + R.τ (n + 1) ω := by
               intro n ω
               simp only [extEpoch]
               rw [Finset.sum_range_succ]
             have hmono : ∀ n m ω, n ≤ m → extEpoch R.τ n ω ≤ extEpoch R.τ m ω := by
               intro n m ω hnm
               exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
             have hGsub : ∀ n j, j < M → G n j ⊆
                 {ω | extEpoch R.τ n ω ≤ ENNReal.ofReal t ∧
                   ENNReal.ofReal t < extEpoch R.τ (n + 1) ω} := by
               intro n j hj ω hω
               obtain ⟨⟨h1, h2⟩, h3⟩ := hω
               obtain ⟨ha0, hbt⟩ := hab j hj
               refine ⟨h2.trans (ENNReal.ofReal_le_ofReal hbt), ?_⟩
               rw [hstep]
               have hat : a j ≤ t := by
                 by_contra hlt
                 push_neg at hlt
                 have := lt_of_lt_of_le h1 h2
                 rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha0] at this
                 linarith
               calc ENNReal.ofReal t = ENNReal.ofReal (a j) + ENNReal.ofReal (t - a j) := by
                     rw [← ENNReal.ofReal_add ha0 (by linarith)]; congr 1; ring
                 _ < _ := ENNReal.add_lt_add h1 h3
             have hGdisj : ∀ n, (↑(Finset.range M) : Set ℕ).PairwiseDisjoint (G n) := by
               intro n i hi j hj hij
               rw [Function.onFun, Set.disjoint_left]
               intro ω hωi hωj
               have hi' : i < M := Finset.mem_range.mp hi
               have hj' : j < M := Finset.mem_range.mp hj
               rcases lt_or_gt_of_ne hij with h | h
               · have := hdisj i j h hj'
                 have h1 := hωj.1.2
                 have h2 := hωi.1.1
                 have : ENNReal.ofReal (b j) ≤ ENNReal.ofReal (a i) := ENNReal.ofReal_le_ofReal this
                 exact absurd (lt_of_lt_of_le h2 (h1.trans this)) (lt_irrefl _)
               · have := hdisj j i h hi'
                 have h1 := hωi.1.2
                 have h2 := hωj.1.1
                 have : ENNReal.ofReal (b i) ≤ ENNReal.ofReal (a j) := ENNReal.ofReal_le_ofReal this
                 exact absurd (lt_of_lt_of_le h2 (h1.trans this)) (lt_irrefl _)
             have hHdisj : Pairwise (Function.onFun Disjoint
                 (fun n => ⋃ j ∈ Finset.range M, G n j)) := by
               intro n m hnm
               rw [Function.onFun, Set.disjoint_left]
               intro ω hωn hωm
               simp only [Set.mem_iUnion, Finset.mem_range] at hωn hωm
               obtain ⟨j, hj, hωj⟩ := hωn
               obtain ⟨k, hk, hωk⟩ := hωm
               have A1 := hGsub n j hj hωj
               have A2 := hGsub m k hk hωk
               rcases lt_or_gt_of_ne hnm with h | h
               · have := hmono (n + 1) m ω h
                 exact absurd (lt_of_lt_of_le A1.2 (this.trans A2.1)) (lt_irrefl _)
               · have := hmono (m + 1) n ω h
                 exact absurd (lt_of_lt_of_le A2.2 (this.trans A1.1)) (lt_irrefl _)
             calc ∑ j ∈ Finset.range M, r (t - a j) * V (a j) (b j)
                 = ∑ j ∈ Finset.range M, ∑' n, R.P z (G n j) := by
                   refine Finset.sum_congr rfl (fun j _ => ?_)
                   simp only [V, hGP]
                   rw [ENNReal.tsum_mul_left]
               _ = ∑' n, ∑ j ∈ Finset.range M, R.P z (G n j) :=
                   (Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)).symm
               _ = ∑' n, R.P z (⋃ j ∈ Finset.range M, G n j) := by
                   congr 1; funext n
                   rw [measure_biUnion_finset (hGdisj n) (fun j _ => hGmeas n j)]
               _ = R.P z (⋃ n, ⋃ j ∈ Finset.range M, G n j) :=
                   (measure_iUnion hHdisj (fun n =>
                     Finset.measurableSet_biUnion _ (fun j _ => hGmeas n j))).symm
               _ ≤ 1 := prob_le_one
           -- proper law with infinite mean has unbounded support
           have hrpos : ∀ L : ℝ, 0 < r L := by
             intro L
             by_contra h0
             have h0' : R.F (Set.Ioi (ENNReal.ofReal L)) = 0 := by
               simpa [r, pos_iff_ne_zero] using h0
             apply hμ
             have hae : ∀ᵐ u ∂(R.F), u ≤ ENNReal.ofReal L := by
               rw [ae_iff]
               simp only [not_le]
               exact h0'
             calc extendedMean R.F = ∫⁻ u, u ∂(R.F) := rfl
               _ ≤ ∫⁻ (_ : ENNReal), ENNReal.ofReal L ∂(R.F) := lintegral_mono_ae hae
               _ = ENNReal.ofReal L := by rw [lintegral_const, measure_univ, mul_one]
               _ < ⊤ := ENNReal.ofReal_lt_top
           have hbound : ∀ a : ℝ, 0 ≤ a → V a (a + τ) ≤ (r τ)⁻¹ := by
             intro a ha
             have h1 := hA (a + τ) 1 (fun _ => a) (fun _ => a + τ) (fun j _ => ⟨ha, le_rfl⟩)
               (fun i j hij hj => by omega)
             simp only [Finset.range_one, Finset.sum_singleton, add_sub_cancel_left] at h1
             rw [ENNReal.le_inv_iff_mul_le, mul_comm]
             exact h1
           -- ∫⁻ u dF = ⊤ makes the tail sums diverge
           have hdiv : ∀ K : ℝ, 0 < K → Tendsto (fun M : ℕ => ∑ j ∈ Finset.range M,
               r (j * K + τ)) atTop (𝓝 ⊤) := by
             intro K hK
             have htsum : ∑' j : ℕ, r (j * K + τ) = ⊤ := by
               by_contra hfin
               apply hμ
               have hpt : ∀ u : ENNReal, u ≤ ENNReal.ofReal τ + ENNReal.ofReal K *
                   ∑' j : ℕ, (Set.Ioi (ENNReal.ofReal (j * K + τ))).indicator 1 u := by
                 intro u
                 by_cases hut : u = ⊤
                 · have hone : ∀ j : ℕ, (Set.Ioi (ENNReal.ofReal (j * K + τ))).indicator
                       (1 : ENNReal → ENNReal) u = 1 := by
                     intro j
                     rw [Set.indicator_of_mem (by rw [hut]; exact ENNReal.ofReal_lt_top)]
                     rfl
                   simp only [hone]
                   rw [ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hK).ne']
                   simp
                 · set xx := u.toReal with hxx
                   have hu : u = ENNReal.ofReal xx := (ENNReal.ofReal_toReal hut).symm
                   set N := ⌈(xx - τ) / K⌉₊ with hN
                   have hsum : (N : ENNReal) ≤ ∑' j : ℕ,
                       (Set.Ioi (ENNReal.ofReal (j * K + τ))).indicator 1 u := by
                     calc (N : ENNReal) = ∑ j ∈ Finset.range N, (1 : ENNReal) := by simp
                       _ = ∑ j ∈ Finset.range N,
                           (Set.Ioi (ENNReal.ofReal (j * K + τ))).indicator 1 u := by
                         refine Finset.sum_congr rfl (fun j hj => ?_)
                         have hjN : (j : ℝ) < (xx - τ) / K := by
                           have := Finset.mem_range.mp hj
                           exact Nat.lt_ceil.mp (by rw [← hN]; exact_mod_cast this)
                         rw [lt_div_iff₀ hK] at hjN
                         rw [Set.indicator_of_mem]
                         · rfl
                         · rw [hu]
                           exact (ENNReal.ofReal_lt_ofReal_iff (by
                             have : 0 ≤ (j:ℝ) * K := by positivity
                             linarith)).mpr (by linarith)
                       _ ≤ _ := ENNReal.sum_le_tsum _
                   calc u = ENNReal.ofReal xx := hu
                     _ ≤ ENNReal.ofReal (τ + K * N) := by
                         apply ENNReal.ofReal_le_ofReal
                         have := Nat.le_ceil ((xx - τ) / K)
                         rw [← hN, div_le_iff₀ hK] at this
                         linarith
                     _ = ENNReal.ofReal τ + ENNReal.ofReal K * N := by
                         rw [ENNReal.ofReal_add hτ.le (by positivity), ENNReal.ofReal_mul hK.le]
                         simp
                     _ ≤ _ := by gcongr
               calc extendedMean R.F = ∫⁻ u, u ∂(R.F) := rfl
                 _ ≤ ∫⁻ u, (ENNReal.ofReal τ + ENNReal.ofReal K *
                     ∑' j : ℕ, (Set.Ioi (ENNReal.ofReal (j * K + τ))).indicator 1 u) ∂(R.F) :=
                     lintegral_mono hpt
                 _ = ENNReal.ofReal τ + ENNReal.ofReal K * ∑' j : ℕ, r (j * K + τ) := by
                     rw [lintegral_add_left measurable_const, lintegral_const, measure_univ,
                       mul_one]
                     rw [lintegral_const_mul _ (Measurable.ennreal_tsum (fun j =>
                         measurable_one.indicator measurableSet_Ioi))]
                     rw [lintegral_tsum (fun j =>
                         (measurable_one.indicator measurableSet_Ioi).aemeasurable)]
                     simp only [lintegral_indicator_one measurableSet_Ioi, measure_univ, mul_one]
                     rfl
                 _ < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
                     ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hfin)⟩
             rw [← htsum]
             exact ENNReal.tendsto_nat_tsum _
           have hbB : ∃ b B : ℝ, 0 < b ∧ b ≤ B ∧
               0 < R.F (Set.Icc (ENNReal.ofReal b) (ENNReal.ofReal B)) := by
             by_contra hno
             push_neg at hno
             have h0 := hrpos 0
             simp only [r, ENNReal.ofReal_zero] at h0
             apply h0.ne'
             apply measure_mono_null (t := {⊤} ∪ ⋃ k : ℕ,
               Set.Icc (ENNReal.ofReal (1 / ((k : ℝ) + 1))) (ENNReal.ofReal ((k : ℝ) + 1)))
             · intro u hu
               by_cases hut : u = ⊤
               · left; exact hut
               · right
                 simp only [Set.mem_Ioi] at hu
                 have hx : 0 < u.toReal := ENNReal.toReal_pos hu.ne' hut
                 obtain ⟨k, hk⟩ := exists_nat_gt (max u.toReal (1 / u.toReal))
                 refine Set.mem_iUnion.mpr ⟨k, ?_, ?_⟩
                 · rw [← ENNReal.ofReal_toReal hut]
                   apply ENNReal.ofReal_le_ofReal
                   have h1 : 1 / u.toReal < k := lt_of_le_of_lt (le_max_right _ _) hk
                   rw [div_le_iff₀ (by positivity)]
                   rw [div_lt_iff₀ hx] at h1
                   nlinarith
                 · rw [← ENNReal.ofReal_toReal hut]
                   apply ENNReal.ofReal_le_ofReal
                   have := lt_of_le_of_lt (le_max_left _ _) hk
                   linarith
             · refine measure_union_null hq (measure_iUnion_null (fun k => ?_))
               exact le_antisymm (hno _ _ (by positivity) (by
                 rw [div_le_iff₀ (by positivity)]; nlinarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]))
                 bot_le
           have hloc : ∀ b B δ : ℝ, 0 < b → 0 < δ →
               0 < R.F (Set.Icc (ENNReal.ofReal b) (ENNReal.ofReal B)) →
               ∃ c, b ≤ c ∧ c ≤ B ∧
                 0 < R.F (Set.Icc (ENNReal.ofReal c) (ENNReal.ofReal (c + δ))) := by
             intro b B δ hb hδ hFb
             by_contra hno
             push_neg at hno
             apply hFb.ne'
             apply measure_mono_null (t := ⋃ k : ℕ, if b + k * δ ≤ B then
               Set.Icc (ENNReal.ofReal (b + k * δ)) (ENNReal.ofReal (b + k * δ + δ)) else ∅)
             · intro u hu
               have hut : u ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu.2
               have hbx : b ≤ u.toReal := by
                 have := ENNReal.toReal_mono hut hu.1
                 rwa [ENNReal.toReal_ofReal hb.le] at this
               have hxB : u.toReal ≤ B := by
                 have := hu.2
                 rw [← ENNReal.ofReal_toReal hut] at this
                 rcases ENNReal.ofReal_le_ofReal_iff'.mp this with h | h
                 · exact h
                 · linarith
               set k := ⌊(u.toReal - b) / δ⌋₊ with hk
               have hk1 : (k : ℝ) * δ ≤ u.toReal - b := by
                 have := Nat.floor_le (div_nonneg (sub_nonneg.mpr hbx) hδ.le)
                 rw [← hk, le_div_iff₀ hδ] at this; exact this
               have hk2 : u.toReal - b < (k + 1) * δ := by
                 have := Nat.lt_floor_add_one ((u.toReal - b) / δ)
                 rw [← hk, div_lt_iff₀ hδ] at this; exact this
               refine Set.mem_iUnion.mpr ⟨k, ?_⟩
               rw [if_pos (by linarith)]
               rw [← ENNReal.ofReal_toReal hut]
               constructor
               · exact ENNReal.ofReal_le_ofReal (by linarith)
               · exact ENNReal.ofReal_le_ofReal (by linarith)
             · refine measure_iUnion_null (fun k => ?_)
               split_ifs with hk
               · exact le_antisymm (hno _ (by nlinarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]) hk) bot_le
               · exact measure_empty
           set lam := limsup (fun t : ℝ => V t (t + τ)) atTop with hlam
           -- (B1) maximality for one shift m. Proof sketch: write S (k+m) = S' k + Y with
           -- Y = τ 1 + … + τ m (law F^{*m}, independent of S' k = τ 0 + τ (m+1) + … + τ (m+k),
           -- which has the law of S k). Then V t (t+τ) = o(1) + ∫ V(window - y) d law(Y)(y);
           -- on {Y ∈ [m c, m (c+δ)]} (probability ≥ F(I)^m > 0) the shifted window lies in
           -- (t - m(c+δ), t - m c + τ]; off it the integrand is ≤ lam + o(1) (limsup),
           -- apart from y near t, of vanishing law(Y)-mass. Rearranging gives the claim.
           have hB1 : ∀ (m : ℕ) (c δ : ℝ), 0 < c → 0 < δ →
               0 < R.F (Set.Icc (ENNReal.ofReal c) (ENNReal.ofReal (c + δ))) →
               ∀ η : ENNReal, 0 < η → ∃ ε : ENNReal, 0 < ε ∧ ∀ᶠ t : ℝ in atTop,
                 lam - ε ≤ V t (t + τ) →
                   lam - η ≤ V (t - m * (c + δ)) (t - m * c + τ) := by
             intro m c δ hc hδ hFI η hη
             let Y : Ω → ENNReal := fun ω => ∑ i ∈ Finset.Ico 1 (m + 1), R.τ i ω
             let S' : ℕ → Ω → ENNReal := fun k ω =>
               R.τ 0 ω + ∑ i ∈ Finset.Ico (m + 1) (m + 1 + k), R.τ i ω
             have hYmeas : Measurable Y :=
               Finset.measurable_sum _ (fun i _ => R.measurable i)
             have hS'meas : ∀ k, Measurable (S' k) := fun k =>
               (R.measurable 0).add (Finset.measurable_sum _ (fun i _ => R.measurable i))
             -- (B1a) block decomposition of the epochs
             have hdec : ∀ k ω, extEpoch R.τ (k + m) ω = S' k ω + Y ω := by
               intro k ω
               simp only [extEpoch, S', Y]
               rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega),
                 ← Finset.sum_Ico_consecutive _ (show 0 + 1 ≤ m + 1 by omega)
                   (show m + 1 ≤ k + m + 1 by omega),
                 show m + 1 + k = k + m + 1 by omega]
               ring
             -- (B1b) S' k has the law of S k (i.i.d. cycles)
             have hlaw : ∀ k (B : Set ENNReal), MeasurableSet B →
                 R.P z (S' k ⁻¹' B) = R.P z (extEpoch R.τ k ⁻¹' B) := by
               intro k B hB
               let g1 : Fin (k + 1) → ℕ := fun i => if (i : ℕ) = 0 then 0 else m + i
               let g2 : Fin (k + 1) → ℕ := fun i => i
               have hg1 : g1.Injective := by
                 intro i j hij
                 simp only [g1] at hij
                 apply Fin.ext
                 split_ifs at hij <;> omega
               have hg2 : g2.Injective := fun i j hij => Fin.ext hij
               have e1 := (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
                 (fun i => (R.measurable (g1 i)).aemeasurable)).mp
                 ((R.independent z).precomp hg1)
               have e2 := (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
                 (fun i => (R.measurable (g2 i)).aemeasurable)).mp
                 ((R.independent z).precomp hg2)
               have hmarg : ∀ i : Fin (k + 1), (R.P z).map (R.τ (g1 i)) = (R.P z).map (R.τ (g2 i)) := by
                 intro i
                 by_cases hi : (i : ℕ) = 0
                 · simp only [g1, g2, hi, if_true]
                 · have h1 : g1 i = (m + i - 1) + 1 := by simp only [g1, hi, if_false]; omega
                   have h2 : g2 i = ((i : ℕ) - 1) + 1 := by simp only [g2]; omega
                   rw [h1, h2, R.cycle_law, R.cycle_law]
               have hmap : (R.P z).map (fun ω (i : Fin (k + 1)) => R.τ (g1 i) ω) =
                   (R.P z).map (fun ω (i : Fin (k + 1)) => R.τ (g2 i) ω) := by
                 rw [e1, e2]
                 congr 1
                 funext i
                 exact hmarg i
               let Φs : (Fin (k + 1) → ENNReal) → ENNReal := fun v => ∑ i, v i
               have hΦs : Measurable Φs :=
                 Finset.measurable_sum Finset.univ (fun i _ => measurable_pi_apply i)
               have hv1 : Measurable (fun ω (i : Fin (k + 1)) => R.τ (g1 i) ω) :=
                 measurable_pi_lambda _ (fun i => R.measurable _)
               have hv2 : Measurable (fun ω (i : Fin (k + 1)) => R.τ (g2 i) ω) :=
                 measurable_pi_lambda _ (fun i => R.measurable _)
               have hS'eq : S' k = Φs ∘ (fun ω (i : Fin (k + 1)) => R.τ (g1 i) ω) := by
                 funext ω
                 simp only [Function.comp, Φs, S']
                 rw [Fin.sum_univ_succ]
                 simp only [g1, Fin.val_zero, if_true, Fin.val_succ, Nat.add_one_ne_zero, if_false]
                 rw [Finset.sum_Ico_eq_sum_range, Fin.sum_univ_eq_sum_range
                   (f := fun i => R.τ (m + (i + 1)) ω)]
                 congr 1
                 refine Finset.sum_congr (by congr 1; omega) (fun i _ => by congr 1; omega)
               have hSeq : extEpoch R.τ k = Φs ∘ (fun ω (i : Fin (k + 1)) => R.τ (g2 i) ω) := by
                 funext ω
                 simp only [Function.comp, Φs, extEpoch, g2]
                 rw [Fin.sum_univ_eq_sum_range (f := fun i => R.τ i ω)]
               rw [hS'eq, hSeq, Set.preimage_comp, Set.preimage_comp,
                 ← Measure.map_apply hv1 (hΦs hB), ← Measure.map_apply hv2 (hΦs hB), hmap]
             -- (B1c) disjoint blocks are independent
             have hind : ∀ k, ProbabilityTheory.IndepFun (S' k) Y (R.P z) := by
               intro k
               have hdisj : Disjoint (insert 0 (Finset.Ico (m + 1) (m + 1 + k)))
                   (Finset.Ico 1 (m + 1)) := by
                 rw [Finset.disjoint_left]
                 intro i hi hj
                 simp only [Finset.mem_insert, Finset.mem_Ico] at hi hj
                 omega
               have h := ((R.independent z).indepFun_finset _ _ hdisj R.measurable).comp
                 (Finset.measurable_sum Finset.univ (fun i _ => measurable_pi_apply i))
                 (Finset.measurable_sum Finset.univ (fun i _ => measurable_pi_apply i))
               convert h using 1
               · funext ω
                 simp only [Function.comp, S', Y]
                 rw [Finset.sum_coe_sort (f := fun i => R.τ i ω), Finset.sum_insert (by simp)]
               · funext ω
                 simp only [Function.comp, S', Y]
                 rw [Finset.sum_coe_sort (f := fun i => R.τ i ω)]
             let μ : Measure ENNReal := (R.P z).map Y
             have hμprob : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hYmeas.aemeasurable
             let J : Set ENNReal := Set.Icc (ENNReal.ofReal (m * c)) (ENNReal.ofReal (m * (c + δ)))
             -- (B1d) all m cycles in I put Y in J
             have hμJ : 0 < μ J := by
               have hprod : R.P z (⋂ i ∈ Finset.Ico 1 (m + 1), R.τ i ⁻¹'
                   Set.Icc (ENNReal.ofReal c) (ENNReal.ofReal (c + δ))) =
                   R.F (Set.Icc (ENNReal.ofReal c) (ENNReal.ofReal (c + δ))) ^ m := by
                 rw [(R.independent z).meas_biInter (S := Finset.Ico 1 (m + 1))
                   (s := fun i => R.τ i ⁻¹' Set.Icc (ENNReal.ofReal c) (ENNReal.ofReal (c + δ)))
                   (fun i _ => ⟨_, measurableSet_Icc, rfl⟩)]
                 rw [Finset.prod_congr rfl
                   (g := fun _ => R.F (Set.Icc (ENNReal.ofReal c) (ENNReal.ofReal (c + δ))))]
                 · simp
                 · intro i hi
                   obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 :=
                     ⟨i - 1, by have := (Finset.mem_Ico.mp hi).1; omega⟩
                   rw [← R.cycle_law z j, Measure.map_apply (R.measurable _) measurableSet_Icc]
               have hsub : (⋂ i ∈ Finset.Ico 1 (m + 1), R.τ i ⁻¹'
                   Set.Icc (ENNReal.ofReal c) (ENNReal.ofReal (c + δ))) ⊆ Y ⁻¹' J := by
                 intro ω hω
                 simp only [Set.mem_iInter, Set.mem_preimage] at hω
                 have hcard : (Finset.Ico 1 (m + 1)).card = m := by simp
                 constructor
                 · calc ENNReal.ofReal (m * c) = ∑ i ∈ Finset.Ico 1 (m + 1), ENNReal.ofReal c := by
                         rw [Finset.sum_const, hcard, nsmul_eq_mul,
                           ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
                     _ ≤ Y ω := Finset.sum_le_sum (fun i hi => (hω i hi).1)
                 · calc Y ω ≤ ∑ i ∈ Finset.Ico 1 (m + 1), ENNReal.ofReal (c + δ) :=
                         Finset.sum_le_sum (fun i hi => (hω i hi).2)
                     _ = ENNReal.ofReal (m * (c + δ)) := by
                         rw [Finset.sum_const, hcard, nsmul_eq_mul,
                           ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
               rw [show μ J = R.P z (Y ⁻¹' J) from Measure.map_apply hYmeas measurableSet_Icc]
               exact lt_of_lt_of_le (by rw [hprod]; exact ENNReal.pow_pos hFI m)
                 (measure_mono hsub)
             -- (B1e) renewal function is finite on bounded sets (F{0} < 1)
             have hC0 : ∀ x : ℝ, ∑' k, R.P z {ω | extEpoch R.τ k ω ≤ ENNReal.ofReal x} ≠ ⊤ := by
               intro x
               set x' := max x 0 with hx'
               have hx0 : 0 ≤ x' := le_max_right _ _
               have hzero : ∀ k, R.P z {ω | extEpoch R.τ k ω = 0} ≤ R.F {0} ^ k := by
                 intro k
                 have hprod : R.P z (⋂ i ∈ Finset.Icc 1 k, R.τ i ⁻¹' {0}) = R.F {0} ^ k := by
                   rw [(R.independent z).meas_biInter (S := Finset.Icc 1 k)
                     (s := fun i => R.τ i ⁻¹' {0}) (fun i _ => ⟨_, measurableSet_singleton _, rfl⟩)]
                   rw [Finset.prod_congr rfl (g := fun _ => R.F {0})]
                   · simp
                   · intro i hi
                     obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 :=
                       ⟨i - 1, by have := (Finset.mem_Icc.mp hi).1; omega⟩
                     rw [← R.cycle_law z j, Measure.map_apply (R.measurable _)
                       (measurableSet_singleton _)]
                 rw [← hprod]
                 apply measure_mono
                 intro ω hω
                 simp only [Set.mem_setOf_eq, extEpoch] at hω
                 simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
                 intro i hi
                 exact (Finset.sum_eq_zero_iff.mp hω) i (Finset.mem_range.mpr (by
                   have := (Finset.mem_Icc.mp hi).2; omega))
               have hV0 : V 0 x' ≤ (r x')⁻¹ := by
                 have h1 := hA x' 1 (fun _ => 0) (fun _ => x') (fun j _ => ⟨le_rfl, le_rfl⟩)
                   (fun i j hij hj => by omega)
                 simp only [Finset.range_one, Finset.sum_singleton, sub_zero] at h1
                 rw [ENNReal.le_inv_iff_mul_le, mul_comm]
                 exact h1
               have hle : ∑' k, R.P z {ω | extEpoch R.τ k ω ≤ ENNReal.ofReal x} ≤
                   ∑' k, R.F {0} ^ k + V 0 x' := by
                 rw [← ENNReal.tsum_add]
                 refine ENNReal.tsum_le_tsum (fun k => ?_)
                 refine le_trans (measure_mono (t := {ω | extEpoch R.τ k ω = 0} ∪
                   {ω | ENNReal.ofReal 0 < extEpoch R.τ k ω ∧
                     extEpoch R.τ k ω ≤ ENNReal.ofReal x'}) ?_) ((measure_union_le _ _).trans
                     (add_le_add (hzero k) le_rfl))
                 intro ω hω
                 simp only [Set.mem_setOf_eq] at hω
                 by_cases h0 : extEpoch R.τ k ω = 0
                 · left; exact h0
                 · right
                   refine ⟨by rw [ENNReal.ofReal_zero]; exact pos_iff_ne_zero.mpr h0, ?_⟩
                   exact hω.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
               refine ne_top_of_le_ne_top ?_ hle
               refine ENNReal.add_ne_top.mpr ⟨?_, ne_top_of_le_ne_top
                 (ENNReal.inv_ne_top.mpr (hrpos x').ne') hV0⟩
               rw [ENNReal.tsum_geometric]
               exact ENNReal.inv_ne_top.mpr (tsub_pos_of_lt R.not_zero).ne'
             let Φ : ℝ → ENNReal → ENNReal := fun t y => ∑' k, R.P z
               {ω | ENNReal.ofReal t < extEpoch R.τ k ω + y ∧
                 extEpoch R.τ k ω + y ≤ ENNReal.ofReal (t + τ)}
             -- (B1f) Fubini over the independent block
             have hfub : ∀ t : ℝ, V t (t + τ) ≤
                 ∑ k ∈ Finset.range m, R.P z {ω | ENNReal.ofReal t < extEpoch R.τ k ω ∧
                   extEpoch R.τ k ω ≤ ENNReal.ofReal (t + τ)} + ∫⁻ y, Φ t y ∂μ := by
               intro t
               let D : Set (ENNReal × ENNReal) := {p | ENNReal.ofReal t < p.1 + p.2 ∧
                 p.1 + p.2 ≤ ENNReal.ofReal (t + τ)}
               have hDm : MeasurableSet D :=
                 (measurableSet_lt measurable_const (measurable_fst.add measurable_snd)).inter
                   (measurableSet_le (measurable_fst.add measurable_snd) measurable_const)
               have hterm : ∀ k, R.P z {ω | ENNReal.ofReal t < extEpoch R.τ (k + m) ω ∧
                   extEpoch R.τ (k + m) ω ≤ ENNReal.ofReal (t + τ)} =
                   ∫⁻ y, R.P z {ω | ENNReal.ofReal t < extEpoch R.τ k ω + y ∧
                     extEpoch R.τ k ω + y ≤ ENNReal.ofReal (t + τ)} ∂μ := by
                 intro k
                 have h1 : {ω | ENNReal.ofReal t < extEpoch R.τ (k + m) ω ∧
                     extEpoch R.τ (k + m) ω ≤ ENNReal.ofReal (t + τ)} =
                     (fun ω => (S' k ω, Y ω)) ⁻¹' D := by
                   ext ω; simp only [Set.mem_setOf_eq, Set.mem_preimage, D, hdec]
                 rw [h1, ← Measure.map_apply ((hS'meas k).prodMk hYmeas) hDm,
                   (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
                     (hS'meas k).aemeasurable hYmeas.aemeasurable).mp (hind k),
                   Measure.prod_apply_symm hDm]
                 refine lintegral_congr (fun y => ?_)
                 have hmy : MeasurableSet ((fun x => (x, y)) ⁻¹' D) := measurable_prodMk_right hDm
                 rw [Measure.map_apply (hS'meas k) hmy, hlaw k _ hmy]
                 rfl
               have hmeasg : ∀ k, Measurable (fun y => R.P z {ω | ENNReal.ofReal t <
                   extEpoch R.τ k ω + y ∧ extEpoch R.τ k ω + y ≤ ENNReal.ofReal (t + τ)}) := by
                 intro k
                 have h := measurable_measure_prodMk_right (μ := (R.P z).map (extEpoch R.τ k)) hDm
                 have e : (fun y => R.P z {ω | ENNReal.ofReal t < extEpoch R.τ k ω + y ∧
                     extEpoch R.τ k ω + y ≤ ENNReal.ofReal (t + τ)}) =
                     (fun y => (R.P z).map (extEpoch R.τ k) ((fun x => (x, y)) ⁻¹' D)) := by
                   funext y
                   rw [Measure.map_apply (hSmeas k) (measurable_prodMk_right hDm)]
                   rfl
                 rw [e]; exact h
               show ∑' k, R.P z {ω | ENNReal.ofReal t < extEpoch R.τ k ω ∧
                   extEpoch R.τ k ω ≤ ENNReal.ofReal (t + τ)} ≤ _
               rw [← ENNReal.summable.sum_add_tsum_nat_add' (k := m)]
               refine add_le_add le_rfl (le_of_eq ?_)
               simp only [hterm]
               rw [lintegral_tsum (fun k => (hmeasg k).aemeasurable)]
             -- (B1g) the three pieces of the integral
             have hfirst : Tendsto (fun t : ℝ => ∑ k ∈ Finset.range m, R.P z
                 {ω | ENNReal.ofReal t < extEpoch R.τ k ω ∧
                   extEpoch R.τ k ω ≤ ENNReal.ofReal (t + τ)}) atTop (𝓝 0) := by
               have htk : ∀ k, Tendsto (fun t : ℝ => R.P z {ω | ENNReal.ofReal t < extEpoch R.τ k ω ∧
                   extEpoch R.τ k ω ≤ ENNReal.ofReal (t + τ)}) atTop (𝓝 0) := by
                 intro k
                 have hT := tendsto_measure_iInter_atTop (μ := R.P z)
                   (s := fun t : ℝ => {ω | ENNReal.ofReal t < extEpoch R.τ k ω ∧
                     extEpoch R.τ k ω < ⊤})
                   (fun t => ((measurableSet_lt measurable_const (hSmeas k)).inter
                     (measurableSet_lt (hSmeas k) measurable_const)).nullMeasurableSet)
                   (by
                     intro a b hab ω hω
                     exact ⟨lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hab) hω.1, hω.2⟩)
                   ⟨0, measure_ne_top _ _⟩
                 have hempty : (⋂ t : ℝ, {ω | ENNReal.ofReal t < extEpoch R.τ k ω ∧
                     extEpoch R.τ k ω < ⊤}) = ∅ := by
                   ext ω
                   simp only [Set.mem_iInter, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
                   intro hall
                   have h0 := (hall 0).2
                   have h1 := (hall (extEpoch R.τ k ω).toReal).1
                   rw [ENNReal.ofReal_toReal h0.ne] at h1
                   exact lt_irrefl _ h1
                 rw [hempty, measure_empty] at hT
                 refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT
                   (Eventually.of_forall (fun _ => bot_le)) (Eventually.of_forall (fun t => ?_))
                 exact measure_mono (fun ω hω => ⟨hω.1, lt_of_le_of_lt hω.2 ENNReal.ofReal_lt_top⟩)
               simpa using tendsto_finset_sum (Finset.range m) (fun k _ => htk k)
             have hinJ : ∀ t : ℝ, m * (c + δ) ≤ t → ∀ y ∈ J,
                 Φ t y ≤ V (t - m * (c + δ)) (t - m * c + τ) := by
               intro t ht y hy
               refine ENNReal.tsum_le_tsum (fun k => measure_mono (fun ω hω => ?_))
               obtain ⟨h1, h2⟩ := hω
               have hmc : (0:ℝ) ≤ m * c := by positivity
               have hmcd : (0:ℝ) ≤ m * (c + δ) := by positivity
               have hmle : (m:ℝ) * c ≤ m * (c + δ) :=
                 mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
               constructor
               · by_contra hle
                 push_neg at hle
                 have : extEpoch R.τ k ω + y ≤ ENNReal.ofReal t := by
                   calc extEpoch R.τ k ω + y ≤ ENNReal.ofReal (t - m * (c + δ)) +
                         ENNReal.ofReal (m * (c + δ)) := add_le_add hle hy.2
                     _ = ENNReal.ofReal t := by
                         rw [← ENNReal.ofReal_add (by linarith) hmcd]; congr 1; ring
                 exact absurd h1 (not_lt.mpr this)
               · apply (ENNReal.add_le_add_iff_right (ENNReal.ofReal_ne_top (r := m * c))).mp
                 calc extEpoch R.τ k ω + ENNReal.ofReal (m * c) ≤ extEpoch R.τ k ω + y :=
                       add_le_add le_rfl hy.1
                   _ ≤ ENNReal.ofReal (t + τ) := h2
                   _ ≤ ENNReal.ofReal (t - m * c + τ) + ENNReal.ofReal (m * c) := by
                       rw [← ENNReal.ofReal_add (by linarith) hmc]
                       apply ENNReal.ofReal_le_ofReal; linarith
             have houtJ : ∀ ε1 : ENNReal, 0 < ε1 → ∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, T ≤ t →
                 ∀ y : ENNReal, y ≤ ENNReal.ofReal (t - T) → Φ t y ≤ lam + ε1 := by
               intro ε1 hε1
               have hlamtop : lam ≠ ⊤ := by
                 have : lam ≤ (r τ)⁻¹ := by
                   rw [hlam]
                   refine limsup_le_of_le (by isBoundedDefault) ?_
                   filter_upwards [eventually_ge_atTop 0] with t ht
                   exact hbound t ht
                 exact ne_top_of_le_ne_top (ENNReal.inv_ne_top.mpr (hrpos τ).ne') this
               have hev : ∀ᶠ a : ℝ in atTop, V a (a + τ) < lam + ε1 :=
                 eventually_lt_of_limsup_lt (ENNReal.lt_add_right hlamtop hε1.ne')
                   (by isBoundedDefault)
               obtain ⟨T0, hT0⟩ := eventually_atTop.mp hev
               refine ⟨max T0 0, le_max_right _ _, fun t ht y hy => ?_⟩
               have hyt : y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hy
               set y' := y.toReal with hy'
               have hyy : y = ENNReal.ofReal y' := (ENNReal.ofReal_toReal hyt).symm
               have hy0 : 0 ≤ y' := ENNReal.toReal_nonneg
               have hyle : y' ≤ t - max T0 0 := by
                 rw [hyy] at hy
                 rcases ENNReal.ofReal_le_ofReal_iff'.mp hy with h | h
                 · exact h
                 · have : y' = 0 := le_antisymm h hy0
                   rw [this]; linarith [le_max_left T0 0, le_max_right T0 0]
               refine le_trans ?_ (hT0 (t - y') (by linarith [le_max_left T0 0])).le
               refine ENNReal.tsum_le_tsum (fun k => measure_mono (fun ω hω => ?_))
               obtain ⟨h1, h2⟩ := hω
               rw [hyy] at h1 h2
               constructor
               · by_contra hle
                 push_neg at hle
                 have : extEpoch R.τ k ω + ENNReal.ofReal y' ≤ ENNReal.ofReal t := by
                   calc extEpoch R.τ k ω + ENNReal.ofReal y' ≤ ENNReal.ofReal (t - y') +
                         ENNReal.ofReal y' := add_le_add hle le_rfl
                     _ = ENNReal.ofReal t := by
                         rw [← ENNReal.ofReal_add (by linarith [le_max_right T0 0]) hy0]
                         congr 1; ring
                 exact absurd h1 (not_lt.mpr this)
               · apply (ENNReal.add_le_add_iff_right (ENNReal.ofReal_ne_top (r := y'))).mp
                 calc extEpoch R.τ k ω + ENNReal.ofReal y' ≤ ENNReal.ofReal (t + τ) := h2
                   _ ≤ ENNReal.ofReal (t - y' + τ) + ENNReal.ofReal y' := by
                       rw [← ENNReal.ofReal_add (by linarith [le_max_right T0 0]) hy0]
                       apply ENNReal.ofReal_le_ofReal; linarith
             have hnear : ∀ T : ℝ, Tendsto (fun t : ℝ => μ (Set.Ioi (ENNReal.ofReal (t - T))))
                 atTop (𝓝 0) := by
               intro T
               have hYtop : μ {⊤} = 0 := by
                 show (R.P z).map Y {⊤} = 0
                 rw [Measure.map_apply hYmeas (measurableSet_singleton _)]
                 apply measure_mono_null (t := ⋃ i ∈ Finset.Ico 1 (m + 1), R.τ i ⁻¹' {⊤})
                 · intro ω hω
                   simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω
                   obtain ⟨i, hi, h⟩ := ENNReal.sum_eq_top.mp hω
                   exact Set.mem_biUnion hi h
                 · refine (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr (fun i hi => ?_)
                   have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
                   have hl := R.cycle_law z (i - 1)
                   rw [show i - 1 + 1 = i by omega] at hl
                   rw [← Measure.map_apply (R.measurable i) (measurableSet_singleton _), hl, hq]
               have hT := tendsto_measure_iInter_atTop (μ := μ)
                 (s := fun t : ℝ => Set.Ioi (ENNReal.ofReal (t - T)))
                 (fun t => measurableSet_Ioi.nullMeasurableSet)
                 (by
                   intro a b hab u hu
                   exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith)) hu)
                 ⟨0, measure_ne_top _ _⟩
               have hint : (⋂ t : ℝ, Set.Ioi (ENNReal.ofReal (t - T))) = {⊤} := by
                 ext u
                 simp only [Set.mem_iInter, Set.mem_Ioi, Set.mem_singleton_iff]
                 constructor
                 · intro hall
                   by_contra hne
                   have := hall (u.toReal + T)
                   rw [add_sub_cancel_right, ENNReal.ofReal_toReal hne] at this
                   exact lt_irrefl _ this
                 · rintro rfl t; exact ENNReal.ofReal_lt_top
               rw [hint, hYtop] at hT
               exact hT
             have hnearΦ : ∀ T : ℝ, ∀ t : ℝ, ∀ y : ENNReal, Φ t y ≤
                 ∑' k, R.P z {ω | extEpoch R.τ k ω ≤ ENNReal.ofReal (T + τ)} ∨
                   y ≤ ENNReal.ofReal (t - T) := by
               intro T t y
               by_cases hy : y ≤ ENNReal.ofReal (t - T)
               · exact Or.inr hy
               left
               push_neg at hy
               refine ENNReal.tsum_le_tsum (fun k => measure_mono (fun ω hω => ?_))
               obtain ⟨_, h2⟩ := hω
               show extEpoch R.τ k ω ≤ ENNReal.ofReal (T + τ)
               apply (ENNReal.add_le_add_iff_right (ENNReal.ofReal_ne_top (r := t - T))).mp
               calc extEpoch R.τ k ω + ENNReal.ofReal (t - T) ≤ extEpoch R.τ k ω + y :=
                     add_le_add le_rfl hy.le
                 _ ≤ ENNReal.ofReal (t + τ) := h2
                 _ ≤ ENNReal.ofReal (T + τ) + ENNReal.ofReal (t - T) := by
                     calc ENNReal.ofReal (t + τ) = ENNReal.ofReal ((T + τ) + (t - T)) := by
                           congr 1; ring
                       _ ≤ _ := ENNReal.ofReal_add_le
             -- (B1h) rearrangement
             have hlamtop : lam ≠ ⊤ := by
               have : lam ≤ (r τ)⁻¹ := by
                 rw [hlam]
                 refine limsup_le_of_le (by isBoundedDefault) ?_
                 filter_upwards [eventually_ge_atTop 0] with t ht
                 exact hbound t ht
               exact ne_top_of_le_ne_top (ENNReal.inv_ne_top.mpr (hrpos τ).ne') this
             by_cases hηtop : η = ⊤
             · refine ⟨1, one_pos, Eventually.of_forall (fun t _ => ?_)⟩
               rw [hηtop, tsub_eq_zero_of_le le_top]; exact bot_le
             set p := μ J with hp
             have hpfin : p ≠ ⊤ := measure_ne_top _ _
             have hp1 : p ≤ 1 := prob_le_one
             set e : ENNReal := p * η / 4 with he
             have hepos : 0 < e := by
               rw [he]
               exact ENNReal.div_pos (ENNReal.mul_pos hμJ.ne' hη.ne').ne' (by norm_num)
             have hefin : e ≠ ⊤ := by
               rw [he]; exact ENNReal.div_ne_top (ENNReal.mul_ne_top hpfin hηtop) (by norm_num)
             obtain ⟨T, -, hT⟩ := houtJ e hepos
             set C := ∑' k, R.P z {ω | extEpoch R.τ k ω ≤ ENNReal.ofReal (T + τ)} with hC
             have hCfin : C ≠ ⊤ := hC0 (T + τ)
             have hg : Tendsto (fun t : ℝ => C * μ (Set.Ioi (ENNReal.ofReal (t - T)))) atTop
                 (𝓝 0) := by
               simpa using ENNReal.Tendsto.const_mul (hnear T) (Or.inr hCfin)
             refine ⟨e, hepos, ?_⟩
             filter_upwards [hfirst.eventually (eventually_le_nhds hepos),
               hg.eventually (eventually_le_nhds hepos),
               eventually_ge_atTop (max T (m * (c + δ)))] with t hf hgt ht hle
             set V' := V (t - m * (c + δ)) (t - m * c + τ) with hV'
             have hpt : ∀ y, Φ t y ≤ J.indicator (fun _ => V') y + Jᶜ.indicator (fun _ => lam + e) y
                 + (Set.Ioi (ENNReal.ofReal (t - T))).indicator (fun _ => C) y := by
               intro y
               by_cases hyJ : y ∈ J
               · rw [Set.indicator_of_mem hyJ]
                 exact le_trans (hinJ t (le_trans (le_max_right _ _) ht) y hyJ)
                   (le_trans le_self_add le_self_add)
               · rw [Set.indicator_of_notMem hyJ, Set.indicator_of_mem (Set.mem_compl hyJ), zero_add]
                 rcases hnearΦ T t y with h | h
                 · by_cases hy : y ∈ Set.Ioi (ENNReal.ofReal (t - T))
                   · rw [Set.indicator_of_mem hy]; exact le_trans h le_add_self
                   · rw [Set.mem_Ioi, not_lt] at hy
                     exact le_trans (hT t (le_trans (le_max_left _ _) ht) y hy) le_self_add
                 · exact le_trans (hT t (le_trans (le_max_left _ _) ht) y h) le_self_add
             have hJmeas : MeasurableSet J := measurableSet_Icc
             have hint : ∫⁻ y, Φ t y ∂μ ≤ V' * p + (lam + e) * (1 - p) + e := by
               calc ∫⁻ y, Φ t y ∂μ ≤ ∫⁻ y, (J.indicator (fun _ => V') y
                     + Jᶜ.indicator (fun _ => lam + e) y
                     + (Set.Ioi (ENNReal.ofReal (t - T))).indicator (fun _ => C) y) ∂μ :=
                     lintegral_mono hpt
                 _ = V' * p + (lam + e) * (1 - p) + C * μ (Set.Ioi (ENNReal.ofReal (t - T))) := by
                     rw [lintegral_add_left (f := fun y => J.indicator (fun _ => V') y
                         + Jᶜ.indicator (fun _ => lam + e) y) (by
                         exact (measurable_const.indicator hJmeas).add
                           (measurable_const.indicator hJmeas.compl)),
                       lintegral_add_left (f := fun y => J.indicator (fun _ => V') y)
                         (measurable_const.indicator hJmeas),
                       lintegral_indicator hJmeas, lintegral_indicator hJmeas.compl,
                       lintegral_indicator measurableSet_Ioi, setLIntegral_const,
                       setLIntegral_const, setLIntegral_const, prob_compl_eq_one_sub hJmeas]
                 _ ≤ _ := by gcongr
             have hchain : lam - e ≤ e + (V' * p + (lam + e) * (1 - p) + e) :=
               hle.trans ((hfub t).trans (add_le_add hf hint))
             by_cases hV'top : V' = ⊤
             · rw [hV'top]; exact le_top
             by_cases hηl : η ≤ lam
             swap
             · rw [tsub_eq_zero_of_le (not_le.mp hηl).le]; exact bot_le
             have hRfin : e + (V' * p + (lam + e) * (1 - p) + e) ≠ ⊤ := by
               refine ENNReal.add_ne_top.mpr ⟨hefin, ENNReal.add_ne_top.mpr ⟨
                 ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hV'top hpfin, ENNReal.mul_ne_top
                   (ENNReal.add_ne_top.mpr ⟨hlamtop, hefin⟩) (ENNReal.sub_ne_top ENNReal.one_ne_top)⟩,
                 hefin⟩⟩
             have hreal := ENNReal.toReal_mono hRfin hchain
             have hlow := ENNReal.le_toReal_sub (a := lam) hefin
             have h1p : (1 - p).toReal = 1 - p.toReal := by
               rw [ENNReal.toReal_sub_of_le hp1 ENNReal.one_ne_top, ENNReal.toReal_one]
             rw [ENNReal.toReal_add hefin (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨
                 ENNReal.mul_ne_top hV'top hpfin, ENNReal.mul_ne_top
                   (ENNReal.add_ne_top.mpr ⟨hlamtop, hefin⟩) (ENNReal.sub_ne_top ENNReal.one_ne_top)⟩,
                 hefin⟩),
               ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hV'top hpfin,
                 ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨hlamtop, hefin⟩)
                   (ENNReal.sub_ne_top ENNReal.one_ne_top)⟩) hefin,
               ENNReal.toReal_add (ENNReal.mul_ne_top hV'top hpfin) (ENNReal.mul_ne_top
                   (ENNReal.add_ne_top.mpr ⟨hlamtop, hefin⟩) (ENNReal.sub_ne_top ENNReal.one_ne_top)),
               ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_add hlamtop hefin, h1p] at hreal
             have hE : e.toReal = p.toReal * η.toReal / 4 := by
               rw [he, ENNReal.toReal_div, ENNReal.toReal_mul]; norm_num
             have hP0 : 0 < p.toReal := ENNReal.toReal_pos hμJ.ne' hpfin
             have hP1 : p.toReal ≤ 1 := by
               have := ENNReal.toReal_mono ENNReal.one_ne_top hp1; simpa using this
             have hkey : lam.toReal - η.toReal ≤ V'.toReal := by
               have hm : 0 ≤ p.toReal * (η.toReal - e.toReal + V'.toReal - lam.toReal) := by
                 nlinarith
               have h2 : 0 ≤ η.toReal - e.toReal + V'.toReal - lam.toReal := by
                 by_contra hneg
                 push_neg at hneg
                 have := mul_neg_of_pos_of_neg hP0 hneg
                 linarith
               have : 0 ≤ e.toReal := ENNReal.toReal_nonneg
               linarith
             rw [← ENNReal.toReal_le_toReal (ENNReal.sub_ne_top hlamtop) hV'top,
               ENNReal.toReal_sub_of_le hηl hlamtop]
             exact hkey
           -- (B) maximality: a near-limsup window forces near-limsup windows m cycles earlier
           have hB : ∀ (N : ℕ) (c δ : ℝ), 0 < c → 0 < δ →
               0 < R.F (Set.Icc (ENNReal.ofReal c) (ENNReal.ofReal (c + δ))) →
               ∀ η : ENNReal, 0 < η → ∃ ε : ENNReal, 0 < ε ∧ ∀ᶠ t : ℝ in atTop,
                 lam - ε ≤ V t (t + τ) → ∀ m : ℕ, m ≤ N →
                   lam - η ≤ V (t - m * (c + δ)) (t - m * c + τ) := by
             intro N c δ hc hδ hF η hη
             induction N with
             | zero =>
               obtain ⟨ε, hε, hev⟩ := hB1 0 c δ hc hδ hF η hη
               refine ⟨ε, hε, ?_⟩
               filter_upwards [hev] with t ht hle m hm
               obtain rfl : m = 0 := by omega
               exact ht hle
             | succ N ih =>
               obtain ⟨ε1, hε1, hev1⟩ := ih
               obtain ⟨ε2, hε2, hev2⟩ := hB1 (N + 1) c δ hc hδ hF η hη
               refine ⟨min ε1 ε2, lt_min hε1 hε2, ?_⟩
               filter_upwards [hev1, hev2] with t ht1 ht2 hle m hm
               rcases Nat.lt_or_ge m (N + 1) with h | h
               · exact ht1 ((tsub_le_tsub_left (min_le_left _ _) _).trans hle) m (by omega)
               · obtain rfl : m = N + 1 := by omega
                 exact ht2 ((tsub_le_tsub_left (min_le_right _ _) _).trans hle)
           have hlam0 : lam = 0 := by
             by_contra hne
             have hlampos : 0 < lam := pos_iff_ne_zero.mpr hne
             have hlamtop : lam ≠ ⊤ := by
               have : lam ≤ (r τ)⁻¹ := by
                 rw [hlam]
                 refine limsup_le_of_le (by isBoundedDefault) ?_
                 filter_upwards [eventually_ge_atTop 0] with t ht
                 exact hbound t ht
               exact ne_top_of_le_ne_top (ENNReal.inv_ne_top.mpr (hrpos τ).ne') this
             obtain ⟨b, B, hb, hbB', hFbB⟩ := hbB
             set L : ℕ := ⌈2 * τ / b⌉₊ + 1 with hL
             have hLb : 2 * τ ≤ L * b := by
               have h1 : 2 * τ / b ≤ ⌈2 * τ / b⌉₊ := Nat.le_ceil _
               rw [div_le_iff₀ hb] at h1
               have h2 : ((⌈2 * τ / b⌉₊ : ℕ) : ℝ) ≤ (L : ℝ) := by rw [hL]; push_cast; linarith
               nlinarith
             set K : ℝ := L * (B + 1) with hK
             have hKpos : 0 < K := by
               have : (1:ℝ) ≤ L := by rw [hL]; push_cast; linarith [(Nat.cast_nonneg (⌈2 * τ / b⌉₊) : (0:ℝ) ≤ _)]
               rw [hK]; nlinarith
             obtain ⟨M, hM⟩ := ((hdiv K hKpos).eventually
               (lt_mem_nhds (a := 3 * lam⁻¹) (ENNReal.mul_lt_top (by norm_num)
                 (ENNReal.inv_lt_top.mpr hlampos)))).exists
             set δ : ℝ := min 1 (τ / (M * L + 1)) with hδ
             have hMLpos : (0:ℝ) < M * L + 1 := by positivity
             have hδpos : 0 < δ := lt_min one_pos (div_pos hτ hMLpos)
             have hδ1 : δ ≤ 1 := min_le_left _ _
             have hδτ : (M * L : ℝ) * δ ≤ τ := by
               have : δ ≤ τ / (M * L + 1) := min_le_right _ _
               rw [le_div_iff₀ hMLpos] at this
               nlinarith
             obtain ⟨c, hbc, hcB, hFc⟩ := hloc b B δ hb hδpos hFbB
             have hcpos : 0 < c := lt_of_lt_of_le hb hbc
             obtain ⟨ε, hεpos, hεev⟩ := hB (M * L) c δ hcpos hδpos hFc (lam / 2)
               (ENNReal.half_pos hne)
             have hfreq : ∃ᶠ t : ℝ in atTop, lam - ε < V t (t + τ) :=
               frequently_lt_of_lt_limsup (by isBoundedDefault)
                 (ENNReal.sub_lt_self hlamtop hne hεpos.ne')
             obtain ⟨t, ht1, ht2, ht3⟩ := (hfreq.and_eventually (hεev.and
               (eventually_ge_atTop ((M * L : ℝ) * (c + δ))))).exists
             have hW := ht2 ht1.le
             have hsumA := hA (t + τ) M (fun j => t - (j * L : ℕ) * (c + δ))
               (fun j => t - (j * L : ℕ) * c + τ) ?_ ?_
             rotate_left
             · intro j hj
               constructor
               · have : ((j * L : ℕ) : ℝ) ≤ M * L := by
                   push_cast
                   exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj.le) (Nat.cast_nonneg _)
                 nlinarith
               · have : (0:ℝ) ≤ ((j * L : ℕ) : ℝ) * c := by positivity
                 linarith
             · intro i j hij hjM
               show t - ((j * L : ℕ) : ℝ) * c + τ ≤ t - ((i * L : ℕ) : ℝ) * (c + δ)
               push_cast
               have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
               have hiM : (i : ℝ) ≤ M := by exact_mod_cast (hij.trans hjM).le
               have hL0 : (0:ℝ) ≤ L := Nat.cast_nonneg _
               have h1 : (i : ℝ) * L * δ ≤ τ := by
                 calc (i : ℝ) * L * δ ≤ M * L * δ := by
                       apply mul_le_mul_of_nonneg_right _ hδpos.le
                       exact mul_le_mul_of_nonneg_right hiM hL0
                   _ ≤ τ := hδτ
               have h2 : 2 * τ ≤ L * c := le_trans hLb (mul_le_mul_of_nonneg_left hbc hL0)
               have h3 : (L : ℝ) * c ≤ ((j : ℝ) - i) * L * c := by
                 have : (1:ℝ) ≤ (j : ℝ) - i := by linarith
                 have : (0:ℝ) ≤ L * c := by positivity
                 nlinarith
               nlinarith
             have hle : (∑ j ∈ Finset.range M, r (j * K + τ)) * (lam / 2) ≤ 1 := by
               refine le_trans ?_ hsumA
               rw [Finset.sum_mul]
               refine Finset.sum_le_sum (fun j hj => ?_)
               have hjM : j * L ≤ M * L :=
                 Nat.mul_le_mul_right _ (Finset.mem_range.mp hj).le
               refine mul_le_mul' ?_ ?_
               · show R.F _ ≤ R.F _
                 apply measure_mono
                 apply Set.Ioi_subset_Ioi
                 apply ENNReal.ofReal_le_ofReal
                 push_cast
                 have : (j : ℝ) * L * (c + δ) ≤ j * K := by
                   rw [hK, ← mul_assoc]
                   apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
                 linarith
               · have := hW (j * L) hjM
                 calc lam / 2 = lam - lam / 2 := by
                       rw [ENNReal.sub_half hlamtop]
                   _ ≤ _ := this
             have h3 : 3 * lam⁻¹ < (lam / 2)⁻¹ :=
               lt_of_lt_of_le hM ((ENNReal.le_inv_iff_mul_le).mpr hle)
             rw [ENNReal.inv_div (Or.inl (by norm_num)) (Or.inl (by norm_num)), div_eq_mul_inv] at h3
             exact absurd h3 (not_lt.mpr (by gcongr; norm_num))
           have hV : Tendsto (fun t : ℝ => V t (t + τ)) atTop (𝓝 0) :=
             tendsto_of_le_liminf_of_limsup_le bot_le hlam0.le
           refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hV
             (Eventually.of_forall (fun _ => bot_le)) ?_
           refine Eventually.of_forall (fun t => ?_)
           calc
             _ = R.P z (⋃ n, {ω | ENNReal.ofReal t < extEpoch R.τ n ω ∧
                  extEpoch R.τ n ω ≤ ENNReal.ofReal (t + τ)}) := by
                congr 1; ext ω; simp
             _ ≤ _ := measure_iUnion_le _
         · -- defective cycle law: only finitely many finite epochs
          have hp : R.F (Set.Iio ⊤) < 1 := by
            have := R.cycle_probability
            have h1 : R.F (Set.Iio ⊤) + R.F {⊤} = 1 := by
              rw [← measure_union (by
                rw [Set.disjoint_singleton_right]; simp) (measurableSet_singleton _)]
              have : Set.Iio (⊤ : ENNReal) ∪ {⊤} = Set.univ := by
                ext u; simp
              rw [this, measure_univ]
            have hqpos : 0 < R.F {⊤} := pos_iff_ne_zero.mpr hq
            have hfin : R.F (Set.Iio ⊤) ≠ ⊤ := measure_ne_top _ _
            calc R.F (Set.Iio ⊤) < R.F (Set.Iio ⊤) + R.F {⊤} := ENNReal.lt_add_right hfin hq
              _ = 1 := h1
          set p := R.F (Set.Iio ⊤) with hpdef
          have hFin : ∀ m : ℕ, R.P z (⋂ i ∈ Finset.Icc 1 m, {ω | R.τ i ω < ⊤}) = p ^ m := by
            intro m
            rw [(R.independent z).meas_biInter (S := Finset.Icc 1 m)
              (s := fun i => {ω | R.τ i ω < ⊤}) (fun i _ =>
                ⟨Set.Iio ⊤, measurableSet_Iio, rfl⟩)]
            rw [Finset.prod_congr rfl (g := fun _ => p)]
            · simp
            · intro i hi
              obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 :=
                ⟨i - 1, by have := (Finset.mem_Icc.mp hi).1; omega⟩
              rw [hpdef, ← R.cycle_law z j, Measure.map_apply (R.measurable _) measurableSet_Iio]
              rfl
          have hcover : ∀ (m : ℕ) (t : ℝ),
              {ω | ∃ n, ENNReal.ofReal t < extEpoch R.τ n ω ∧
                extEpoch R.τ n ω ≤ ENNReal.ofReal (t + τ)} ⊆
              (⋂ i ∈ Finset.Icc 1 m, {ω | R.τ i ω < ⊤}) ∪
                ⋃ n ∈ Finset.range m, {ω | ENNReal.ofReal t < extEpoch R.τ n ω ∧
                  extEpoch R.τ n ω < ⊤} := by
            intro m t ω hω
            obtain ⟨n, hn1, hn2⟩ := hω
            have hnt : extEpoch R.τ n ω < ⊤ := lt_of_le_of_lt hn2 ENNReal.ofReal_lt_top
            by_cases hnm : n < m
            · right
              simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_setOf_eq]
              exact ⟨n, hnm, hn1, hnt⟩
            · left
              simp only [Set.mem_iInter, Finset.mem_Icc, Set.mem_setOf_eq]
              intro i hi
              refine lt_of_le_of_lt ?_ hnt
              unfold extEpoch
              exact Finset.single_le_sum (f := fun i => R.τ i ω) (fun _ _ => bot_le)
                (Finset.mem_range.mpr (by omega))
          have htail : ∀ n, Tendsto (fun t : ℝ => R.P z {ω | ENNReal.ofReal t < extEpoch R.τ n ω ∧
                  extEpoch R.τ n ω < ⊤}) atTop (𝓝 0) := by
            intro n
            have hT := tendsto_measure_iInter_atTop (μ := R.P z)
              (s := fun t : ℝ => {ω | ENNReal.ofReal t < extEpoch R.τ n ω ∧ extEpoch R.τ n ω < ⊤})
              (fun t => ((measurableSet_lt measurable_const (hSmeas n)).inter
                (measurableSet_lt (hSmeas n) measurable_const)).nullMeasurableSet)
              (by
                intro a b hab ω hω
                exact ⟨lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hab) hω.1, hω.2⟩)
              ⟨0, measure_ne_top _ _⟩
            have hempty : (⋂ t : ℝ, {ω | ENNReal.ofReal t < extEpoch R.τ n ω ∧
                extEpoch R.τ n ω < ⊤}) = ∅ := by
              ext ω
              simp only [Set.mem_iInter, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
              intro hall
              have h0 := (hall 0).2
              have h1 := (hall (extEpoch R.τ n ω).toReal).1
              rw [ENNReal.ofReal_toReal h0.ne] at h1
              exact lt_irrefl _ h1
            rw [hempty, measure_empty] at hT
            exact hT
          show Tendsto (fun t : ℝ => R.P z {ω | ∃ n, ENNReal.ofReal t < extEpoch R.τ n ω ∧
                extEpoch R.τ n ω ≤ ENNReal.ofReal (t + τ)}) atTop (𝓝 0)
          · rw [ENNReal.tendsto_nhds_zero]
            intro δ hδ
            have hδ2 : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
            obtain ⟨m, hm⟩ := ((ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hp).eventually
              (gt_mem_nhds hδ2)).exists
            have hsum : Tendsto (fun t : ℝ => ∑ n ∈ Finset.range m,
                R.P z {ω | ENNReal.ofReal t < extEpoch R.τ n ω ∧ extEpoch R.τ n ω < ⊤})
                atTop (𝓝 0) := by
              simpa using tendsto_finset_sum (Finset.range m) (fun n _ => htail n)
            filter_upwards [hsum.eventually (gt_mem_nhds hδ2)] with t ht
            calc _ ≤ R.P z ((⋂ i ∈ Finset.Icc 1 m, {ω | R.τ i ω < ⊤}) ∪
                ⋃ n ∈ Finset.range m, {ω | ENNReal.ofReal t < extEpoch R.τ n ω ∧
                  extEpoch R.τ n ω < ⊤}) := measure_mono (hcover m t)
              _ ≤ R.P z (⋂ i ∈ Finset.Icc 1 m, {ω | R.τ i ω < ⊤}) + ∑ n ∈ Finset.range m,
                R.P z {ω | ENNReal.ofReal t < extEpoch R.τ n ω ∧ extEpoch R.τ n ω < ⊤} :=
                  (measure_union_le _ _).trans (add_le_add le_rfl (measure_biUnion_finset_le _ _))
              _ ≤ δ / 2 + δ / 2 := by rw [hFin]; exact add_le_add hm.le ht.le
              _ = δ := ENNReal.add_halves δ
        have hreal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hmain
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hreal ?_ ?_
        · exact Eventually.of_forall (fun t => ENNReal.toReal_nonneg)
        · filter_upwards [eventually_ge_atTop 0] with t ht
          exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (hsub t ht))
