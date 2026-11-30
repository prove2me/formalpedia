-- Prove2me | solution 1 for KellyLossNetworks.RevisedDual.Supplement.theorem_4_22
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T08:00:28.19848+00:00
-- url     : https://prove2.me/submissions/58fbd0ab-87ae-481f-9f27-13b4e22b3d53

import Definitions.hex_dd.hex_a9.Def_KellyLossNetworks_RevisedDual_Supplement_NetworkChains

open scoped NNReal ENNReal

open MeasureTheory

open KellyLossNetworks
open KellyLossNetworks.RevisedDual
open KellyLossNetworks.RevisedDual.Supplement
set_option maxHeartbeats 0

/-- Kelly (1991), Theorem 4.22, p. 350: full functional law of large
numbers and unique limiting flow for every convergent initial law.
**Formalization Note.** The finite process is the genuine route-count Markov chain, with
simultaneous release of all links held by each call. Path-law convergence uses the J1
bounded-continuous-test characterization. The ODE is in integral form; the limit has
continuous paths. Fixed route/trial parameters are independent of J. Small J outside the
network's sampling domain are irrelevant to the limit. -/
theorem solution (C : ℕ) (nu : ℝ) (hnu : 0 ≤ nu)
    (P : (J : ℕ) → Measure (RBMSensitivity.Cadlag (NetworkState J C (alternativeRoutes J))))
    (hP : ∀ J, 3 ≤ J → RandomRateChain (P J) (networkGenerator (alternativeArrival J C 0 1 nu)))
    (rho : Measure (Fin (C+1) → ℝ)) [IsProbabilityMeasure rho]
    (hrho : rho (simplex C) = 1)
    (hinit : WeakInitial (fun J => (empiricalLaw (P J)).map (fun x => x 0)) rho) :
    ∃ F : (Fin (C+1) → ℝ) → (ℝ≥0 → (Fin (C+1) → ℝ)),
      Measurable F ∧
      (∀ z ∈ simplex C,
        FluidSolution (trunkBirth C 0 1 nu) z (F z) ∧
        ∀ x, FluidSolution (trunkBirth C 0 1 nu) z x → x = F z) ∧
      WeakJ1 (fun J => empiricalLaw (P J)) (rho.map F) := by
        classical
        have LAglob : ∀ (C : ℕ) (v : (Fin (C+1) → ℝ) → (Fin (C+1) → ℝ)) (K M : ℝ≥0),
            LipschitzWith K v → (∀ x, ‖v x‖ ≤ M) →
            ∀ z, ∃ φ : ℝ → (Fin (C+1) → ℝ), φ 0 = z ∧
              ∀ t, 0 ≤ t → HasDerivWithinAt φ (v (φ t)) (Set.Ici 0) t := by
          clear * -
          intro C v K M hK hM z
          have hloc : ∀ N : ℕ, ∃ α : ℝ → (Fin (C+1) → ℝ), α 0 = z ∧
              ∀ t ∈ Set.Icc (0:ℝ) N, HasDerivWithinAt α (v (α t)) (Set.Icc 0 (N:ℝ)) t := by
            intro N
            have hpl : IsPicardLindelof (fun _ : ℝ => v) (tmin := 0) (tmax := (N:ℝ)) ⟨0, by simp⟩ z (M * N) 0 M K :=
              { lipschitzOnWith := fun t _ => hK.lipschitzOnWith
                continuousOn := fun x _ => continuousOn_const
                norm_le := fun t _ x _ => hM x
                mul_max_le := by simp }
            obtain ⟨α, h0, h1⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
            exact ⟨α, h0, h1⟩
          choose α hα0 hα using hloc
          have hagree : ∀ N N' : ℕ, N ≤ N' → Set.EqOn (α N) (α N') (Set.Icc 0 (N:ℝ)) := by
            intro N N' hNN
            have hNN' : (N:ℝ) ≤ N' := by exact_mod_cast hNN
            have hder : ∀ N'' : ℕ, N ≤ N'' → ∀ t ∈ Set.Ico (0:ℝ) N, HasDerivWithinAt (α N'') (v (α N'' t)) (Set.Ici t) t := by
              intro N'' h t ht
              have h' : (N:ℝ) ≤ N'' := by exact_mod_cast h
              refine (hα N'' t ⟨ht.1, ht.2.le.trans h'⟩).mono_of_mem_nhdsWithin ?_
              have : Set.Icc t (N'':ℝ) ∈ nhdsWithin t (Set.Ici t) := Icc_mem_nhdsGE (ht.2.trans_le h')
              exact Filter.mem_of_superset this (Set.Icc_subset_Icc_left ht.1)
            have hcont : ∀ N'' : ℕ, N ≤ N'' → ContinuousOn (α N'') (Set.Icc 0 (N:ℝ)) := by
              intro N'' h t ht
              have h' : (N:ℝ) ≤ N'' := by exact_mod_cast h
              exact ((hα N'' t ⟨ht.1, ht.2.trans h'⟩).continuousWithinAt).mono (Set.Icc_subset_Icc_right h')
            exact ODE_solution_unique (v := fun _ => v) (K := K) (fun _ => hK) (hcont N le_rfl) (hder N le_rfl)
              (hcont N' hNN) (hder N' hNN) (by rw [hα0, hα0])
          refine ⟨fun t => α (⌊t⌋₊ + 1) t, by simp [hα0], ?_⟩
          intro t ht
          have hlt : t < (⌊t⌋₊ + 1 : ℕ) := by push_cast; exact Nat.lt_floor_add_one t
          set N := ⌊t⌋₊ + 1 with hN
          have hEq : Set.EqOn (fun t => α (⌊t⌋₊ + 1) t) (α N) (Set.Icc 0 (N:ℝ)) := by
            intro u hu
            have hu1 : u ∈ Set.Icc (0:ℝ) (⌊u⌋₊ + 1 : ℕ) := ⟨hu.1, by push_cast; exact (Nat.lt_floor_add_one u).le⟩
            rcases le_total (⌊u⌋₊ + 1) N with h | h
            · exact hagree _ _ h hu1
            · exact (hagree _ _ h hu).symm
          have h1 := (hα N t ⟨ht, hlt.le⟩).congr hEq (hEq ⟨ht, hlt.le⟩)
          refine h1.mono_of_mem_nhdsWithin ?_
          rw [← Set.Ici_inter_Iic]
          exact Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hlt))
        have LAabel : ∀ (C : ℕ) (d : Fin (C+1) → ℝ),
            (∀ n : Fin C, ∑ m ∈ Finset.univ.filter (fun m : Fin (C+1) => m.val ≤ n.val), d m = 0) →
            ∑ m, d m = 0 → d = 0 := by
          clear * -
          intro C d h1 h2
          have key : ∀ k : ℕ, ∀ m : Fin (C+1), m.val = k → d m = 0 := by
            intro k
            induction k using Nat.strong_induction_on with
            | _ k ih =>
              intro m hm
              have hsum : ∑ i ∈ Finset.univ.filter (fun i : Fin (C+1) => i.val ≤ m.val), d i = 0 := by
                by_cases hmC : m.val < C
                · exact h1 ⟨m.val, hmC⟩
                · rw [Finset.filter_true_of_mem]
                  · exact h2
                  · intro i _
                    have := i.isLt
                    omega
              rw [Finset.sum_eq_single m] at hsum
              · exact hsum
              · intro i hi hne
                have hi' : i.val ≤ m.val := by simpa using hi
                have : i.val ≠ m.val := fun h => hne (Fin.ext h)
                exact ih i.val (by omega) i rfl
              · intro h
                simp at h
          funext m
          exact key m.val m rfl
        have LA : ∀ (C : ℕ) (nu : ℝ), 0 ≤ nu →
            ∃ F : (Fin (C+1) → ℝ) → (ℝ≥0 → (Fin (C+1) → ℝ)),
              (∀ z, Continuous (F z)) ∧
              (∃ L : ℝ, 0 ≤ L ∧ ∀ z w t, dist (F z t) (F w t) ≤ Real.exp (L * t) * dist z w) ∧
              (∀ z ∈ simplex C,
                FluidSolution (trunkBirth C 0 1 nu) z (F z) ∧
                ∀ x, FluidSolution (trunkBirth C 0 1 nu) z x → x = F z) := by
          clear * - LAglob LAabel
          intro C nu hnu
          obtain ⟨D, hD⟩ : ∃ D : (Fin (C+1) → ℝ) → Fin C → ℝ, D = fun x n =>
            ((n.val + 1 : ℕ) : ℝ) * x n.succ - trunkBirth C 0 1 nu x n * x n.castSucc := ⟨_, rfl⟩
          obtain ⟨b, hb⟩ : ∃ b : (Fin (C+1) → ℝ) → (Fin (C+1) → ℝ), b = fun x m =>
            ∑ n : Fin C, D x n * ((if n.castSucc = m then 1 else 0) - (if n.succ = m then 1 else 0)) := ⟨_, rfl⟩
          obtain ⟨p, hp⟩ : ∃ p : (Fin (C+1) → ℝ) → (Fin (C+1) → ℝ), p = fun x m => max 0 (min 1 (x m)) := ⟨_, rfl⟩
          have hB : ∀ x n, trunkBirth C 0 1 nu x n = nu + 2 * nu * x (Fin.last C) *
              ∑ m ∈ Finset.univ.filter (fun m : Fin (C+1) => m.val < C), x m := by
            intro x n
            simp [trunkBirth, n.isLt]
          have hDc : ContDiff ℝ 1 b := by
            subst hb hD
            simp only [hB]
            fun_prop
          -- box
          have hbox : IsCompact (Set.Icc (0 : Fin (C+1) → ℝ) 1) := isCompact_Icc
          have hpbox : ∀ x, p x ∈ Set.Icc (0 : Fin (C+1) → ℝ) 1 := by
            intro x
            subst hp
            exact ⟨fun m => by simp, fun m => by simp⟩
          have hpl : LipschitzWith 1 p := by
            refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
            rw [dist_pi_le_iff (by positivity)]
            intro m
            have h1 : LipschitzWith 1 (fun x : Fin (C+1) → ℝ => x m) := LipschitzWith.eval m
            have := (h1.const_min 1).const_max 0
            subst hp
            refine (this.dist_le_mul x y).trans (le_of_eq rfl)
          obtain ⟨K, hK⟩ := (hDc.locallyLipschitz).locallyLipschitzOn (s := Set.Icc (0 : Fin (C+1) → ℝ) 1) |>.exists_lipschitzOnWith_of_compact hbox
          obtain ⟨M0, hM0⟩ := hbox.exists_bound_of_continuousOn hDc.continuous.continuousOn
          have hvl : LipschitzWith K (fun x => b (p x)) := by
            have := hK.comp (hpl.lipschitzOnWith (s := Set.univ)) (fun x _ => hpbox x)
            rw [mul_one, lipschitzOnWith_univ] at this
            exact this
          have hvb : ∀ x, ‖b (p x)‖ ≤ (Real.toNNReal M0 : ℝ) := by
            intro x
            exact (hM0 _ (hpbox x)).trans (Real.le_coe_toNNReal _)
          choose φ hφ0 hφ using LAglob C (fun x => b (p x)) K (Real.toNNReal M0) hvl hvb
          have hφIci : ∀ z t, 0 ≤ t → HasDerivWithinAt (φ z) (b (p (φ z t))) (Set.Ici t) t :=
            fun z t ht => (hφ z t ht).mono (Set.Ici_subset_Ici.2 ht)
          have hφc : ∀ z, ContinuousOn (φ z) (Set.Ici 0) := fun z t ht => (hφ z t ht).continuousWithinAt
          have hpsimp : ∀ x ∈ simplex C, p x = x := by
            intro x hx
            subst hp
            funext m
            have h1 : x m ≤ 1 := by
              rw [← hx.2]
              exact Finset.single_le_sum (f := x) (fun i _ => hx.1 i) (Finset.mem_univ m)
            simp [hx.1 m, h1]
          -- cumulative sums of b
          have hcum : ∀ x (n : Fin C), ∑ m ∈ Finset.univ.filter (fun m : Fin (C+1) => m.val ≤ n.val), b x m = D x n := by
            intro x n
            subst hb
            simp only
            rw [Finset.sum_comm, Finset.sum_eq_single n]
            · rw [← Finset.mul_sum, Finset.sum_sub_distrib]
              simp
            · intro k _ hkn
              rw [← Finset.mul_sum, Finset.sum_sub_distrib]
              simp only [Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc, Fin.val_succ]
              have : k.val ≠ n.val := fun h => hkn (Fin.ext h)
              by_cases h : k.val ≤ n.val
              · have h2 : k.val + 1 ≤ n.val := by omega
                simp [h, h2]
              · have h2 : ¬ k.val + 1 ≤ n.val := by omega
                simp [h, h2]
            · simp
          have htot : ∀ x, ∑ m, b x m = 0 := by
            intro x
            subst hb
            simp only
            rw [Finset.sum_comm]
            apply Finset.sum_eq_zero
            intro n _
            rw [← Finset.mul_sum, Finset.sum_sub_distrib]
            simp
          have hBnn : ∀ x n, 0 ≤ trunkBirth C 0 1 nu (p x) n := by
            intro x n
            rw [hB]
            have h1 : ∀ m, 0 ≤ p x m := fun m => (hpbox x).1 m
            have h2 := h1 (Fin.last C)
            have h3 : 0 ≤ ∑ m ∈ Finset.univ.filter (fun m : Fin (C+1) => m.val < C), p x m :=
              Finset.sum_nonneg (fun m _ => h1 m)
            positivity
          have hbnn : ∀ x m, x m ≤ 0 → 0 ≤ b (p x) m := by
            intro x m hm
            have hpm : p x m = 0 := by
              subst hp
              simp only
              rw [min_eq_right (by linarith), max_eq_left hm]
            have h1 : ∀ m, 0 ≤ p x m := fun m => (hpbox x).1 m
            subst hb
            apply Finset.sum_nonneg
            intro n _
            have hBn := hBnn x n
            have ha := h1 n.succ
            have hc := h1 n.castSucc
            have hDx : D (p x) n = ((n.val + 1 : ℕ) : ℝ) * p x n.succ - trunkBirth C 0 1 nu (p x) n * p x n.castSucc := by
              rw [hD]
            by_cases e1 : n.castSucc = m
            · have e2 : ¬ n.succ = m := by
                intro h
                have := congrArg Fin.val (e1.trans h.symm)
                simp at this
              rw [if_pos e1, if_neg e2, hDx, e1, hpm]
              have := mul_nonneg (Nat.cast_nonneg (α := ℝ) (n.val+1)) ha
              linarith
            · by_cases e2 : n.succ = m
              · rw [if_neg e1, if_pos e2, hDx, e2, hpm]
                have := mul_nonneg hBn hc
                linarith
              · simp [e1, e2]
          have hcoord : ∀ z m t, 0 ≤ t → HasDerivWithinAt (fun s => φ z s m) (b (p (φ z t)) m) (Set.Ici 0) t :=
            fun z m t ht => hasDerivWithinAt_pi.1 (hφ z t ht) m
          have hcoordAt : ∀ z m t, 0 < t → HasDerivAt (fun s => φ z s m) (b (p (φ z t)) m) t :=
            fun z m t ht => (hcoord z m t ht.le).hasDerivAt (Ici_mem_nhds ht)
          have hcoordc : ∀ z m, ContinuousOn (fun s => φ z s m) (Set.Ici 0) :=
            fun z m t ht => (hcoord z m t ht).continuousWithinAt
          -- square of negative part
          have hsq : ∀ y : ℝ, HasDerivAt (fun u : ℝ => (min u 0)^2) (2 * min y 0) y := by
            intro y
            rcases lt_trichotomy y 0 with h | h | h
            · have h1 : HasDerivAt (fun u : ℝ => u^2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
              rw [min_eq_left h.le]
              refine h1.congr_of_eventuallyEq ?_
              filter_upwards [Iio_mem_nhds h] with u hu
              rw [min_eq_left (le_of_lt hu)]
            · subst h
              rw [min_self, mul_zero, hasDerivAt_iff_isLittleO]
              have : (fun x' : ℝ => x' ^ 2) =o[nhds 0] (fun x' => x') := by
                simpa using (Asymptotics.isLittleO_pow_id (𝕜 := ℝ) (n := 2) (by norm_num))
              refine Asymptotics.IsBigO.trans_isLittleO ?_ (by simpa using this)
              refine Asymptotics.isBigO_of_le _ ?_
              intro u
              rcases le_total u 0 with h | h
              · simp [min_eq_left h]
              · simp [min_eq_right h, sq_nonneg]
            · rw [min_eq_right h.le, mul_zero]
              refine (hasDerivAt_const y (0:ℝ)).congr_of_eventuallyEq ?_
              filter_upwards [Ioi_mem_nhds h] with u hu
              rw [min_eq_right (le_of_lt hu)]; simp
          have hinv : ∀ z ∈ simplex C, ∀ t, 0 ≤ t → φ z t ∈ simplex C := by
            intro z hz t ht
            constructor
            · intro m
              have hanti : AntitoneOn (fun s => (min (φ z s m) 0)^2) (Set.Ici 0) := by
                have hder : ∀ s, 0 < s → HasDerivAt (fun s => (min (φ z s m) 0)^2) (2 * min (φ z s m) 0 * b (p (φ z s)) m) s :=
                  fun s hs => HasDerivAt.comp s (h₂ := fun u : ℝ => (min u 0)^2) (hsq (φ z s m)) (hcoordAt z m s hs)
                apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
                · exact (ContinuousOn.inf (hcoordc z m) continuousOn_const).pow 2
                · intro s hs
                  rw [interior_Ici] at hs
                  exact (hder s hs).differentiableAt.differentiableWithinAt
                · intro s hs
                  rw [interior_Ici] at hs
                  rw [(hder s hs).deriv]
                  rcases le_total (φ z s m) 0 with h | h
                  · rw [min_eq_left h]
                    have := hbnn _ _ h
                    nlinarith
                  · rw [min_eq_right h]; simp
              have h0 := hanti (Set.self_mem_Ici) (show t ∈ Set.Ici (0:ℝ) from ht) ht
              simp only [hφ0] at h0
              rw [min_eq_right (hz.1 m)] at h0
              have h1 : min (φ z t m) 0 = 0 := by
                have : (min (φ z t m) 0)^2 = 0 := le_antisymm (by simpa using h0) (sq_nonneg _)
                exact pow_eq_zero_iff (two_ne_zero) |>.1 this
              exact min_eq_right_iff.1 h1
            · have hconst : ∀ s ∈ Set.Icc 0 t, (fun s => ∑ m, φ z s m) s = (fun s => ∑ m, φ z s m) 0 := by
                apply constant_of_has_deriv_right_zero
                · exact (continuousOn_finsetSum _ (fun m _ => hcoordc z m)).mono Set.Icc_subset_Ici_self
                · intro s hs
                  have := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun m _ => (hcoord z m s hs.1).mono (Set.Ici_subset_Ici.2 hs.1))
                  rw [htot] at this
                  exact this
              have := hconst t ⟨ht, le_rfl⟩
              simp only [hφ0] at this
              rw [this, hz.2]
          refine ⟨fun z t => φ z t, ?_, ⟨K, K.2, ?_⟩, ?_⟩
          · intro z
            exact (hφc z).comp_continuous NNReal.continuous_coe (fun t => t.2)
          · intro z w t
            have := dist_le_of_trajectories_ODE (v := fun _ x => b (p x)) (K := K) (f := φ z) (g := φ w) (a := 0) (b := t)
              (δ := dist z w) (fun _ => hvl) ((hφc z).mono Set.Icc_subset_Ici_self) (fun s hs => hφIci z s hs.1)
              ((hφc w).mono Set.Icc_subset_Ici_self) (fun s hs => hφIci w s hs.1) (by rw [hφ0, hφ0]) t ⟨t.2, le_rfl⟩
            rw [sub_zero, mul_comm] at this
            exact this
          · intro z hz
            have hFl : FluidSolution (trunkBirth C 0 1 nu) z (fun t : ℝ≥0 => φ z t) := by
              refine ⟨(hφc z).comp_continuous NNReal.continuous_coe (fun t => t.2), by simpa using hφ0 z,
                fun t => hinv z hz t t.2, ?_⟩
              intro n t
              have hc : Continuous (fun u : ℝ => D (φ z (Real.toNNReal u : ℝ)) n) := by
                have h1 : Continuous (fun u : ℝ => φ z (Real.toNNReal u : ℝ)) :=
                  (hφc z).comp_continuous (by fun_prop) (fun t => (Real.toNNReal t).2)
                have h2 : ∀ m, Continuous (fun u : ℝ => φ z (Real.toNNReal u : ℝ) m) := fun m => (continuous_apply m).comp h1
                subst hD
                simp only [hB]
                have h3 : Continuous (fun u : ℝ => ∑ m ∈ Finset.univ.filter (fun m : Fin (C+1) => m.val < C), φ z (Real.toNNReal u : ℝ) m) :=
                  continuous_finsetSum _ (fun m _ => h2 m)
                exact (continuous_const.mul (h2 _)).sub ((continuous_const.add ((continuous_const.mul (h2 _)).mul h3)).mul (h2 _))
              have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (a := (0:ℝ)) (b := t)
                (f := fun s => ∑ m ∈ Finset.univ.filter (fun m : Fin (C+1) => m.val ≤ n.val), φ z s m)
                (f' := fun u : ℝ => D (φ z (Real.toNNReal u : ℝ)) n) t.2
                ((continuousOn_finsetSum _ (fun m _ => hcoordc z m)).mono Set.Icc_subset_Ici_self)
                (by
                  intro s hs
                  have h := HasDerivAt.fun_sum (u := Finset.univ.filter (fun m : Fin (C+1) => m.val ≤ n.val)) (fun m _ => (hcoordAt z m s hs.1))
                  rw [hcum, hpsimp _ (hinv z hz s hs.1.le)] at h
                  rw [Real.coe_toNNReal s hs.1.le]
                  exact h)
                (hc.intervalIntegrable _ _)
              rw [hφ0] at hft
              subst hD
              linarith [hft]
            refine ⟨hFl, ?_⟩
            intro x hx
            obtain ⟨hxc, hx0, hxs, hxi⟩ := hx
            obtain ⟨g, hg⟩ : ∃ g : ℝ → (Fin (C+1) → ℝ), g = fun u => x (Real.toNNReal u) := ⟨_, rfl⟩
            have hgc : Continuous g := by subst hg; fun_prop
            have hgs : ∀ u, g u ∈ simplex C := by intro u; subst hg; exact hxs _
            have hbgc : Continuous (fun u => b (g u)) := hDc.continuous.comp hgc
            have hgint : ∀ t, 0 ≤ t → g t = z + ∫ u in (0:ℝ)..t, b (g u) := by
              intro t ht
              have hcomp : ∀ m, (∫ u in (0:ℝ)..t, b (g u)) m = ∫ u in (0:ℝ)..t, b (g u) m := by
                intro m
                have := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (C+1) => ℝ) m).intervalIntegral_comp_comm
                  (hbgc.intervalIntegrable (μ := volume) 0 t)
                exact this.symm
              have hbm : ∀ m, Continuous (fun u => b (g u) m) := fun m => (continuous_apply m).comp hbgc
              have hd := LAabel C (fun m => g t m - (z m + ∫ u in (0:ℝ)..t, b (g u) m)) ?_ ?_
              · funext m
                have := congrFun hd m
                simp only [Pi.zero_apply] at this
                rw [Pi.add_apply, hcomp]
                linarith
              · intro n
                rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← intervalIntegral.integral_finsetSum (fun m _ => (hbm m).intervalIntegrable _ _)]
                simp only [hcum]
                have := hxi n (Real.toNNReal t)
                rw [Real.coe_toNNReal t ht] at this
                rw [hg, hD]
                simp only
                rw [this]
                ring
              · rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← intervalIntegral.integral_finsetSum (fun m _ => (hbm m).intervalIntegrable _ _)]
                simp only [htot]
                rw [(hgs t).2, hz.2]
                simp
            have hgder : ∀ t, 0 ≤ t → HasDerivWithinAt g (b (p (g t))) (Set.Ici t) t := by
              intro t ht
              rw [hpsimp _ (hgs t)]
              have h1 : HasDerivAt (fun s => z + ∫ u in (0:ℝ)..s, b (g u)) (b (g t)) t :=
                ((hbgc.integral_hasStrictDerivAt 0 t).hasDerivAt).const_add z
              exact h1.hasDerivWithinAt.congr (fun s hs => hgint s (ht.trans hs)) (hgint t ht)
            funext t
            have hu := ODE_solution_unique (v := fun _ x => b (p x)) (K := K) (f := g) (g := φ z) (a := 0) (b := t)
              (fun _ => hvl) hgc.continuousOn (fun s hs => hgder s hs.1)
              ((hφc z).mono Set.Icc_subset_Ici_self) (fun s hs => hφIci z s hs.1)
              (by rw [hφ0, hg]; simpa using hx0) (⟨t.2, le_rfl⟩ : (t:ℝ) ∈ Set.Icc (0:ℝ) t)
            rw [hg] at hu
            simpa using hu
        have LB1a : ∀ (S : Type) [Fintype S] [DecidableEq S] (A : Matrix S S ℝ) (a b : S),
            HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) * (A ^ n) a b) (NormedSpace.exp A a b) := by
          clear * -
          intro S _ _ A a b
          have h : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • (A ^ n)) (NormedSpace.exp A) := by
            let _ : NormedRing (Matrix S S ℝ) := Matrix.linftyOpNormedRing
            let _ : NormedAlgebra ℝ (Matrix S S ℝ) := Matrix.linftyOpNormedAlgebra
            exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A
          have h2 := (Pi.hasSum.1 h) a
          exact (Pi.hasSum.1 h2) b
        have LB1d : ∀ (S : Type) [Fintype S] [DecidableEq S] (Q : Matrix S S ℝ) (a b : S) (t : ℝ),
            HasDerivAt (fun u : ℝ => NormedSpace.exp (u • Q) a b) ((NormedSpace.exp (t • Q) * Q) a b) t := by
          clear * -
          intro S _ _ Q a b t
          let _ : NormedRing (Matrix S S ℝ) := Matrix.linftyOpNormedRing
          let _ : NormedAlgebra ℝ (Matrix S S ℝ) := Matrix.linftyOpNormedAlgebra
          have h : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • Q)) (NormedSpace.exp (t • Q) * Q) t :=
            hasDerivAt_exp_smul_const Q t
          have hl : ∃ L : Matrix S S ℝ →L[ℝ] ℝ, ∀ M, L M = M a b := by
            let l : Matrix S S ℝ →ₗ[ℝ] ℝ :=
              { toFun := fun M => M a b, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
            exact ⟨⟨l, by
              show Continuous (fun M : Matrix S S ℝ => M a b)
              exact (continuous_apply b).comp (continuous_apply a)⟩, fun _ => rfl⟩
          obtain ⟨L, hL⟩ := hl
          have := L.hasFDerivAt.comp_hasDerivAt t h
          have this2 := this.congr_deriv (hL _)
          refine HasDerivAt.congr_of_eventuallyEq this2 (Filter.Eventually.of_forall fun u => ?_)
          exact (hL _).symm
        have LB1 : ∀ (S : Type) [Fintype S] [DecidableEq S] (Q : Matrix S S ℝ),
            (∀ a b, a ≠ b → 0 ≤ Q a b) → (∀ a, ∑ b, Q a b = 0) → ∀ t : ℝ, 0 ≤ t →
            (∀ a b, 0 ≤ NormedSpace.exp (t • Q) a b) ∧ ∀ a, ∑ b, NormedSpace.exp (t • Q) a b = 1 := by
          clear * - LB1a
          intro S _ _ Q hoff hrow t ht
          have hnn : ∀ A : Matrix S S ℝ, (∀ a b, 0 ≤ A a b) → ∀ a b, 0 ≤ NormedSpace.exp A a b := by
            intro A hA a b
            have hpow : ∀ n : ℕ, ∀ a b, 0 ≤ (A ^ n) a b := by
              intro n
              induction n with
              | zero =>
                intro a b
                rw [pow_zero, Matrix.one_apply]
                split_ifs <;> norm_num
              | succ n ih =>
                intro a b
                rw [pow_succ, Matrix.mul_apply]
                exact Finset.sum_nonneg fun k _ => mul_nonneg (ih a k) (hA k b)
            exact (LB1a S A a b).nonneg fun n => mul_nonneg (by positivity) (hpow n a b)
          constructor
          · intro a b
            obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ s, 0 ≤ Q s s + c :=
              ⟨∑ s, |Q s s|, fun s => by
                have h1 : |Q s s| ≤ ∑ s, |Q s s| :=
                  Finset.single_le_sum (f := fun s => |Q s s|) (fun i _ => abs_nonneg _) (Finset.mem_univ s)
                have h2 := neg_abs_le (Q s s)
                linarith⟩
            have hsplit : t • Q = Matrix.diagonal (fun _ : S => -(t * c)) + t • (Q + Matrix.diagonal (fun _ : S => c)) := by
              ext x y
              simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
              split_ifs <;> ring
            have hcomm : Commute (Matrix.diagonal (fun _ : S => -(t * c))) (t • (Q + Matrix.diagonal (fun _ : S => c))) := by
              have : Matrix.diagonal (fun _ : S => -(t * c)) = (-(t*c)) • (1 : Matrix S S ℝ) := by
                ext x y
                simp [Matrix.diagonal_apply, Matrix.one_apply]
              rw [this]
              exact (Commute.one_left _).smul_left _
            rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, Matrix.exp_diagonal, Matrix.diagonal_mul]
            refine mul_nonneg ?_ (hnn _ ?_ a b)
            · have : (NormedSpace.exp (fun _ : S => -(t * c))) a = Real.exp (-(t*c)) := by
                rw [Pi.coe_exp, ← Real.exp_eq_exp_ℝ]
              rw [this]; exact (Real.exp_pos _).le
            · intro x y
              simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
              refine mul_nonneg ht ?_
              split_ifs with h
              · subst h; exact hc x
              · simpa using hoff x y h
          · intro a
            have hs := hasSum_sum (s := Finset.univ) (fun b _ => LB1a S (t • Q) a b)
            refine hs.unique ?_
            have hz : ∀ n : ℕ, ∑ b, ((t • Q) ^ (n+1)) a b = 0 := by
              intro n
              simp only [pow_succ, Matrix.mul_apply]
              rw [Finset.sum_comm]
              refine Finset.sum_eq_zero fun k _ => ?_
              rw [← Finset.mul_sum]
              simp [Matrix.smul_apply, ← Finset.mul_sum, hrow k]
            have h0 : ∑ b, ((t • Q) ^ 0) a b = 1 := by
              simp [Matrix.one_apply]
            have : (fun n : ℕ => ∑ b, ((n.factorial : ℝ)⁻¹) * ((t • Q) ^ n) a b) = fun n => if n = 0 then 1 else 0 := by
              funext n
              rw [← Finset.mul_sum]
              cases n with
              | zero => rw [h0]; simp
              | succ n => rw [hz]; simp
            rw [this]
            exact hasSum_ite_eq 0 1
        have LB2 : ∀ (S : Type) [Fintype S] [DecidableEq S] (Q : Matrix S S ℝ),
            (∀ a b, a ≠ b → 0 ≤ Q a b) → (∀ a, ∑ b, Q a b = 0) →
            ∀ (T : ℝ) (W W' : ℝ → S → ℝ),
            (∀ s, ContinuousOn (fun t => W t s) (Set.Icc 0 T)) →
            (∀ t ∈ Set.Ioo 0 T, ∀ s, HasDerivAt (fun t => W t s) (W' t s) t) →
            (∀ t ∈ Set.Ioo 0 T, ∀ s, W' t s + ∑ b, Q s b * W t b ≤ 0) →
            ∀ t h : ℝ, 0 ≤ t → 0 ≤ h → t + h ≤ T → ∀ s,
              ∑ b, NormedSpace.exp (h • Q) s b * W (t+h) b ≤ W t s := by
          clear * - LB1d LB1
          intro S _ _ Q hoff hrow T W W' hc hd hle t h ht hh hT s
          have hg : ∀ u ∈ Set.Ioo 0 h, HasDerivAt (fun u : ℝ => ∑ b, NormedSpace.exp (u • Q) s b * W (t+u) b)
              (∑ b, NormedSpace.exp (u • Q) s b * (W' (t+u) b + ∑ d, Q b d * W (t+u) d)) u := by
            intro u hu
            have hmem : t + u ∈ Set.Ioo 0 T := ⟨by linarith [hu.1], by linarith [hu.2]⟩
            have h1 : HasDerivAt (fun u : ℝ => ∑ b, NormedSpace.exp (u • Q) s b * W (t+u) b)
                (∑ b, ((NormedSpace.exp (u • Q) * Q) s b * W (t+u) b + NormedSpace.exp (u • Q) s b * W' (t+u) b)) u := by
              refine HasDerivAt.fun_sum fun b _ => ?_
              refine (LB1d S Q s b u).mul ?_
              exact HasDerivAt.comp_const_add t u (hd _ hmem b)
            convert! h1 using 1
            simp only [mul_add, Finset.sum_add_distrib, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
            rw [add_comm]
            congr 1
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          have hcont : ContinuousOn (fun u : ℝ => ∑ b, NormedSpace.exp (u • Q) s b * W (t+u) b) (Set.Icc 0 h) := by
            refine continuousOn_finsetSum _ fun b _ => ContinuousOn.mul ?_ ?_
            · exact fun u _ => (LB1d S Q s b u).continuousAt.continuousWithinAt
            · refine (hc b).comp (by fun_prop) ?_
              intro u hu
              exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
          have hanti : AntitoneOn (fun u : ℝ => ∑ b, NormedSpace.exp (u • Q) s b * W (t+u) b) (Set.Icc 0 h) := by
            refine antitoneOn_of_deriv_nonpos (convex_Icc 0 h) hcont ?_ ?_
            · rw [interior_Icc]
              exact fun u hu => (hg u hu).differentiableAt.differentiableWithinAt
            · rw [interior_Icc]
              intro u hu
              rw [(hg u hu).deriv]
              refine Finset.sum_nonpos fun b _ => ?_
              refine mul_nonpos_of_nonneg_of_nonpos ((LB1 S Q hoff hrow u hu.1.le).1 s b) ?_
              exact hle _ ⟨by linarith [hu.1], by linarith [hu.2]⟩ b
          have := hanti (Set.left_mem_Icc.2 hh) (Set.right_mem_Icc.2 hh) hh
          simpa [Matrix.one_apply] using this
        have LB3mass : ∀ (S : Type) [Fintype S] [DecidableEq S] (k : ℕ) (p : Fin k → S → S → ℝ),
            (∀ i a, ∑ b, p i a b = 1) → ∀ s₀ : S,
            ∑ s : Fin (k+1) → S, (if s 0 = s₀ then ∏ i : Fin k, p i (s i.castSucc) (s i.succ) else 0) = 1 := by
          clear * -
          intro S _ _ k
          induction k with
          | zero =>
            intro p hp s₀
            rw [← (Fin.consEquiv (fun _ : Fin 1 => S)).sum_comp, Fintype.sum_prod_type]
            simp [Fin.consEquiv]
          | succ k ih =>
            intro p hp s₀
            rw [← (Fin.consEquiv (fun _ : Fin (k+2) => S)).sum_comp, Fintype.sum_prod_type]
            rw [Finset.sum_eq_single s₀ (by
              intro b _ hb
              apply Finset.sum_eq_zero
              intro s _
              simp [Fin.consEquiv, hb]) (by simp)]
            have h1 : ∀ s : Fin (k+1) → S,
                (if (Fin.consEquiv (fun _ : Fin (k+2) => S)) (s₀, s) 0 = s₀ then
                  ∏ i : Fin (k+1), p i ((Fin.consEquiv (fun _ : Fin (k+2) => S)) (s₀, s) i.castSucc)
                    ((Fin.consEquiv (fun _ : Fin (k+2) => S)) (s₀, s) i.succ) else 0) =
                ∑ b, p 0 s₀ b * (if s 0 = b then ∏ i : Fin k, p i.succ (s i.castSucc) (s i.succ) else 0) := by
              intro s
              rw [Finset.sum_eq_single (s 0) (by
                intro b _ hb
                simp [Ne.symm hb]) (by simp)]
              simp [Fin.consEquiv, Fin.prod_univ_succ, ← Fin.succ_castSucc]
            rw [Finset.sum_congr rfl (fun s _ => h1 s), Finset.sum_comm]
            rw [← hp 0 s₀]
            apply Finset.sum_congr rfl
            intro b _
            rw [← Finset.mul_sum, ih (fun i => p i.succ) (fun i a => hp i.succ a) b, mul_one]
        have LB3grid : ∀ (S : Type) [Fintype S] [DecidableEq S] (ε : ℝ), 0 < ε →
            ∀ (k : ℕ) (p : Fin k → S → S → ℝ) (w : Fin (k+1) → S → ℝ),
            (∀ i a b, 0 ≤ p i a b) → (∀ i a, ∑ b, p i a b = 1) → (∀ i a, 0 ≤ w i a) →
            (∀ i a, ∑ b, p i a b * w i.succ b ≤ w i.castSucc a) → ∀ s₀ : S,
            ∑ s : Fin (k+1) → S, (if ∃ i, ε < w i (s i) then
              (if s 0 = s₀ then ∏ i : Fin k, p i (s i.castSucc) (s i.succ) else 0) else 0) ≤ w 0 s₀ / ε := by
          clear * - LB3mass
          intro S _ _ ε hε k
          induction k with
          | zero =>
            intro p w hp0 hp hw hs s₀
            rw [← (Fin.consEquiv (fun _ : Fin 1 => S)).sum_comp, Fintype.sum_prod_type]
            simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Finset.univ_eq_empty, Finset.prod_empty]
            simp
            rw [Finset.sum_eq_single s₀ (by
              intro b _ hb
              simp [hb]) (by simp)]
            split_ifs with h
            · rw [le_div_iff₀ hε]; linarith
            · rename_i h2; exact absurd rfl h2
            · exact div_nonneg (hw _ _) hε.le
          | succ k ih =>
            intro p w hp0 hp hw hs s₀
            by_cases h0 : ε < w 0 s₀
            · calc _ ≤ ∑ s : Fin (k+1+1) → S, (if s 0 = s₀ then ∏ i : Fin (k+1), p i (s i.castSucc) (s i.succ) else 0) := by
                    apply Finset.sum_le_sum
                    intro s _
                    split_ifs
                    · exact le_rfl
                    · exact le_rfl
                    · exact Finset.prod_nonneg (fun i _ => hp0 _ _ _)
                    · exact le_rfl
                _ = 1 := LB3mass S (k+1) p hp s₀
                _ ≤ _ := by rw [le_div_iff₀ hε]; linarith
            rw [← (Fin.consEquiv (fun _ : Fin (k+2) => S)).sum_comp, Fintype.sum_prod_type]
            rw [Finset.sum_eq_single s₀ (by
              intro b _ hb
              apply Finset.sum_eq_zero
              intro s _
              simp [Fin.consEquiv, hb]) (by simp)]
            have h1 : ∀ s : Fin (k+1) → S,
                (if ∃ i, ε < w i ((Fin.consEquiv (fun _ : Fin (k+2) => S)) (s₀, s) i) then
                (if (Fin.consEquiv (fun _ : Fin (k+2) => S)) (s₀, s) 0 = s₀ then
                  ∏ i : Fin (k+1), p i ((Fin.consEquiv (fun _ : Fin (k+2) => S)) (s₀, s) i.castSucc)
                    ((Fin.consEquiv (fun _ : Fin (k+2) => S)) (s₀, s) i.succ) else 0) else 0) =
                ∑ b, p 0 s₀ b * (if ∃ i : Fin (k+1), ε < w i.succ (s i) then
                  (if s 0 = b then ∏ i : Fin k, p i.succ (s i.castSucc) (s i.succ) else 0) else 0) := by
              intro s
              rw [Finset.sum_eq_single (s 0) (by
                intro b _ hb
                simp [Ne.symm hb]) (by simp)]
              have h2 : (∃ i, ε < w i ((Fin.consEquiv (fun _ : Fin (k+2) => S)) (s₀, s) i)) ↔
                  ∃ i : Fin (k+1), ε < w i.succ (s i) := by
                rw [Fin.exists_fin_succ]
                simp [Fin.consEquiv, h0]
              simp only [h2]
              by_cases h3 : ∃ i : Fin (k+1), ε < w i.succ (s i)
              · rw [if_pos h3, if_pos h3]
                simp [Fin.consEquiv, Fin.prod_univ_succ, ← Fin.succ_castSucc]
              · rw [if_neg h3, if_neg h3, mul_zero]
            rw [Finset.sum_congr rfl (fun s _ => h1 s), Finset.sum_comm]
            calc _ = ∑ b, p 0 s₀ b * ∑ s : Fin (k+1) → S, (if ∃ i : Fin (k+1), ε < w i.succ (s i) then
                  (if s 0 = b then ∏ i : Fin k, p i.succ (s i.castSucc) (s i.succ) else 0) else 0) := by
                  apply Finset.sum_congr rfl
                  intro b _
                  rw [Finset.mul_sum]
              _ ≤ ∑ b, p 0 s₀ b * (w (Fin.succ 0) b / ε) := by
                  apply Finset.sum_le_sum
                  intro b _
                  apply mul_le_mul_of_nonneg_left _ (hp0 _ _ _)
                  exact ih (fun i => p i.succ) (fun i => w i.succ) (fun i => hp0 i.succ) (fun i => hp i.succ)
                    (fun i => hw i.succ) (fun i a => by
                      have := hs i.succ a
                      rwa [← Fin.succ_castSucc] at this) b
              _ = (∑ b, p 0 s₀ b * w (Fin.succ 0) b) / ε := by
                  rw [Finset.sum_div]
                  apply Finset.sum_congr rfl
                  intro b _
                  ring
              _ ≤ _ := by
                  apply div_le_div_of_nonneg_right _ hε.le
                  exact hs 0 s₀
        have LB3 : ∀ (S : Type) [Fintype S] [DecidableEq S] [TopologicalSpace S] [DiscreteTopology S]
            [MeasurableSpace S] [MeasurableSingletonClass S]
            (P : Measure (RBMSensitivity.Cadlag S)) (Q : Matrix S S ℝ) (s₀ : S),
            LambdaCoalescent.Rates.IsRateChain P Q s₀ (fun t x => x.1 t) →
            IsProbabilityMeasure P →
            (∀ t : ℝ, 0 ≤ t → (∀ a b, 0 ≤ NormedSpace.exp (t • Q) a b) ∧
              ∀ a, ∑ b, NormedSpace.exp (t • Q) a b = 1) →
            ∀ (T : ℝ) (W : ℝ → S → ℝ), 0 < T →
            (∀ s, ContinuousOn (fun t => W t s) (Set.Icc 0 T)) →
            (∀ t ∈ Set.Icc 0 T, ∀ s, 0 ≤ W t s) →
            (∀ t h : ℝ, 0 ≤ t → 0 ≤ h → t + h ≤ T → ∀ s,
              ∑ b, NormedSpace.exp (h • Q) s b * W (t+h) b ≤ W t s) →
            ∀ ε : ℝ, 0 < ε →
              P {x | ∃ t : ℝ≥0, (t : ℝ) < T ∧ ε < W t (x.1 t)} ≤ ENNReal.ofReal (W 0 s₀ / ε) := by
          clear * - LB3grid
          classical
          intro S _ _ _ _ _ _ P Q s₀ hX hP hexp T W hT hc hW hstep ε hε
          -- grid bound
          have hgrid : ∀ (k : ℕ) (t : Fin (k+1) → ℝ≥0), t 0 = 0 → Monotone t → (∀ i, (t i : ℝ) ≤ T) →
              P {x | ∃ i, ε < W (t i) (x.1 (t i))} ≤ ENNReal.ofReal (W 0 s₀ / ε) := by
            intro k t ht0 htm htT
            have hsub : {x : RBMSensitivity.Cadlag S | ∃ i, ε < W (t i) (x.1 (t i))} ⊆
                ⋃ s ∈ (Finset.univ.filter (fun s : Fin (k+1) → S => ∃ i, ε < W (t i) (s i))),
                  {x : RBMSensitivity.Cadlag S | ∀ i, x.1 (t i) = s i} := by
              intro x hx
              simp only [Set.mem_iUnion]
              refine ⟨fun i => x.1 (t i), ?_, fun i => rfl⟩
              simpa using hx
            have h1 : P.real {x : RBMSensitivity.Cadlag S | ∃ i, ε < W (t i) (x.1 (t i))} ≤ W 0 s₀ / ε := by
              calc _ ≤ P.real (⋃ s ∈ (Finset.univ.filter (fun s : Fin (k+1) → S => ∃ i, ε < W (t i) (s i))),
                  {x : RBMSensitivity.Cadlag S | ∀ i, x.1 (t i) = s i}) := measureReal_mono hsub (measure_ne_top P _)
                _ ≤ ∑ s ∈ (Finset.univ.filter (fun s : Fin (k+1) → S => ∃ i, ε < W (t i) (s i))),
                    P.real {x : RBMSensitivity.Cadlag S | ∀ i, x.1 (t i) = s i} :=
                    measureReal_biUnion_finset_le _ _
                _ = ∑ s : Fin (k+1) → S, (if ∃ i, ε < W (t i) (s i) then
                    (if s 0 = s₀ then ∏ i : Fin k, NormedSpace.exp (((t i.succ : ℝ) - (t i.castSucc : ℝ)) • Q)
                      (s i.castSucc) (s i.succ) else 0) else 0) := by
                    rw [Finset.sum_filter]
                    apply Finset.sum_congr rfl
                    intro s _
                    split_ifs with h1 h2
                    · rw [hX.2 k t ht0 htm s, if_pos h2, one_mul]
                    · rw [hX.2 k t ht0 htm s, if_neg h2, zero_mul]
                    · rfl
                _ ≤ W (t 0) s₀ / ε := by
                    have hd : ∀ i : Fin k, (0:ℝ) ≤ (t i.succ : ℝ) - (t i.castSucc : ℝ) := by
                      intro i
                      have : t i.castSucc ≤ t i.succ := htm (Fin.castSucc_le_succ i)
                      exact sub_nonneg.mpr (by exact_mod_cast this)
                    exact LB3grid S ε hε k
                      (fun i a b => (NormedSpace.exp (((t i.succ : ℝ) - (t i.castSucc : ℝ)) • Q) : Matrix S S ℝ) a b)
                      (fun i => W (t i)) (fun i => (hexp _ (hd i)).1) (fun i => (hexp _ (hd i)).2)
                      (fun i a => hW _ ⟨(t i).2, htT i⟩ a)
                      (fun i a => by
                        have := hstep (t i.castSucc) ((t i.succ : ℝ) - (t i.castSucc : ℝ)) (t i.castSucc).2 (hd i)
                          (by rw [add_sub_cancel]; exact htT _) a
                        rwa [add_sub_cancel] at this) s₀
                _ = _ := by rw [ht0]; simp
            rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
            exact ENNReal.ofReal_le_ofReal h1
          -- dyadic grid
          let Tn : ℝ≥0 := ⟨T, hT.le⟩
          let g : (m : ℕ) → Fin (2^m+1) → ℝ≥0 := fun m i => (i.val : ℝ≥0) * Tn / 2^m
          let E : ℕ → Set (RBMSensitivity.Cadlag S) := fun m => {x | ∃ i, ε < W (g m i) (x.1 (g m i))}
          have hE : ∀ m, P (E m) ≤ ENNReal.ofReal (W 0 s₀ / ε) := by
            intro m
            apply hgrid (2^m) (g m)
            · simp [g]
            · intro i j hij
              have : (i.val : ℝ≥0) ≤ j.val := by exact_mod_cast hij
              simp only [g]
              gcongr
            · intro i
              have h1 : g m i ≤ Tn := by
                simp only [g]
                rw [div_le_iff₀ (by positivity), mul_comm]
                gcongr
                have := Nat.lt_succ_iff.mp i.2
                exact_mod_cast this
              exact_mod_cast h1
          have hmono : Monotone E := by
            apply monotone_nat_of_le_succ
            rintro m x ⟨i, hi⟩
            have hb : 2 * i.val < 2^(m+1) + 1 := by
              have := i.2
              rw [pow_succ]; omega
            refine ⟨⟨2 * i.val, hb⟩, ?_⟩
            have : g (m+1) ⟨2 * i.val, hb⟩ = g m i := by
              simp only [g]
              push_cast
              rw [pow_succ]
              field_simp
            rw [this]; exact hi
          have hcover : {x : RBMSensitivity.Cadlag S | ∃ t : ℝ≥0, (t : ℝ) < T ∧ ε < W t (x.1 t)} ⊆ ⋃ m, E m := by
            rintro x ⟨t, htT, ht⟩
            have hT' : t < Tn := by exact_mod_cast htT
            -- right-neighbourhood
            have hr : ∀ᶠ u in nhdsWithin t (Set.Ioi t), x.1 u = x.1 t := by
              have := (x.2 t).1
              have h2 := this.tendsto.eventually (isOpen_discrete {x.1 t} |>.mem_nhds rfl)
              exact h2
            have hw : ∀ᶠ u : ℝ≥0 in nhdsWithin t (Set.Ioi t), ε < W (u:ℝ) (x.1 t) := by
              have h1 : ContinuousWithinAt (fun u => W u (x.1 t)) (Set.Icc 0 T) (t:ℝ) :=
                hc _ _ ⟨t.2, htT.le⟩
              have h2 := h1.tendsto.eventually (lt_mem_nhds ht)
              have h3 : Filter.Tendsto (fun u : ℝ≥0 => (u:ℝ)) (nhdsWithin t (Set.Ioi t)) (nhdsWithin (t:ℝ) (Set.Icc 0 T)) := by
                apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
                · exact (NNReal.continuous_coe.tendsto t).mono_left nhdsWithin_le_nhds
                · have : ∀ᶠ u in nhdsWithin t (Set.Ioi t), u < Tn :=
                    nhdsWithin_le_nhds (gt_mem_nhds hT')
                  filter_upwards [this] with u hu
                  exact ⟨u.2, by exact_mod_cast hu.le⟩
              exact h3.eventually h2
            have hboth := hr.and hw
            rw [(nhdsGT_basis_of_exists_gt ⟨Tn, hT'⟩).eventually_iff] at hboth
            obtain ⟨v, hv, hvs⟩ := hboth
            -- v > t ; find dyadic in (t, min v Tn)
            set v' := min v Tn with hv'
            have htv : t < v' := lt_min hv hT'
            have hgap : (0:ℝ) < (v':ℝ) - t := sub_pos.mpr (by exact_mod_cast htv)
            obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (T / ((v':ℝ) - t)) (one_lt_two (α := ℝ))
            have h2m : (0:ℝ) < 2^m := by positivity
            have hm' : T / 2^m < (v':ℝ) - t := by
              rw [div_lt_iff₀ hgap] at hm
              rw [div_lt_iff₀ h2m]; linarith
            -- index
            let n : ℕ := ⌊(t:ℝ) * 2^m / T⌋₊ + 1
            have hn1 : (t:ℝ) * 2^m / T < n := by
              have := Nat.lt_floor_add_one ((t:ℝ) * 2^m / T)
              simpa [n] using this
            have hn2 : (n:ℝ) ≤ (t:ℝ) * 2^m / T + 1 := by
              have := Nat.floor_le (show (0:ℝ) ≤ (t:ℝ) * 2^m / T by positivity)
              simp only [n]; push_cast; linarith
            have hl : (t:ℝ) < n * T / 2^m := by
              rw [lt_div_iff₀ h2m]
              rwa [div_lt_iff₀ hT] at hn1
            have hu : n * T / 2^m < (v':ℝ) := by
              have h5 : (n:ℝ) * T / 2^m ≤ ((t:ℝ) * 2^m / T + 1) * T / 2^m := by gcongr
              have h6 : ((t:ℝ) * 2^m / T + 1) * T / 2^m = t + T / 2^m := by
                field_simp
              linarith
            have hnb : n < 2^m + 1 := by
              have h7 : (v':ℝ) ≤ T := by exact_mod_cast min_le_right v Tn
              have h8 : n * T / 2^m < T := lt_of_lt_of_le hu h7
              rw [div_lt_iff₀ h2m] at h8
              have h9 : (n:ℝ) < 2^m := by nlinarith
              have h10 : n < 2^m := by exact_mod_cast h9
              omega
            have hgn : ((g m ⟨n, hnb⟩ : ℝ≥0) : ℝ) = n * T / 2^m := by
              simp only [g]; push_cast; rfl
            have hmem : g m ⟨n, hnb⟩ ∈ Set.Ioo t v := by
              constructor
              · rw [← NNReal.coe_lt_coe, hgn]; exact hl
              · refine lt_of_lt_of_le ?_ (min_le_left v Tn)
                rw [← NNReal.coe_lt_coe, hgn]; exact hu
            have hfin := hvs hmem
            refine Set.mem_iUnion.mpr ⟨m, ⟨n, hnb⟩, ?_⟩
            rw [hfin.1]; exact hfin.2
          calc _ ≤ P (⋃ m, E m) := measure_mono hcover
            _ = ⨆ m, P (E m) := hmono.measure_iUnion
            _ ≤ _ := iSup_le hE
        have LC0 : ∀ (S : Type) [Fintype S] [DecidableEq S] (q φ : S → ℝ) (a : S),
            ∑ b, (if a = b then -(∑ c, if c = a then 0 else q c) else q b) * φ b =
              ∑ b, q b * (φ b - φ a) := by
          clear * -
          intro S _ _ q φ a
          have h1 : ∀ b, (if a = b then -(∑ c, if c = a then 0 else q c) else q b) * φ b =
              (if b = a then 0 else q b) * φ b +
              (if b = a then -(∑ c, if c = a then 0 else q c) * φ a else 0) := by
            intro b
            by_cases h : b = a
            · subst h; simp
            · have h' : ¬ a = b := fun e => h e.symm
              simp [h, h']
          have h2 : ∀ b, q b * (φ b - φ a) =
              (if b = a then 0 else q b) * φ b - (if b = a then 0 else q b) * φ a := by
            intro b
            by_cases h : b = a
            · subst h; simp
            · simp only [h, if_false]; ring
          simp_rw [h1, h2]
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
          simp
          ring
        have LC1 : ∀ (J C : ℕ) (rs : Finset (Finset (Fin J)))
            (birth : NetworkState J C rs → Finset (Fin J) → ℝ), (∀ a r, 0 ≤ birth a r) →
            (∀ a b, a ≠ b → 0 ≤ networkGenerator birth a b) ∧ (∀ a, ∑ b, networkGenerator birth a b = 0) := by
          clear * - LC0
          intro J C rs birth hb
          classical
          constructor
          · intro a b hab
            unfold networkGenerator
            simp only [hab, if_false]
            apply Finset.sum_nonneg
            intro r _
            apply add_nonneg
            · split_ifs
              · exact hb a r
              · exact le_rfl
            · split_ifs
              · exact Nat.cast_nonneg _
              · exact le_rfl
          · intro a
            have h := LC0 (NetworkState J C rs) (fun b => ∑ r ∈ rs, (
              (if (∀ u, (b.1 u).val = (a.1 u).val + if u = r then 1 else 0)
                then birth a r else 0) +
              (if 0 < (a.1 r).val ∧ (∀ u, (b.1 u).val =
                (a.1 u).val - if u = r then 1 else 0) then ((a.1 r).val : ℝ) else 0))) (fun _ => 1) a
            simp only [mul_one, sub_self, mul_zero, Finset.sum_const_zero] at h
            rw [← h]
            unfold networkGenerator
            refine Finset.sum_congr rfl fun b _ => ?_
            dsimp only
        have LC2 : ∀ (J C : ℕ) (rs : Finset (Finset (Fin J)))
            (birth : NetworkState J C rs → Finset (Fin J) → ℝ), (∀ r ∈ rs, r.Nonempty) →
            ∀ (G : (Fin J → ℕ) → ℝ) (a : NetworkState J C rs),
            ∑ b, networkGenerator birth a b * G (linkOccupancy b) =
              ∑ r ∈ rs, ((if ∀ j ∈ r, linkOccupancy a j < C then
                  birth a r * (G (fun j => linkOccupancy a j + if j ∈ r then 1 else 0) - G (linkOccupancy a)) else 0) +
                ((a.1 r).val : ℝ) * (G (fun j => linkOccupancy a j - if j ∈ r then 1 else 0) - G (linkOccupancy a))) := by
          clear * - LC0
          intro J C rs birth hne G a
          have h0 : ∑ b, networkGenerator birth a b * G (linkOccupancy b) =
             ∑ b : NetworkState J C rs, (∑ r ∈ rs, (
              (if (∀ u, (b.1 u).val = (a.1 u).val + if u = r then 1 else 0)
                then birth a r else 0) +
              (if 0 < (a.1 r).val ∧ (∀ u, (b.1 u).val =
                (a.1 u).val - if u = r then 1 else 0) then ((a.1 r).val : ℝ) else 0))) *
                (G (linkOccupancy b) - G (linkOccupancy a)) := by
            rw [← LC0 (NetworkState J C rs) _ (fun b => G (linkOccupancy b)) a]
            unfold networkGenerator
            refine Finset.sum_congr rfl fun b _ => ?_
            dsimp only
          rw [h0]
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r hr => ?_
          simp_rw [add_mul]
          rw [Finset.sum_add_distrib]
          -- uniqueness
          have huniq : ∀ (b c : NetworkState J C rs), (∀ u, (b.1 u).val = (c.1 u).val) → b = c := by
            intro b c h
            apply Subtype.ext
            funext u
            exact Fin.ext (h u)
          have hsum : ∀ (p : NetworkState J C rs → Prop) (x : ℝ) (ψ : NetworkState J C rs → ℝ)
              (b : NetworkState J C rs), p b → (∀ c, p c → c = b) →
              ∑ c, (if p c then x else 0) * ψ c = x * ψ b := by
            intro p x ψ b hpb hu
            rw [Finset.sum_eq_single b]
            · simp [hpb]
            · intro c _ hcb
              have : ¬ p c := fun h => hcb (hu c h)
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          -- occupancy of up-state
          have hupocc : ∀ b : NetworkState J C rs,
              (∀ u, (b.1 u).val = (a.1 u).val + if u = r then 1 else 0) →
              linkOccupancy b = fun j => linkOccupancy a j + if j ∈ r then 1 else 0 := by
            intro b hbu
            funext j
            unfold linkOccupancy
            have : ∀ u, (if j ∈ u then (b.1 u).val else 0) =
                (if j ∈ u then (a.1 u).val else 0) + (if u = r then (if j ∈ r then 1 else 0) else 0) := by
              intro u
              rw [hbu u]
              by_cases hu : u = r
              · subst hu; by_cases hj : j ∈ u <;> simp [hj]
              · simp [hu]
            simp_rw [this]
            rw [Finset.sum_add_distrib]
            simp
          have hdnocc : ∀ b : NetworkState J C rs, 0 < (a.1 r).val →
              (∀ u, (b.1 u).val = (a.1 u).val - if u = r then 1 else 0) →
              linkOccupancy b = fun j => linkOccupancy a j - if j ∈ r then 1 else 0 := by
            intro b hpos hbu
            funext j
            have hadd : linkOccupancy b j + (if j ∈ r then 1 else 0) = linkOccupancy a j := by
              unfold linkOccupancy
              have : ∀ u, (if j ∈ u then (a.1 u).val else 0) =
                  (if j ∈ u then (b.1 u).val else 0) + (if u = r then (if j ∈ r then 1 else 0) else 0) := by
                intro u
                rw [hbu u]
                by_cases hu : u = r
                · subst hu
                  by_cases hj : j ∈ u
                  · simp [hj]; omega
                  · simp [hj]
                · simp [hu]
              simp_rw [this]
              rw [Finset.sum_add_distrib]
              simp
            omega
          have hle : ∀ (c : NetworkState J C rs) j u, j ∈ u → (c.1 u).val ≤ linkOccupancy c j := by
            intro c j u hj
            unfold linkOccupancy
            have := Finset.single_le_sum (f := fun u => if j ∈ u then (c.1 u).val else 0)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
            simpa [hj] using this
          congr 1
          · by_cases hcap : ∀ j ∈ r, linkOccupancy a j < C
            · rw [if_pos hcap]
              obtain ⟨j0, hj0⟩ := hne r hr
              have hrC : (a.1 r).val + 1 ≤ C := lt_of_le_of_lt (hle a j0 r hj0) (hcap j0 hj0)
              have hbd : ∀ u, (a.1 u).val + (if u = r then 1 else 0) < C + 1 := by
                intro u
                by_cases hu : u = r
                · subst hu; simp; omega
                · simp only [hu, if_false, add_zero]; exact (a.1 u).2
              let n' : Finset (Fin J) → Fin (C+1) := fun u => ⟨(a.1 u).val + (if u = r then 1 else 0), hbd u⟩
              have hn'1 : ∀ u, u ∉ rs → (n' u).val = 0 := by
                intro u hu
                have hur : u ≠ r := fun e => hu (e ▸ hr)
                have := a.2.1 u hu
                simp [n', hur]
                exact Fin.ext this
              have hn'2 : ∀ j, (∑ u, if j ∈ u then (n' u).val else 0) ≤ C := by
                intro j
                have h1 : ∀ u, (if j ∈ u then (n' u).val else 0) =
                  (if j ∈ u then (a.1 u).val else 0) + (if u = r then (if j ∈ r then 1 else 0) else 0) := by
                  intro u
                  by_cases hu : u = r
                  · subst hu; by_cases hj : j ∈ u <;> simp [hj, n']
                  · simp [hu, n']
                have h2 : (∑ u, if j ∈ u then (n' u).val else 0) = linkOccupancy a j + if j ∈ r then 1 else 0 := by
                  rw [Finset.sum_congr rfl (fun u _ => h1 u), Finset.sum_add_distrib]
                  unfold linkOccupancy
                  simp
                rw [h2]
                by_cases hj : j ∈ r
                · have := hcap j hj
                  simp [hj]; omega
                · have := a.2.2 j
                  simp only [hj, if_false, add_zero]
                  unfold linkOccupancy
                  exact this
              let b : NetworkState J C rs := ⟨n', hn'1, hn'2⟩
              have hbu : ∀ u, (b.1 u).val = (a.1 u).val + if u = r then 1 else 0 := fun u => rfl
              have := hsum (fun b => ∀ u, (b.1 u).val = (a.1 u).val + if u = r then 1 else 0) (birth a r)
                (fun b => G (linkOccupancy b) - G (linkOccupancy a)) b hbu
                (fun c hc => huniq c b (fun u => (hc u).trans (hbu u).symm))
              refine (Eq.trans ?_ this).trans ?_
              · refine Finset.sum_congr rfl fun c _ => ?_
                congr
              rw [hupocc b hbu]
            · rw [if_neg hcap]
              apply Finset.sum_eq_zero
              intro b _
              rw [if_neg, zero_mul]
              intro hbu
              apply hcap
              intro j hj
              have h1 := hupocc b hbu
              have h2 := congrFun h1 j
              simp only [hj, if_true] at h2
              have h3 : linkOccupancy b j ≤ C := b.2.2 j
              omega
          · by_cases hpos : 0 < (a.1 r).val
            · let n' : Finset (Fin J) → Fin (C+1) := fun u => ⟨(a.1 u).val - (if u = r then 1 else 0),
                lt_of_le_of_lt (Nat.sub_le _ _) (a.1 u).2⟩
              have hn'1 : ∀ u, u ∉ rs → (n' u).val = 0 := by
                intro u hu
                have := a.2.1 u hu
                simp only [n']
                omega
              have hn'2 : ∀ j, (∑ u, if j ∈ u then (n' u).val else 0) ≤ C := by
                intro j
                refine le_trans (Finset.sum_le_sum fun u _ => ?_) (a.2.2 j)
                by_cases hj : j ∈ u
                · simp only [hj, if_true, n']; omega
                · simp [hj]
              let b : NetworkState J C rs := ⟨n', hn'1, hn'2⟩
              have hbu : ∀ u, (b.1 u).val = (a.1 u).val - if u = r then 1 else 0 := fun u => rfl
              have := hsum (fun b => 0 < (a.1 r).val ∧ ∀ u, (b.1 u).val = (a.1 u).val - if u = r then 1 else 0)
                ((a.1 r).val : ℝ)
                (fun b => G (linkOccupancy b) - G (linkOccupancy a)) b ⟨hpos, hbu⟩
                (fun c hc => huniq c b (fun u => (hc.2 u).trans (hbu u).symm))
              refine (Eq.trans ?_ this).trans ?_
              · refine Finset.sum_congr rfl fun c _ => ?_
                congr
              rw [hdnocc b hpos hbu]
            · have hz : (a.1 r).val = 0 := by omega
              rw [hz]
              simp
        have LD0 : ∀ (J C : ℕ) (nu : ℝ), 0 ≤ nu → ∀ (a : NetworkState J C (alternativeRoutes J)) r,
            0 ≤ alternativeArrival J C 0 1 nu a r := by
          clear * -
          intro J C nu hnu a r
          unfold alternativeArrival
          refine add_nonneg (by split_ifs <;> linarith) (Finset.sum_nonneg fun j _ => ?_)
          split_ifs
          · positivity
          · exact le_rfl
        have LDswap : ∀ (J : ℕ) (T : Type) [Fintype T] (R : Finset (Finset (Fin J)))
            (g : T → Finset (Fin J)) (p : T → Prop) (c : Finset (Fin J) → Prop)
            [DecidablePred p] [DecidablePred c] [DecidableEq (Finset (Fin J))],
            (∀ t, g t ∈ R) →
            ∑ r ∈ R, (if c r then ((Finset.univ.filter (fun t => g t = r ∧ p t)).card : ℝ) else 0) =
              ((Finset.univ.filter (fun t => c (g t) ∧ p t)).card : ℝ) := by
          clear * -
          intro J T _ R g p c _ _ _ h
          have h1 : ∀ r ∈ R, (if c r then ((Finset.univ.filter (fun t => g t = r ∧ p t)).card : ℝ) else 0)
              = ∑ t, (if g t = r then (if c (g t) ∧ p t then (1:ℝ) else 0) else 0) := by
            intro r _
            rw [← Finset.sum_boole]
            split_ifs with hc
            · refine Finset.sum_congr rfl fun t _ => ?_
              by_cases h2 : g t = r
              · subst h2; simp [hc]
              · simp [h2]
            · symm
              refine Finset.sum_eq_zero fun t _ => ?_
              by_cases h2 : g t = r
              · subst h2; simp [hc]
              · simp [h2]
          rw [Finset.sum_congr rfl h1, Finset.sum_comm, ← Finset.sum_boole]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.sum_ite_eq]
          simp [h t]
        have LDpair : ∀ (J : ℕ) (k : Fin J) (p : Fin J × Fin J → Prop) [DecidablePred p],
            (Finset.univ.filter (fun f : Trials J 1 k => p (f.1 (0,0), f.1 (0,1)))).card =
            ((Finset.univ.erase k).offDiag.filter p).card := by
          clear * -
          intro J k p _
          refine Finset.card_bij (fun f _ => (f.1 (0,0), f.1 (0,1))) ?_ ?_ ?_
          · intro f hf
            rw [Finset.mem_filter] at hf ⊢
            refine ⟨?_, hf.2⟩
            simp only [Finset.mem_offDiag, Finset.mem_erase, Finset.mem_univ, and_true]
            refine ⟨f.2.2 _, f.2.2 _, fun h => ?_⟩
            have := f.2.1 h
            simp at this
          · intro f _ g _ h
            rw [Prod.mk.injEq] at h
            apply Subtype.ext
            funext i
            obtain ⟨i, l⟩ := i
            have hi : i = 0 := Subsingleton.elim _ _
            subst hi
            fin_cases l
            · exact h.1
            · exact h.2
          · rintro ⟨x, y⟩ h
            rw [Finset.mem_filter] at h
            simp only [Finset.mem_offDiag, Finset.mem_erase, Finset.mem_univ, and_true] at h
            refine ⟨⟨fun i => if i.2 = 0 then x else y, ?_, ?_⟩, ?_, ?_⟩
            · rintro ⟨i, l⟩ ⟨i', l'⟩ hh
              have hi : i = i' := Subsingleton.elim _ _
              subst hi
              fin_cases l <;> fin_cases l' <;> simp_all
            · rintro ⟨i, l⟩
              fin_cases l <;> simp_all
            · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
              exact h.2
            · rfl
        have LDcard : ∀ (J : ℕ) (k : Fin J), 3 ≤ J →
            (Fintype.card (Trials J 1 k) : ℝ) = ((J:ℝ)-1) * ((J:ℝ)-2) := by
          clear * - LDpair
          intro J k hJ
          have h := LDpair J k (fun _ => True)
          simp only [Finset.filter_true, Finset.card_univ] at h
          rw [h, Finset.offDiag_card, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hJ
          have : (3 + m - 1) * (3 + m - 1) - (3 + m - 1) = (m+2)*(m+1) := by
            have : 3 + m - 1 = m + 2 := by omega
            rw [this]
            have : (m+2)*(m+2) = (m+2)*(m+1) + (m+2) := by ring
            omega
          rw [this]; push_cast; ring
        have LDarr : ∀ (J C : ℕ) (nu : ℝ) (a : NetworkState J C (alternativeRoutes J))
            (c : Finset (Fin J) → Prop),
            ∑ r ∈ alternativeRoutes J, (if c r then alternativeArrival J C 0 1 nu a r else 0) =
              nu * ((Finset.univ.filter (fun j : Fin J => c {j})).card : ℝ) +
              ∑ k : Fin J, if linkOccupancy a k = C then
                nu * ((Finset.univ.filter (fun f : Trials J 1 k =>
                  c (trialPair f 0) ∧ TrialSucceeds 0 a f 0)).card : ℝ) / (Fintype.card (Trials J 1 k) : ℝ) else 0 := by
          clear * - LDswap
          intro J C nu a c
          have hmem : ∀ (k : Fin J) (f : Trials J 1 k), trialPair f 0 ∈ alternativeRoutes J := by
            intro k f
            unfold alternativeRoutes trialPair
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, Or.inr ?_⟩
            apply Finset.card_pair
            intro h
            have := f.2.1 h
            simp at this
          have hN : ∀ (k : Fin J) (r : Finset (Fin J)),
              (Finset.univ.filter (fun f : Trials J 1 k =>
              ∃ i : Fin 1, trialPair f i = r ∧ TrialSucceeds 0 a f i ∧
                ∀ h : Fin 1, h < i → ¬ TrialSucceeds 0 a f h)) =
              (Finset.univ.filter (fun f : Trials J 1 k => trialPair f 0 = r ∧ TrialSucceeds 0 a f 0)) := by
            intro k r
            ext f
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨i, h1, h2, _⟩
              have hi : i = 0 := Subsingleton.elim _ _
              subst hi
              exact ⟨h1, h2⟩
            · rintro ⟨h1, h2⟩
              refine ⟨0, h1, h2, fun h hh => ?_⟩
              have hi : h = 0 := Subsingleton.elim _ _
              subst hi
              exact absurd hh (lt_irrefl _)
          have hsplit : ∀ r ∈ alternativeRoutes J, (if c r then alternativeArrival J C 0 1 nu a r else 0) =
              (if c r ∧ r.card = 1 then nu else 0) +
              ∑ k : Fin J, if linkOccupancy a k = C then
                nu / (Fintype.card (Trials J 1 k) : ℝ) * (if c r then ((Finset.univ.filter (fun f : Trials J 1 k =>
                  trialPair f 0 = r ∧ TrialSucceeds 0 a f 0)).card : ℝ) else 0) else 0 := by
            intro r _
            by_cases hc : c r
            · simp only [hc, if_true, true_and]
              unfold alternativeArrival
              congr 1
              refine Finset.sum_congr rfl fun k _ => ?_
              split_ifs with hk
              · rw [← hN k r, mul_div_assoc, div_mul_eq_mul_div, mul_div_assoc]
              · rfl
            · simp [hc]
          rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
          congr 1
          · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
            congr 2
            symm
            refine Finset.card_bij (fun j _ => {j}) ?_ ?_ ?_
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              refine ⟨?_, hj, by simp⟩
              unfold alternativeRoutes
              simp
            · intro x _ y _ h
              simpa using h
            · intro r hr
              rw [Finset.mem_filter] at hr
              obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hr.2.2
              refine ⟨x, ?_, hx.symm⟩
              rw [Finset.mem_filter, ← hx]
              exact ⟨Finset.mem_univ _, hr.2.1⟩
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            split_ifs with hk
            · rw [← Finset.mul_sum]
              rw [LDswap J (Trials J 1 k) (alternativeRoutes J) (fun f => trialPair f 0)
                (fun f => TrialSucceeds 0 a f 0) c (hmem k)]
              ring
            · simp
        have LD1 : ∀ (J C : ℕ) (nu : ℝ), 3 ≤ J → 0 ≤ nu → ∀ (a : NetworkState J C (alternativeRoutes J)),
            ∑ r ∈ alternativeRoutes J, alternativeArrival J C 0 1 nu a r ≤ 2 * nu * J := by
          clear * - LDarr
          intro J C nu hJ hnu a
          classical
          have h := LDarr J C nu a (fun _ => True)
          simp only [if_true] at h
          rw [h]
          have h1 : ∀ k ∈ (Finset.univ : Finset (Fin J)), (if linkOccupancy a k = C then
                nu * ((Finset.univ.filter (fun f : Trials J 1 k =>
                  True ∧ TrialSucceeds 0 a f 0)).card : ℝ) / (Fintype.card (Trials J 1 k) : ℝ) else 0) ≤ nu := by
            intro k _
            split_ifs
            · rw [mul_div_assoc]
              refine mul_le_of_le_one_right hnu (div_le_one_of_le₀ ?_ (by positivity))
              exact_mod_cast Finset.card_le_univ _
            · exact hnu
          have h2 := Finset.sum_le_sum h1
          have h3 : ((Finset.univ.filter (fun _ : Fin J => True)).card : ℝ) = J := by simp
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
          have h4 : nu * ((Finset.univ.filter (fun _ : Fin J => True)).card : ℝ) = nu * J := by rw [h3]
          have h5 : ∀ x y : ℝ, x = nu * J → y ≤ J * nu → x + y ≤ 2 * nu * J := by intro x y hx hy; subst hx; linarith
          refine h5 _ _ ?_ ?_
          · refine Eq.trans ?_ h4
            congr!
          · refine le_trans (le_of_eq ?_) h2
            congr!
        have LD2 : ∀ (J C : ℕ) (nu : ℝ), 3 ≤ J → 0 ≤ nu → ∀ (a : NetworkState J C (alternativeRoutes J)) (j : Fin J),
            linkOccupancy a j < C →
            ∑ r ∈ alternativeRoutes J, (if j ∈ r ∧ ∀ k ∈ r, linkOccupancy a k < C then
                alternativeArrival J C 0 1 nu a r else 0) =
              nu + nu * ((Finset.univ.filter (fun k : Fin J => linkOccupancy a k = C)).card : ℝ) *
                (2 * (((Finset.univ.filter (fun k : Fin J => linkOccupancy a k < C)).card : ℝ) - 1) /
                  (((J : ℝ) - 1) * ((J : ℝ) - 2))) := by
          clear * - LDpair LDcard LDarr
          intro J C nu hJ hnu a j hj
          have h := LDarr J C nu a (fun r => j ∈ r ∧ ∀ k ∈ r, linkOccupancy a k < C)
          refine Eq.trans ?_ (h.trans ?_)
          · congr!
          have h1 : (Finset.univ.filter (fun x : Fin J => j ∈ ({x} : Finset (Fin J)) ∧ ∀ k ∈ ({x} : Finset (Fin J)), linkOccupancy a k < C)) = {j} := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, forall_eq]
            constructor
            · rintro ⟨h, _⟩; exact h.symm
            · rintro rfl; exact ⟨rfl, hj⟩
          have h2 : ∀ k : Fin J, linkOccupancy a k = C →
              ((Finset.univ.filter (fun f : Trials J 1 k =>
                  (j ∈ trialPair f 0 ∧ ∀ k ∈ trialPair f 0, linkOccupancy a k < C) ∧ TrialSucceeds 0 a f 0)).card : ℝ) =
              2 * (((Finset.univ.filter (fun k : Fin J => linkOccupancy a k < C)).card : ℝ) - 1) := by
            intro k hk
            have e1 : (Finset.univ.filter (fun f : Trials J 1 k =>
                  (j ∈ trialPair f 0 ∧ ∀ k ∈ trialPair f 0, linkOccupancy a k < C) ∧ TrialSucceeds 0 a f 0)) =
                (Finset.univ.filter (fun f : Trials J 1 k => (fun p : Fin J × Fin J =>
                  (j = p.1 ∨ j = p.2) ∧ linkOccupancy a p.1 < C ∧ linkOccupancy a p.2 < C) (f.1 (0,0), f.1 (0,1)))) := by
              ext f
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, trialPair, TrialSucceeds,
                Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, Nat.sub_zero]
              tauto
            have e2 := LDpair J k (fun p : Fin J × Fin J =>
                  (j = p.1 ∨ j = p.2) ∧ linkOccupancy a p.1 < C ∧ linkOccupancy a p.2 < C)
            set A := (Finset.univ.filter (fun k : Fin J => linkOccupancy a k < C)) with hA
            have hjA : j ∈ A := by simp [hA, hj]
            have e3 : ((Finset.univ.erase k).offDiag.filter (fun p : Fin J × Fin J =>
                  (j = p.1 ∨ j = p.2) ∧ linkOccupancy a p.1 < C ∧ linkOccupancy a p.2 < C)) =
                (({j} : Finset (Fin J)) ×ˢ (A.erase j)) ∪ ((A.erase j) ×ˢ ({j} : Finset (Fin J))) := by
              ext ⟨x, y⟩
              simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_erase, Finset.mem_univ, and_true,
                Finset.mem_union, Finset.mem_product, Finset.mem_singleton, hA, true_and]
              constructor
              · rintro ⟨⟨h1, h2, h3⟩, h4 | h4, h5, h6⟩
                · subst h4; exact Or.inl ⟨rfl, fun h => h3 h.symm, h6⟩
                · subst h4; exact Or.inr ⟨⟨h3, h5⟩, rfl⟩
              · rintro (⟨h1, h2, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
                · subst h1
                  refine ⟨⟨?_, ?_, fun h => h2 h.symm⟩, Or.inl rfl, hj, h3⟩
                  · rintro rfl; omega
                  · rintro rfl; omega
                · subst h3
                  refine ⟨⟨?_, ?_, h1⟩, Or.inr rfl, h2, hj⟩
                  · rintro rfl; omega
                  · rintro rfl; omega
            have e4 : ((Finset.univ.erase k).offDiag.filter (fun p : Fin J × Fin J =>
                  (j = p.1 ∨ j = p.2) ∧ linkOccupancy a p.1 < C ∧ linkOccupancy a p.2 < C)).card = 2 * (A.card - 1) := by
              rw [e3, Finset.card_union_of_disjoint, Finset.card_product, Finset.card_product,
                Finset.card_erase_of_mem hjA, Finset.card_singleton]
              · ring
              · rw [Finset.disjoint_left]
                rintro ⟨x, y⟩ h1 h2
                simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_erase] at h1 h2
                exact h1.2.1 h2.2
            have hpos : 1 ≤ A.card := Finset.card_pos.2 ⟨j, hjA⟩
            rw [e1]
            have e5 := e2.trans e4
            have e6 : ((2 * (A.card - 1) : ℕ) : ℝ) = 2 * ((A.card : ℝ) - 1) := by
              rw [Nat.cast_mul, Nat.cast_sub hpos]; norm_num
            rw [← e6, ← e5]

          have h3 : nu * ((Finset.univ.filter (fun x : Fin J => j ∈ ({x} : Finset (Fin J)) ∧ ∀ k ∈ ({x} : Finset (Fin J)), linkOccupancy a k < C)).card : ℝ) = nu := by
            rw [h1]; simp
          refine congrArg₂ (· + ·) ?_ ?_
          · convert h3
          · have h4 : ∀ k ∈ (Finset.univ : Finset (Fin J)), (if linkOccupancy a k = C then
                nu * ((Finset.univ.filter (fun f : Trials J 1 k =>
                  (j ∈ trialPair f 0 ∧ ∀ k ∈ trialPair f 0, linkOccupancy a k < C) ∧ TrialSucceeds 0 a f 0)).card : ℝ) / (Fintype.card (Trials J 1 k) : ℝ) else 0) =
                if linkOccupancy a k = C then nu * (2 * (((Finset.univ.filter (fun k : Fin J => linkOccupancy a k < C)).card : ℝ) - 1) /
                  (((J : ℝ) - 1) * ((J : ℝ) - 2))) else 0 := by
              intro k _
              split_ifs with hk
              · rw [h2 k hk, LDcard J k hJ, mul_div_assoc]
              · rfl
            refine Eq.trans ?_ ((Finset.sum_congr rfl h4).trans ?_)
            · congr!
            · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
              ring
        have LE_emp : ∀ (J C : ℕ) (a : NetworkState J C (alternativeRoutes J)) (m : Fin (C+1)),
            empirical a m = (∑ j, if linkOccupancy a j = m.val then (1:ℝ) else 0) / J := by
          clear * -
          intro J C a m
          simp [empirical]
        have LE_occ : ∀ (J C : ℕ) (a : NetworkState J C (alternativeRoutes J)) (j : Fin J),
            linkOccupancy a j ≤ C := by
          clear * -
          intro J C a j
          have h := a.2.2 j
          exact h
        have LE_cum : ∀ (J C : ℕ) (a : NetworkState J C (alternativeRoutes J)) (k : ℕ),
            ∑ m ∈ Finset.univ.filter (fun m : Fin (C+1) => m.val ≤ k), empirical a m =
              (∑ j, if linkOccupancy a j ≤ k then (1:ℝ) else 0) / J := by
          clear * - LE_emp LE_occ
          intro J C a k
          simp_rw [LE_emp]
          rw [← Finset.sum_div, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          have hj := LE_occ J C a j
          rw [Finset.sum_filter]
          have : ∀ m : Fin (C+1), (if m.val ≤ k then (if linkOccupancy a j = m.val then (1:ℝ) else 0) else 0) =
              if m = ⟨linkOccupancy a j, by omega⟩ then (if linkOccupancy a j ≤ k then (1:ℝ) else 0) else 0 := by
            intro m
            by_cases h1 : linkOccupancy a j = m.val
            · have : m = ⟨linkOccupancy a j, by omega⟩ := Fin.ext h1.symm
              simp [← this, h1]
            · have : ¬ m = ⟨linkOccupancy a j, by omega⟩ := fun h => h1 (by rw [h])
              simp [this, h1]
          simp_rw [this]
          simp
        have LE_lt : ∀ (J C : ℕ) (a : NetworkState J C (alternativeRoutes J)),
            ∑ m ∈ Finset.univ.filter (fun m : Fin (C+1) => m.val < C), empirical a m =
              (∑ j, if linkOccupancy a j < C then (1:ℝ) else 0) / J := by
          clear * - LE_cum
          intro J C a
          rcases Nat.eq_zero_or_pos C with h | h
          · subst h; simp
          · have := LE_cum J C a (C-1)
            have e : ∀ x : ℕ, x ≤ C - 1 ↔ x < C := by intro x; omega
            simpa only [e] using this
        have LE_simplex : ∀ (J C : ℕ) (a : NetworkState J C (alternativeRoutes J)), 3 ≤ J →
            empirical a ∈ simplex C := by
          clear * - LE_emp LE_occ LE_cum
          intro J C a hJ
          have hJ0 : (J:ℝ) ≠ 0 := by positivity
          refine ⟨fun n => by rw [LE_emp]; positivity, ?_⟩
          have := LE_cum J C a C
          have e1 : (Finset.univ.filter (fun m : Fin (C+1) => m.val ≤ C)) = Finset.univ := by
            ext m; simp; omega
          rw [e1] at this
          rw [this]
          simp [LE_occ, hJ0]
        have LE_up : ∀ (J : ℕ) (o : Fin J → ℕ) (r : Finset (Fin J)) (n : ℕ),
            (∑ j, if o j + (if j ∈ r then 1 else 0) ≤ n then (1:ℝ) else 0) / J -
              (∑ j, if o j ≤ n then (1:ℝ) else 0) / J =
            -((∑ j, if j ∈ r ∧ o j = n then (1:ℝ) else 0) / J) := by
          clear * -
          intro J o r n
          rw [← sub_div, ← Finset.sum_sub_distrib, ← neg_div, ← Finset.sum_neg_distrib]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : j ∈ r <;> simp only [hj, if_true, if_false, true_and, false_and]
          · split_ifs <;> first | omega | simp
          · simp
        have LE_down : ∀ (J : ℕ) (o : Fin J → ℕ) (r : Finset (Fin J)) (n : ℕ),
            (∑ j, if o j - (if j ∈ r then 1 else 0) ≤ n then (1:ℝ) else 0) / J -
              (∑ j, if o j ≤ n then (1:ℝ) else 0) / J =
            ((∑ j, if j ∈ r ∧ o j = n + 1 then (1:ℝ) else 0) / J) := by
          clear * -
          intro J o r n
          rw [← sub_div, ← Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : j ∈ r <;> simp only [hj, if_true, if_false, true_and, false_and]
          · split_ifs <;> first | omega | simp
          · simp
        have LE_sq : ∀ (J : ℕ) (r : Finset (Fin J)) (p : Fin J → Prop) [DecidablePred p], r.card ≤ 2 →
            ((∑ j, if j ∈ r ∧ p j then (1:ℝ) else 0) / J) ^ 2 ≤ 4 / (J:ℝ)^2 := by
          clear * -
          intro J r p _ hr
          rw [div_pow]
          have h0 : (0:ℝ) ≤ ∑ j, if j ∈ r ∧ p j then (1:ℝ) else 0 :=
            Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
          have h1 : (∑ j, if j ∈ r ∧ p j then (1:ℝ) else 0) ≤ 2 := by
            calc (∑ j, if j ∈ r ∧ p j then (1:ℝ) else 0) ≤ ∑ j, if j ∈ r then (1:ℝ) else 0 := by
                  refine Finset.sum_le_sum fun j _ => ?_
                  by_cases h : j ∈ r <;> by_cases h' : p j <;> simp [h, h']
              _ = r.card := by simp
              _ ≤ 2 := by exact_mod_cast hr
          gcongr
          nlinarith
        have LE_routes : ∀ (J : ℕ) (r : Finset (Fin J)), r ∈ alternativeRoutes J → r.Nonempty ∧ r.card ≤ 2 := by
          clear * -
          intro J r hr
          simp only [alternativeRoutes, Finset.mem_filter, Finset.mem_univ, true_and] at hr
          refine ⟨Finset.card_pos.mp (by omega), by omega⟩
        have LE_occsum : ∀ (J C : ℕ) (a : NetworkState J C (alternativeRoutes J)) (j : Fin J),
            ∑ r ∈ alternativeRoutes J, (if j ∈ r then ((a.1 r).val : ℝ) else 0) = linkOccupancy a j := by
          clear * -
          intro J C a j
          have h : (linkOccupancy a j : ℝ) = ∑ r, if j ∈ r then ((a.1 r).val : ℝ) else 0 := by
            simp [linkOccupancy]
          rw [h]
          refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_
          simp [a.2.1 r hr]
        have LE_deathtot : ∀ (J C : ℕ) (a : NetworkState J C (alternativeRoutes J)),
            ∑ r ∈ alternativeRoutes J, ((a.1 r).val : ℝ) ≤ J * C := by
          clear * - LE_occ LE_routes LE_occsum
          intro J C a
          calc ∑ r ∈ alternativeRoutes J, ((a.1 r).val : ℝ)
              ≤ ∑ r ∈ alternativeRoutes J, ∑ j, (if j ∈ r then ((a.1 r).val : ℝ) else 0) := by
                refine Finset.sum_le_sum fun r hr => ?_
                obtain ⟨j, hj⟩ := (LE_routes J r hr).1
                calc ((a.1 r).val : ℝ) = if j ∈ r then ((a.1 r).val : ℝ) else 0 := by simp [hj]
                  _ ≤ _ := Finset.single_le_sum (f := fun j => if j ∈ r then ((a.1 r).val : ℝ) else 0)
                    (fun i _ => by split_ifs <;> positivity) (Finset.mem_univ j)
            _ = ∑ j, (linkOccupancy a j : ℝ) := by
                rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => LE_occsum J C a j
            _ ≤ ∑ j : Fin J, (C:ℝ) := Finset.sum_le_sum fun j _ => by exact_mod_cast LE_occ J C a j
            _ = J * C := by simp
        have LE_alg : ∀ (nu x xC q j : ℝ), 0 ≤ nu → 0 ≤ x → x ≤ 1 → 0 ≤ xC → xC ≤ 1 → 0 ≤ q → q ≤ 1 → 3 ≤ j →
            |(nu + 2 * nu * xC * q) * x - (nu + nu * (j * xC) * (2 * (j * q - 1) / ((j-1)*(j-2)))) * x| ≤ 18 * nu / j := by
          clear * -
          intro nu x xC q j hnu hx hx1 hC hC1 hq hq1 hj
          have hd : 0 < (j-1)*(j-2) := by apply mul_pos <;> linarith
          have e : (nu + 2 * nu * xC * q) * x - (nu + nu * (j * xC) * (2 * (j * q - 1) / ((j-1)*(j-2)))) * x
              = (2 * nu * xC * x) * ((j - q * (3 * j - 2)) / ((j-1)*(j-2))) := by
            have h1 : j - 1 ≠ 0 := by linarith
            have h2 : j - 2 ≠ 0 := by linarith
            field_simp
            ring
          rw [e, abs_mul]
          have h1 : |(j - q * (3 * j - 2)) / ((j-1)*(j-2))| ≤ 9 / j := by
            rw [abs_div, abs_of_pos hd, div_le_div_iff₀ hd (by linarith)]
            have : |j - q * (3 * j - 2)| ≤ 2 * j := by
              rw [abs_le]; constructor <;> nlinarith
            calc |j - q * (3 * j - 2)| * j ≤ 2 * j * j := by gcongr
              _ ≤ 9 * ((j-1)*(j-2)) := by nlinarith
          have h2 : |2 * nu * xC * x| ≤ 2 * nu := by
            rw [abs_of_nonneg (by positivity)]
            have : xC * x ≤ 1 := by nlinarith
            nlinarith
          calc _ ≤ 2 * nu * (9 / j) := by gcongr
            _ = 18 * nu / j := by ring
        have LE : ∀ (C : ℕ) (nu : ℝ), 0 ≤ nu → ∃ K : ℝ, 0 ≤ K ∧ ∀ J : ℕ, 3 ≤ J →
            ∀ a : NetworkState J C (alternativeRoutes J),
              empirical a ∈ simplex C ∧ ∀ n : Fin C,
              |∑ b, networkGenerator (alternativeArrival J C 0 1 nu) a b *
                  (∑ m ∈ Finset.univ.filter (fun m : Fin (C+1) => m.val ≤ n.val), empirical b m) -
                (((n.val + 1 : ℕ) : ℝ) * empirical a n.succ -
                  trunkBirth C 0 1 nu (empirical a) n * empirical a n.castSucc)| ≤ K / J ∧
              ∑ b, networkGenerator (alternativeArrival J C 0 1 nu) a b *
                  ((∑ m ∈ Finset.univ.filter (fun m : Fin (C+1) => m.val ≤ n.val), empirical b m) -
                   (∑ m ∈ Finset.univ.filter (fun m : Fin (C+1) => m.val ≤ n.val), empirical a m)) ^ 2 ≤ K / J := by
          clear * - LC2 LD0 LD1 LD2 LE_emp LE_cum LE_lt LE_simplex LE_up LE_down LE_sq LE_routes LE_occsum LE_deathtot LE_alg
          intro C nu hnu
          refine ⟨26 * nu + 4 * C, by positivity, ?_⟩
          intro J hJ a
          have hJ0 : (0:ℝ) < J := by positivity
          have hJ3 : (3:ℝ) ≤ J := by exact_mod_cast hJ
          have hsimp := LE_simplex J C a hJ
          refine ⟨hsimp, fun n => ?_⟩
          have hle1 : ∀ m, empirical a m ≤ 1 := fun m => by
            rw [← hsimp.2]; exact Finset.single_le_sum (fun i _ => hsimp.1 i) (Finset.mem_univ m)
          have hLC2 := LC2 J C (alternativeRoutes J) (alternativeArrival J C 0 1 nu) (fun r hr => (LE_routes J r hr).1)
          have hA0 := LD0 J C nu hnu a
          constructor
          · simp_rw [LE_cum]
            have h := hLC2 (fun o => (∑ j, if o j ≤ n.val then (1:ℝ) else 0) / J) a
            simp only [LE_up, LE_down] at h
            have hD : ∑ r ∈ alternativeRoutes J, ((a.1 r).val : ℝ) *
                ((∑ j, if j ∈ r ∧ linkOccupancy a j = n.val + 1 then (1:ℝ) else 0) / J) =
                ((n.val + 1 : ℕ) : ℝ) * empirical a n.succ := by
              rw [LE_emp]
              simp only [← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
              congr 1
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              by_cases hj : linkOccupancy a j = n.val + 1
              · have := LE_occsum J C a j
                simp only [hj, and_true, mul_ite, mul_one, mul_zero] at this ⊢
                rw [this]; simp
              · simp [hj]
            have hB : ∑ r ∈ alternativeRoutes J, (if ∀ j ∈ r, linkOccupancy a j < C then
                  alternativeArrival J C 0 1 nu a r *
                    -((∑ j, if j ∈ r ∧ linkOccupancy a j = n.val then (1:ℝ) else 0) / J) else 0) =
                -((nu + nu * ((J:ℝ) * empirical a (Fin.last C)) *
                  (2 * ((J:ℝ) * (∑ m ∈ Finset.univ.filter (fun m : Fin (C+1) => m.val < C), empirical a m) - 1) /
                  (((J : ℝ) - 1) * ((J : ℝ) - 2)))) * empirical a n.castSucc) := by
              rw [LE_lt, LE_emp, LE_emp, mul_div_cancel₀ _ hJ0.ne', mul_div_cancel₀ _ hJ0.ne']
              have hterm : ∀ r ∈ alternativeRoutes J, (if ∀ j ∈ r, linkOccupancy a j < C then
                  alternativeArrival J C 0 1 nu a r *
                    -((∑ j, if j ∈ r ∧ linkOccupancy a j = n.val then (1:ℝ) else 0) / J) else 0) =
                  -((∑ j, if linkOccupancy a j = n.val then (if j ∈ r ∧ ∀ k ∈ r, linkOccupancy a k < C then
                    alternativeArrival J C 0 1 nu a r else 0) else 0) / J) := by
                intro r _
                by_cases hr : ∀ j ∈ r, linkOccupancy a j < C
                · rw [if_pos hr, mul_neg, ← mul_div_assoc, Finset.mul_sum]
                  congr 2
                  refine Finset.sum_congr rfl fun j _ => ?_
                  by_cases h1 : j ∈ r <;> by_cases h2 : linkOccupancy a j = n.val <;> simp [h1, h2]
                  · intro x hx hx'; exact absurd (hr x hx) (by omega)
                · rw [if_neg hr]
                  simp [hr]
              rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, ← Finset.sum_div, Finset.sum_comm,
                ← mul_div_assoc]
              congr 2
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              by_cases hj : linkOccupancy a j = n.val
              · have h2 := LD2 J C nu hJ hnu a j (by rw [hj]; exact n.2)
                simp only [hj, if_true, Fin.val_last, Fin.val_castSucc, mul_one]
                rw [h2]
                simp
              · simp [hj]
            rw [h, Finset.sum_add_distrib, hD, hB]
            have hq0 : 0 ≤ ∑ m ∈ Finset.univ.filter (fun m : Fin (C+1) => m.val < C), empirical a m :=
              Finset.sum_nonneg fun i _ => hsimp.1 i
            have hq1 : ∑ m ∈ Finset.univ.filter (fun m : Fin (C+1) => m.val < C), empirical a m ≤ 1 := by
              rw [← hsimp.2]
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ => hsimp.1 i
            have htb : trunkBirth C 0 1 nu (empirical a) n = nu + 2 * nu * empirical a (Fin.last C) *
                ∑ m ∈ Finset.univ.filter (fun m : Fin (C+1) => m.val < C), empirical a m := by
              simp [trunkBirth]
            rw [htb]
            have halg := LE_alg nu (empirical a n.castSucc) (empirical a (Fin.last C)) _ J hnu (hsimp.1 _) (hle1 _)
              (hsimp.1 _) (hle1 _) hq0 hq1 hJ3
            have hfin : 18 * nu / (J:ℝ) ≤ (26 * nu + 4 * C) / J := by
              gcongr
              have : (0:ℝ) ≤ C := by positivity
              linarith
            refine le_trans (le_of_eq ?_) (halg.trans hfin)
            congr 1
            ring
          · simp_rw [LE_cum]
            have h := hLC2 (fun o => ((∑ j, if o j ≤ n.val then (1:ℝ) else 0) / J -
              (∑ j, if linkOccupancy a j ≤ n.val then (1:ℝ) else 0) / J) ^ 2) a
            simp only [LE_up, LE_down] at h
            rw [h]
            refine (Finset.sum_le_sum (g := fun r => alternativeArrival J C 0 1 nu a r * (4 / (J:ℝ)^2) +
              ((a.1 r).val : ℝ) * (4 / (J:ℝ)^2)) fun r hr => add_le_add ?_ ?_).trans ?_
            · split_ifs
              · refine mul_le_mul_of_nonneg_left ?_ (hA0 r)
                rw [sub_self, neg_sq]
                simpa using LE_sq J r (fun j => linkOccupancy a j = n.val) (LE_routes J r hr).2
              · have := hA0 r
                positivity
            · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
              rw [sub_self]
              simpa using LE_sq J r (fun j => linkOccupancy a j = n.val + 1) (LE_routes J r hr).2
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← add_mul]
            have h1 := LD1 J C nu hJ hnu a
            have h2 := LE_deathtot J C a
            calc _ ≤ (2 * nu * J + J * C) * (4 / (J:ℝ)^2) := by gcongr
              _ = (8 * nu + 4 * C) / J := by field_simp; ring
              _ ≤ _ := by gcongr; linarith
        have LFa : ∀ (C : ℕ) (p q : Fin (C+1) → ℝ), p ∈ simplex C → q ∈ simplex C → ∀ i,
            (p i - q i)^2 ≤ 4 * ∑ n : Fin C, ((∑ m ∈ Finset.univ.filter (fun m : Fin (C+1) => m.val ≤ n.val), p m) -
              (∑ m ∈ Finset.univ.filter (fun m : Fin (C+1) => m.val ≤ n.val), q m))^2 := by
          clear * -
          intro C p q hp hq i
          set D := ∑ n : Fin C, ((∑ m ∈ Finset.univ.filter (fun m : Fin (C+1) => m.val ≤ n.val), p m) -
              (∑ m ∈ Finset.univ.filter (fun m : Fin (C+1) => m.val ≤ n.val), q m))^2 with hD
          have hD0 : 0 ≤ D := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
          have key : ∀ k : ℕ, ((∑ m ∈ Finset.univ.filter (fun m : Fin (C+1) => m.val < k), p m) -
              (∑ m ∈ Finset.univ.filter (fun m : Fin (C+1) => m.val < k), q m))^2 ≤ D := by
            intro k
            rcases Nat.eq_zero_or_pos k with h0 | h0
            · subst h0; simpa using hD0
            rcases Nat.lt_or_ge C k with h1 | h1
            · have hf : Finset.univ.filter (fun m : Fin (C+1) => m.val < k) = Finset.univ := by
                ext m; have := m.2; simp; omega
              rw [hf, hp.2, hq.2]; simpa using hD0
            · have h2 := Finset.single_le_sum (f := fun n : Fin C => ((∑ m ∈ Finset.univ.filter (fun m : Fin (C+1) => m.val ≤ n.val), p m) -
              (∑ m ∈ Finset.univ.filter (fun m : Fin (C+1) => m.val ≤ n.val), q m))^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ (⟨k-1, by omega⟩ : Fin C))
              have hf : Finset.univ.filter (fun m : Fin (C+1) => m.val < k) = Finset.univ.filter (fun m : Fin (C+1) => m.val ≤ k-1) := by
                ext m; simp; omega
              rw [hf]; exact h2
          have hstep : ∀ r : Fin (C+1) → ℝ, (∑ m ∈ Finset.univ.filter (fun m : Fin (C+1) => m.val < i.val+1), r m) =
              r i + ∑ m ∈ Finset.univ.filter (fun m : Fin (C+1) => m.val < i.val), r m := by
            intro r
            have hf : Finset.univ.filter (fun m : Fin (C+1) => m.val < i.val+1) = insert i (Finset.univ.filter (fun m : Fin (C+1) => m.val < i.val)) := by
              ext m; simp [Fin.ext_iff]; omega
            rw [hf, Finset.sum_insert (by simp)]
          have h1 := key (i.val+1)
          have h2 := key i.val
          rw [hstep, hstep] at h1
          nlinarith [sq_nonneg ((p i - q i) + 2 * ((∑ m ∈ Finset.univ.filter (fun m : Fin (C+1) => m.val < i.val), p m) -
              (∑ m ∈ Finset.univ.filter (fun m : Fin (C+1) => m.val < i.val), q m)))]
        have LFb : ∀ (C : ℕ) (nu : ℝ) (p q : Fin (C+1) → ℝ), 0 ≤ nu → p ∈ simplex C → q ∈ simplex C → ∀ (M : ℝ),
            (∀ i, |p i - q i| ≤ M) → ∀ n : Fin C,
            |(((n.val + 1 : ℕ) : ℝ) * p n.succ - trunkBirth C 0 1 nu p n * p n.castSucc) -
             (((n.val + 1 : ℕ) : ℝ) * q n.succ - trunkBirth C 0 1 nu q n * q n.castSucc)| ≤ (C + 7 * nu) * M := by
          clear * -
          intro C nu p q hnu hp hq M hM n
          have hsum : ∀ r ∈ simplex C, (∑ m ∈ Finset.univ.filter (fun m : Fin (C+1) => m.val < C-0), r m) = 1 - r (Fin.last C) := by
            intro r hr
            have h := hr.2
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun m : Fin (C+1) => m.val < C-0)] at h
            have hf : Finset.univ.filter (fun m : Fin (C+1) => ¬ m.val < C-0) = {Fin.last C} := by
              ext m; have := m.2; simp [Fin.ext_iff]; omega
            rw [hf, Finset.sum_singleton] at h
            linarith
          have hle1 : ∀ r ∈ simplex C, ∀ i, 0 ≤ r i ∧ r i ≤ 1 := by
            intro r hr i
            refine ⟨hr.1 i, ?_⟩
            rw [← hr.2]
            exact Finset.single_le_sum (f := r) (fun j _ => hr.1 j) (Finset.mem_univ i)
          have hn : n.val < C - 0 := by simpa using n.2
          have hT : ∀ r ∈ simplex C, trunkBirth C 0 1 nu r n = nu + 2 * nu * r (Fin.last C) * (1 - r (Fin.last C)) := by
            intro r hr
            have := hsum r hr
            simp only [trunkBirth]
            rw [this, if_pos hn]; simp
          rw [hT p hp, hT q hq]
          have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM n.succ)
          obtain ⟨a0, a1⟩ := hle1 p hp n.castSucc
          obtain ⟨b0, b1⟩ := hle1 q hq n.castSucc
          obtain ⟨c0, c1⟩ := hle1 p hp (Fin.last C)
          obtain ⟨d0, d1⟩ := hle1 q hq (Fin.last C)
          have e1 := hM n.succ
          have e2 := hM n.castSucc
          have e3 := hM (Fin.last C)
          generalize p n.succ = ps at *
          generalize q n.succ = qs at *
          generalize p n.castSucc = pc at *
          generalize q n.castSucc = qc at *
          generalize p (Fin.last C) = pl at *
          generalize q (Fin.last C) = ql at *
          have hnC : ((n.val + 1 : ℕ) : ℝ) ≤ C := by exact_mod_cast n.2
          have hn0 : (0:ℝ) ≤ ((n.val + 1 : ℕ) : ℝ) := by positivity
          generalize ((n.val + 1 : ℕ) : ℝ) = k at *
          have f1 : |k * (ps - qs)| ≤ C * M := by
            rw [abs_mul, abs_of_nonneg hn0]; gcongr
          have f2 : |nu * (pc - qc)| ≤ nu * M := by
            rw [abs_mul, abs_of_nonneg hnu]; gcongr
          have g1 : |(pl - ql) * ((1 - pl) * pc)| ≤ M := by
            rw [abs_mul]
            calc |pl - ql| * |(1-pl)*pc| ≤ M * 1 := by
                  gcongr
                  rw [abs_of_nonneg (by apply mul_nonneg <;> linarith)]
                  nlinarith
              _ = M := mul_one M
          have g2 : |(pl - ql) * (ql * pc)| ≤ M := by
            rw [abs_mul]
            calc |pl - ql| * |ql*pc| ≤ M * 1 := by
                  gcongr
                  rw [abs_of_nonneg (by apply mul_nonneg <;> linarith)]
                  nlinarith
              _ = M := mul_one M
          have g3 : |(pc - qc) * (ql * (1 - ql))| ≤ M := by
            rw [abs_mul]
            calc |pc - qc| * |ql*(1-ql)| ≤ M * 1 := by
                  gcongr
                  rw [abs_of_nonneg (by apply mul_nonneg <;> linarith)]
                  nlinarith
              _ = M := mul_one M
          have f3 : |2 * nu * ((pl - ql) * ((1 - pl) * pc) - (pl - ql) * (ql * pc) + (pc - qc) * (ql * (1 - ql)))| ≤ 6 * nu * M := by
            rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 * nu)]
            have : |(pl - ql) * ((1 - pl) * pc) - (pl - ql) * (ql * pc) + (pc - qc) * (ql * (1 - ql))| ≤ 3 * M := by
              rw [abs_le] at *
              constructor <;> linarith [g1.1, g1.2, g2.1, g2.2, g3.1, g3.2]
            nlinarith
          have hid : k * ps - (nu + 2 * nu * pl * (1 - pl)) * pc - (k * qs - (nu + 2 * nu * ql * (1 - ql)) * qc) =
             k * (ps - qs) - nu * (pc - qc) - 2 * nu * ((pl - ql) * ((1 - pl) * pc) - (pl - ql) * (ql * pc) + (pc - qc) * (ql * (1 - ql))) := by ring
          rw [hid]
          rw [abs_le] at f1 f2 f3 ⊢
          constructor <;> linarith [f1.1, f1.2, f2.1, f2.2, f3.1, f3.2]
        have LFc : ∀ (C : ℕ) (nu : ℝ) (z : Fin (C+1) → ℝ) (y : ℝ≥0 → (Fin (C+1) → ℝ)),
            FluidSolution (trunkBirth C 0 1 nu) z y → ∀ n : Fin C, ∀ t : ℝ, 0 < t →
            HasDerivAt (fun u : ℝ => ∑ m ∈ Finset.univ.filter (fun m : Fin (C+1) => m.val ≤ n.val), y (Real.toNNReal u) m)
              (((n.val + 1 : ℕ) : ℝ) * y (Real.toNNReal t) n.succ -
                  trunkBirth C 0 1 nu (y (Real.toNNReal t)) n * y (Real.toNNReal t) n.castSucc) t := by
          clear * -
          intro C nu z y hy n t ht
          obtain ⟨hc, h0, hs, hode⟩ := hy
          have hcy : Continuous (fun u : ℝ => y (Real.toNNReal u)) := hc.comp continuous_real_toNNReal
          have hci : ∀ i, Continuous (fun u : ℝ => y (Real.toNNReal u) i) := fun i => (continuous_apply i).comp hcy
          have hcg : Continuous (fun u : ℝ => ((n.val + 1 : ℕ) : ℝ) * y (Real.toNNReal u) n.succ -
                  trunkBirth C 0 1 nu (y (Real.toNNReal u)) n * y (Real.toNNReal u) n.castSucc) := by
            have hn : n.val < C - 0 := by simpa using n.2
            simp only [trunkBirth, if_pos hn]
            have := hci
            fun_prop
          have h1 := (hcg.integral_hasStrictDerivAt 0 t).hasDerivAt
          have h2 := h1.const_add (∑ m ∈ Finset.univ.filter (fun m : Fin (C+1) => m.val ≤ n.val), z m)
          refine h2.congr_of_eventuallyEq ?_
          filter_upwards [lt_mem_nhds ht] with u hu
          have := hode n (Real.toNNReal u)
          rw [Real.coe_toNNReal u hu.le] at this
          exact this
        have LF : ∀ (C : ℕ) (nu : ℝ), 0 ≤ nu → ∀ T η : ℝ, 0 < T → 0 < η → ∃ K : ℝ, 0 ≤ K ∧ ∀ J : ℕ, 3 ≤ J →
            ∀ (P : Measure (RBMSensitivity.Cadlag (NetworkState J C (alternativeRoutes J)))),
            IsProbabilityMeasure P → ∀ s,
            LambdaCoalescent.Rates.IsRateChain P (networkGenerator (alternativeArrival J C 0 1 nu)) s (fun t x => x.1 t) →
            ∀ y, FluidSolution (trunkBirth C 0 1 nu) (empirical s) y →
            P {x | ∃ t : ℝ≥0, (t : ℝ) < T ∧ η < dist (empirical (x.1 t)) (y t)} ≤ ENNReal.ofReal (K / J) := by
          clear * - LB1 LB2 LB3 LC1 LD0 LE LFa LFb LFc
          intro C nu hnu T η hT hη
          obtain ⟨K, hK0, hK⟩ := LE C nu hnu
          set B : ℝ := C + 7 * nu with hB
          have hB0 : 0 ≤ B := by positivity
          set L : ℝ := 1 + 4 * C * B ^ 2 with hL
          have hL0 : 0 ≤ L := by positivity
          set K1 : ℝ := 3 * C * K with hK1
          have hK10 : 0 ≤ K1 := by positivity
          set ε : ℝ := Real.exp (-L * T) * (η ^ 2 / 4) with hε
          have hε0 : 0 < ε := by positivity
          refine ⟨K1 * T / ε, by positivity, ?_⟩
          intro J hJ P hP s hchain y hy
          have hJ0 : (0:ℝ) < J := by exact_mod_cast (by omega : 0 < J)
          have : DiscreteTopology (NetworkState J C (alternativeRoutes J)) := ⟨rfl⟩
          have : MeasurableSingletonClass (NetworkState J C (alternativeRoutes J)) := ⟨fun _ => trivial⟩
          set Q := networkGenerator (alternativeArrival J C 0 1 nu) with hQ
          obtain ⟨hoff, hrow⟩ := LC1 J C (alternativeRoutes J) (alternativeArrival J C 0 1 nu) (fun a r => LD0 J C nu hnu a r)
          rw [← hQ] at hoff hrow
          -- cumulative coordinates
          obtain ⟨Sm, hSm⟩ : ∃ Sm : Fin C → (Fin (C+1) → ℝ) → ℝ, ∀ n p, Sm n p = ∑ m ∈ Finset.univ.filter (fun m : Fin (C+1) => m.val ≤ n.val), p m := ⟨_, fun _ _ => rfl⟩
          obtain ⟨b, hb⟩ : ∃ b : Fin C → (Fin (C+1) → ℝ) → ℝ, ∀ n p, b n p = ((n.val + 1 : ℕ) : ℝ) * p n.succ - trunkBirth C 0 1 nu p n * p n.castSucc := ⟨_, fun _ _ => rfl⟩
          have hSm01 : ∀ n, ∀ p ∈ simplex C, 0 ≤ Sm n p ∧ Sm n p ≤ 1 := by
            intro n p hp
            rw [hSm]
            refine ⟨Finset.sum_nonneg (fun i _ => hp.1 i), ?_⟩
            rw [← hp.2]
            exact Finset.sum_le_univ_sum_of_nonneg (fun i => hp.1 i)
          obtain ⟨yy, hyy⟩ : ∃ yy : ℝ → Fin (C+1) → ℝ, ∀ t, yy t = y (Real.toNNReal t) := ⟨_, fun _ => rfl⟩
          have hyys : ∀ t, yy t ∈ simplex C := fun t => by rw [hyy]; exact hy.2.2.1 _
          have hder : ∀ n : Fin C, ∀ t : ℝ, 0 < t → HasDerivAt (fun u => Sm n (yy u)) (b n (yy t)) t := by
            intro n t ht
            simp only [hSm, hb, hyy]
            exact LFc C nu _ y hy n t ht
          have hcyy : ∀ n : Fin C, Continuous (fun u => Sm n (yy u)) := by
            intro n
            simp only [hSm, hyy]
            have : Continuous (fun u : ℝ => y (Real.toNNReal u)) := hy.1.comp continuous_real_toNNReal
            have h2 : ∀ i, Continuous (fun u : ℝ => y (Real.toNNReal u) i) := fun i => (continuous_apply i).comp this
            exact continuous_finset_sum _ (fun i _ => h2 i)
          obtain ⟨D, hD⟩ : ∃ D : (Fin (C+1) → ℝ) → (Fin (C+1) → ℝ) → ℝ, ∀ p q, D p q = ∑ n : Fin C, (Sm n p - Sm n q)^2 := ⟨_, fun _ _ => rfl⟩
          have hD0 : ∀ p q, 0 ≤ D p q := fun p q => by rw [hD]; exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
          have hcoord : ∀ p ∈ simplex C, ∀ q ∈ simplex C, ∀ i, (p i - q i)^2 ≤ 4 * D p q := by
            intro p hp q hq i
            rw [hD]; simp only [hSm]; exact LFa C p q hp hq i
          have hblip : ∀ p ∈ simplex C, ∀ q ∈ simplex C, ∀ n, (b n p - b n q)^2 ≤ 4 * B^2 * D p q := by
            intro p hp q hq n
            have h1 := LFb C nu p q hnu hp hq (Real.sqrt (4 * D p q)) (fun i => by
              rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (hcoord p hp q hq i)) n
            rw [← hb, ← hb, ← hB] at h1
            have h2 : (b n p - b n q)^2 ≤ (B * Real.sqrt (4 * D p q))^2 := by
              rw [← sq_abs]; gcongr
            rw [mul_pow, Real.sq_sqrt (by have := hD0 p q; positivity)] at h2
            linarith only [h2]
          -- generator bounds
          have hg1 : ∀ a n, |∑ c, Q a c * Sm n (empirical c) - b n (empirical a)| ≤ K / J := by
            intro a n
            have := ((hK J hJ a).2 n).1
            simp only [hSm, hb]; exact this
          have hg2 : ∀ a n, ∑ c, Q a c * (Sm n (empirical c) - Sm n (empirical a))^2 ≤ K / J := by
            intro a n
            have := ((hK J hJ a).2 n).2
            simp only [hSm]; exact this
          have hemp : ∀ a : NetworkState J C (alternativeRoutes J), empirical a ∈ simplex C := fun a => (hK J hJ a).1
          have hgen : ∀ a n c0, ∑ c, Q a c * (Sm n (empirical c) - c0)^2 =
              ∑ c, Q a c * (Sm n (empirical c) - Sm n (empirical a))^2 + 2 * (Sm n (empirical a) - c0) * ∑ c, Q a c * Sm n (empirical c) := by
            intro a n c0
            have h : ∑ c, Q a c * (Sm n (empirical c) - c0)^2 =
              ∑ c, Q a c * (Sm n (empirical c) - Sm n (empirical a))^2 + 2 * (Sm n (empirical a) - c0) * ∑ c, Q a c * Sm n (empirical c)
               + (∑ c, Q a c) * (c0^2 - (Sm n (empirical a))^2) := by
              rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl (fun c _ => ?_)
              ring
            rw [h, hrow]; ring
          have hmain : ∀ a, ∀ q ∈ simplex C, -L * D (empirical a) q + (∑ n, 2 * (Sm n (empirical a) - Sm n q) * (- b n q)) +
              ∑ c, Q a c * D (empirical c) q ≤ K1 / J := by
            intro a q hq
            have e1 : ∑ c, Q a c * D (empirical c) q = ∑ n, ∑ c, Q a c * (Sm n (empirical c) - Sm n q)^2 := by
              simp only [hD, Finset.mul_sum]
              rw [Finset.sum_comm]
            have e2 : ∀ n : Fin C, 2 * (Sm n (empirical a) - Sm n q) * (- b n q) + ∑ c, Q a c * (Sm n (empirical c) - Sm n q)^2 ≤
                (Sm n (empirical a) - Sm n q)^2 + 4 * B^2 * D (empirical a) q + 3 * (K / J) := by
              intro n
              rw [hgen]
              have h1 := hg1 a n
              have h2 := hg2 a n
              have h3 := hblip _ (hemp a) q hq n
              have h4 := hSm01 n _ (hemp a)
              have h5 := hSm01 n q hq
              set u := Sm n (empirical a) - Sm n q
              set G := ∑ c, Q a c * Sm n (empirical c)
              have hu : |u| ≤ 1 := by rw [abs_le]; constructor <;> simp only [u] <;> linarith only [h4.1, h4.2, h5.1, h5.2]
              have h6 : |u * (G - b n (empirical a))| ≤ K / J := by
                rw [abs_mul]
                calc |u| * |G - b n (empirical a)| ≤ 1 * (K / J) := by gcongr
                  _ = K / J := one_mul _
              have h7 := (abs_le.mp h6).2
              have h8 : 2 * (u * (b n (empirical a) - b n q)) ≤ u^2 + (b n (empirical a) - b n q)^2 := by
                nlinarith only [sq_nonneg (u - (b n (empirical a) - b n q))]
              have h9 : 2 * u * (- b n q) + (∑ c, Q a c * (Sm n (empirical c) - Sm n (empirical a))^2 + 2 * u * G) =
                2 * (u * (b n (empirical a) - b n q)) + ∑ c, Q a c * (Sm n (empirical c) - Sm n (empirical a))^2 + 2 * (u * (G - b n (empirical a))) := by ring
              rw [h9]
              linarith only [h8, h7, h3, h2]
            have e3 := Finset.sum_le_sum (fun n (_ : n ∈ Finset.univ) => e2 n)
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← hD] at e3
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e3
            rw [e1, hL, hK1]
            have : 3 * (C:ℝ) * K / J = C * (3 * (K / J)) := by ring
            rw [this]
            linarith only [e3]
          -- the space-time function
          obtain ⟨W, hW⟩ : ∃ W : ℝ → NetworkState J C (alternativeRoutes J) → ℝ, ∀ t a, W t a = Real.exp (-L * t) * D (empirical a) (yy t) + K1 / J * (T - t) := ⟨_, fun _ _ => rfl⟩
          have hWc : ∀ a, ContinuousOn (fun t => W t a) (Set.Icc 0 T) := by
            intro a
            apply Continuous.continuousOn
            simp only [hW, hD]
            have h1 : Continuous (fun t : ℝ => Real.exp (-L * t)) := by fun_prop
            have h2 : Continuous (fun t : ℝ => K1 / J * (T - t)) := by fun_prop
            exact (h1.mul (continuous_finset_sum _ (fun n _ => (continuous_const.sub (hcyy n)).pow 2))).add h2
          have hW0 : ∀ t ∈ Set.Icc 0 T, ∀ a, 0 ≤ W t a := by
            intro t ht a
            rw [hW]
            have := hD0 (empirical a) (yy t)
            have h2 : 0 ≤ T - t := by linarith [ht.2]
            positivity
          obtain ⟨W', hW'⟩ : ∃ W' : ℝ → NetworkState J C (alternativeRoutes J) → ℝ, ∀ t a, W' t a =
             (Real.exp (-L * t) * (-L)) * D (empirical a) (yy t) + Real.exp (-L * t) * (∑ n, 2 * (Sm n (empirical a) - Sm n (yy t)) * (- b n (yy t))) - K1 / J := ⟨_, fun _ _ => rfl⟩
          have hWd : ∀ t ∈ Set.Ioo 0 T, ∀ a, HasDerivAt (fun t => W t a) (W' t a) t := by
            intro t ht a
            have h1 : HasDerivAt (fun t => Real.exp (-L * t)) (Real.exp (-L * t) * (-L)) t := by
              have := ((hasDerivAt_id t).const_mul (-L)).exp
              simpa using this
            have h2 : HasDerivAt (fun t => D (empirical a) (yy t)) (∑ n, 2 * (Sm n (empirical a) - Sm n (yy t)) * (- b n (yy t))) t := by
              simp only [hD]
              apply HasDerivAt.fun_sum
              intro n _
              have := ((hder n t ht.1).const_sub (Sm n (empirical a))).fun_pow 2
              simpa using this
            have h3 : HasDerivAt (fun t => K1 / J * (T - t)) (K1 / J * (-1)) t := by
              have := ((hasDerivAt_id t).const_sub T).const_mul (K1 / J)
              simpa using this
            have h4 := (h1.mul h2).add h3
            have e : W' t a = Real.exp (-L * t) * (-L) * D (empirical a) (yy t) + Real.exp (-L * t) * (∑ n, 2 * (Sm n (empirical a) - Sm n (yy t)) * (- b n (yy t))) + K1 / J * (-1) := by
              rw [hW']; ring
            rw [e]
            simp only [hW]
            exact h4
          have hWle : ∀ t ∈ Set.Ioo 0 T, ∀ a, W' t a + ∑ c, Q a c * W t c ≤ 0 := by
            intro t ht a
            have e1 : ∑ c, Q a c * W t c = Real.exp (-L * t) * ∑ c, Q a c * D (empirical c) (yy t) := by
              have : ∑ c, Q a c * W t c = Real.exp (-L * t) * ∑ c, Q a c * D (empirical c) (yy t) + (∑ c, Q a c) * (K1 / J * (T - t)) := by
                rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl (fun c _ => ?_)
                rw [hW]; ring
              rw [this, hrow]; ring
            rw [e1, hW']
            have h1 := hmain a (yy t) (hyys t)
            have h2 : Real.exp (-L * t) ≤ 1 := by
              rw [Real.exp_le_one_iff]; have := mul_nonneg hL0 ht.1.le; linarith only [this]
            have h3 := Real.exp_pos (-L * t)
            have h4 : 0 ≤ K1 / J := by positivity
            calc _ = Real.exp (-L * t) * (-L * D (empirical a) (yy t) + (∑ n, 2 * (Sm n (empirical a) - Sm n (yy t)) * (- b n (yy t))) +
              ∑ c, Q a c * D (empirical c) (yy t)) - K1 / J := by ring
              _ ≤ Real.exp (-L * t) * (K1 / J) - K1 / J := by gcongr
              _ ≤ 0 := by
                have := mul_le_mul_of_nonneg_right h2 h4
                linarith only [this]
          have hstep := LB2 _ Q hoff hrow T W W' hWc hWd hWle
          have hfin := LB3 _ P Q s hchain hP (LB1 _ Q hoff hrow) T W hT hWc hW0 hstep ε hε0
          have hW00 : W 0 s = K1 / J * T := by
            have : yy 0 = empirical s := by rw [hyy]; simpa using hy.2.1
            rw [hW, this, hD]; simp
          rw [hW00] at hfin
          have he : K1 / J * T / ε = K1 * T / ε / J := by ring
          rw [he] at hfin
          refine le_trans (measure_mono ?_) hfin
          rintro x ⟨t, ht, hdist⟩
          refine ⟨t, ht, ?_⟩
          have hex : ∃ i, η < dist (empirical (x.1 t) i) (y t i) := by
            by_contra hcon
            push Not at hcon
            exact absurd ((dist_pi_le_iff hη.le).2 hcon) (not_le.2 hdist)
          obtain ⟨i, hi⟩ := hex
          have hyt : yy (t:ℝ) = y t := by rw [hyy, Real.toNNReal_coe]
          have h1 := hcoord _ (hemp (x.1 t)) _ (hyys t) i
          rw [hyt] at h1
          rw [Real.dist_eq] at hi
          have h2 : η^2 < (empirical (x.1 t) i - y t i)^2 := by
            rw [← sq_abs (empirical (x.1 t) i - y t i)]; gcongr
          rw [hW, hε, hyt]
          have h3 : Real.exp (-L * T) ≤ Real.exp (-L * t) := by
            apply Real.exp_le_exp.2; have := mul_le_mul_of_nonneg_left ht.le hL0; linarith only [this]
          have h4 : 0 ≤ K1 / J * (T - t) := by
            have : 0 ≤ T - (t:ℝ) := by linarith only [ht]
            exact mul_nonneg (div_nonneg hK10 hJ0.le) this
          have h5 : η^2/4 < D (empirical (x.1 t)) (y t) := by linarith only [h1, h2]
          have h6 : Real.exp (-L * T) * (η^2/4) ≤ Real.exp (-L * t) * (η^2/4) := by gcongr
          have h7 : Real.exp (-L * t) * (η^2/4) < Real.exp (-L * t) * D (empirical (x.1 t)) (y t) := by gcongr
          linarith only [h4, h6, h7]
        have LG : ∀ (C : ℕ) (F : (Fin (C+1) → ℝ) → (ℝ≥0 → (Fin (C+1) → ℝ))),
            (∀ z, Continuous (F z)) →
            (∃ L : ℝ, 0 ≤ L ∧ ∀ z w t, dist (F z t) (F w t) ≤ Real.exp (L * t) * dist z w) →
            ∀ f : (ℝ≥0 → (Fin (C+1) → ℝ)) → ℝ,
            (∀ (xs : ℕ → RBMSensitivity.Cadlag (Fin (C+1) → ℝ)) (x : RBMSensitivity.Cadlag (Fin (C+1) → ℝ)),
              J1Converges xs x → Filter.Tendsto (fun k => f (xs k).1) Filter.atTop (nhds (f x.1))) →
            Continuous (fun z => f (F z)) ∧
            ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ z ∈ simplex C, ∀ x : RBMSensitivity.Cadlag (Fin (C+1) → ℝ),
              (∀ t : ℝ≥0, (t : ℝ) < (N:ℝ) + 1 → dist (x.1 t) (F z t) ≤ 1 / ((N:ℝ) + 1)) → |f x.1 - f (F z)| ≤ δ := by
          clear * -
          intro C F hF hL f hf
          obtain ⟨L, hL0, hL⟩ := hL
          have hcad : ∀ z, RBMSensitivity.IsRCLL (F z) := fun z t =>
            ⟨(hF z).continuousWithinAt, F z t, ((hF z).tendsto t).mono_left nhdsWithin_le_nhds⟩
          have hJ : ∀ (xs : ℕ → RBMSensitivity.Cadlag (Fin (C+1) → ℝ)) (x : RBMSensitivity.Cadlag (Fin (C+1) → ℝ)),
              (∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∀ᶠ k in Filter.atTop, ∀ t : ℝ≥0, t ≤ T → dist ((xs k).1 t) (x.1 t) < ε) →
              J1Converges xs x := by
            intro xs x h T _ _ ε hε
            filter_upwards [h T ε hε] with k hk
            refine ⟨OrderIso.refl _, fun t => ⟨by simpa using hε, hk t.1 t.2.2⟩⟩
          have hFF : ∀ (zs : ℕ → (Fin (C+1) → ℝ)) z, Filter.Tendsto zs Filter.atTop (nhds z) →
              ∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∀ᶠ k in Filter.atTop, ∀ t : ℝ≥0, t ≤ T → dist (F (zs k) t) (F z t) < ε := by
            intro zs z hz T ε hε
            have h1 : Filter.Tendsto (fun k => Real.exp (L * T) * dist (zs k) z) Filter.atTop (nhds (Real.exp (L * T) * 0)) :=
              (tendsto_iff_dist_tendsto_zero.1 hz).const_mul _
            rw [mul_zero] at h1
            filter_upwards [h1.eventually (gt_mem_nhds hε)] with k hk t ht
            refine lt_of_le_of_lt (hL _ _ _) (lt_of_le_of_lt ?_ hk)
            have : (t:ℝ) ≤ T := by exact_mod_cast ht
            gcongr
          have hgc : ∀ (zs : ℕ → (Fin (C+1) → ℝ)) z, Filter.Tendsto zs Filter.atTop (nhds z) →
              Filter.Tendsto (fun k => f (F (zs k))) Filter.atTop (nhds (f (F z))) := by
            intro zs z hz
            exact hf (fun k => ⟨F (zs k), hcad _⟩) ⟨F z, hcad z⟩ (hJ _ _ (hFF zs z hz))
          refine ⟨?_, ?_⟩
          · apply continuous_iff_seqContinuous.2
            intro zs z hz
            exact hgc zs z hz
          · intro δ hδ
            by_contra hcon
            push Not at hcon
            choose z hz x hx hbad using hcon
            have hcomp : IsCompact (simplex C) := isCompact_stdSimplex ℝ (Fin (C+1))
            obtain ⟨z0, hz0, φ, hφ, hlim⟩ := hcomp.tendsto_subseq hz
            have h1 : Filter.Tendsto (fun k => f (F (z (φ k)))) Filter.atTop (nhds (f (F z0))) := hgc _ _ hlim
            have h2 : Filter.Tendsto (fun k => f (x (φ k)).1) Filter.atTop (nhds (f (F z0))) := by
              refine hf (fun k => x (φ k)) ⟨F z0, hcad z0⟩ (hJ _ _ ?_)
              intro T ε hε
              have e1 := hFF _ _ hlim T (ε/2) (by linarith)
              obtain ⟨N1, hN1⟩ := exists_nat_gt (T:ℝ)
              obtain ⟨N2, hN2⟩ := exists_nat_one_div_lt (show 0 < ε/2 by linarith)
              filter_upwards [e1, Filter.eventually_ge_atTop (max N1 N2)] with k hk hkN t ht
              have hk1 : (N1:ℝ) ≤ φ k := by exact_mod_cast (le_trans (le_max_left _ _) (hkN.trans (hφ.id_le k)))
              have hk2 : (N2:ℝ) ≤ φ k := by exact_mod_cast (le_trans (le_max_right _ _) (hkN.trans (hφ.id_le k)))
              have ht' : (t:ℝ) ≤ T := by exact_mod_cast ht
              have a1 := hx (φ k) t (by linarith)
              have a2 := hk t ht
              have a3 : 1 / ((φ k : ℝ) + 1) ≤ 1 / ((N2:ℝ) + 1) := by gcongr
              calc dist ((x (φ k)).1 t) (F z0 t) ≤ dist ((x (φ k)).1 t) (F (z (φ k)) t) + dist (F (z (φ k)) t) (F z0 t) := dist_triangle _ _ _
                _ < ε := by simp only [Function.comp] at a2; linarith
            have h3 := (h2.sub h1).abs
            rw [sub_self, abs_zero] at h3
            have h4 := h3.eventually (gt_mem_nhds hδ)
            obtain ⟨k, hk⟩ := h4.exists
            exact absurd (hbad (φ k)) (not_lt.2 hk.le)
        have LH : ∀ (C : ℕ) (nu : ℝ), 0 ≤ nu → ∀ F : (Fin (C+1) → ℝ) → (ℝ≥0 → (Fin (C+1) → ℝ)),
            (∀ z ∈ simplex C, FluidSolution (trunkBirth C 0 1 nu) z (F z)) →
            ∀ T η : ℝ, 0 < T → 0 < η → ∃ K : ℝ, 0 ≤ K ∧ ∀ J : ℕ, 3 ≤ J →
            ∀ (P : Measure (RBMSensitivity.Cadlag (NetworkState J C (alternativeRoutes J)))),
            RandomRateChain P (networkGenerator (alternativeArrival J C 0 1 nu)) →
            P {x | ∃ t : ℝ≥0, (t : ℝ) < T ∧ η < dist (empirical (x.1 t)) (F (empirical (x.1 0)) t)} ≤ ENNReal.ofReal (K / J) := by
          clear * - LE LF
          intro C nu hnu F hF T η hT hη
          obtain ⟨K, hK0, hK⟩ := LF C nu hnu T η hT hη
          refine ⟨K, hK0, ?_⟩
          intro J hJ P hP
          obtain ⟨hprob, hP⟩ := hP
          obtain ⟨E, hE⟩ : ∃ E : Set (RBMSensitivity.Cadlag (NetworkState J C (alternativeRoutes J))), E = {x | ∃ t : ℝ≥0, (t : ℝ) < T ∧ η < dist (empirical (x.1 t)) (F (empirical (x.1 0)) t)} := ⟨_, rfl⟩
          have hm0 : Measurable (fun x : RBMSensitivity.Cadlag (NetworkState J C (alternativeRoutes J)) => x.1 0) :=
            Measurable.of_comap_le (le_iSup (fun t : ℝ≥0 => MeasurableSpace.comap (fun ζ : RBMSensitivity.Cadlag (NetworkState J C (alternativeRoutes J)) => ζ.1 t) inferInstance) 0)
          have hA : ∀ s, MeasurableSet {x : RBMSensitivity.Cadlag (NetworkState J C (alternativeRoutes J)) | x.1 0 = s} := fun s =>
            hm0 (show MeasurableSet ({s} : Set _) from trivial)
          have hsimp : ∀ s : NetworkState J C (alternativeRoutes J), empirical s ∈ simplex C := by
            intro s
            obtain ⟨K2, _, hK2⟩ := LE C nu hnu
            exact (hK2 J hJ s).1
          rw [← hE]
          have hs : ∀ s, P (E ∩ {x | x.1 0 = s}) ≤ P {x | x.1 0 = s} * ENNReal.ofReal (K / J) := by
            intro s
            by_cases h0 : P {x | x.1 0 = s} = 0
            · rw [h0, zero_mul]
              exact (measure_mono_null Set.inter_subset_right h0).le
            · have hfin : P {x | x.1 0 = s} ≠ ⊤ := measure_ne_top _ _
              have hpr : IsProbabilityMeasure ((P {x | x.1 0 = s})⁻¹ • P.restrict {x | x.1 0 = s}) := by
                constructor
                rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul, ENNReal.inv_mul_cancel h0 hfin]
              have h1 := hK J hJ _ hpr s (hP s h0) (F (empirical s)) (hF _ (hsimp s))
              rw [Measure.smul_apply, Measure.restrict_apply' (hA s), smul_eq_mul] at h1
              have h2 : E ∩ {x | x.1 0 = s} ⊆ {x | ∃ t : ℝ≥0, (t : ℝ) < T ∧ η < dist (empirical (x.1 t)) (F (empirical s) t)} ∩ {x | x.1 0 = s} := by
                rintro x ⟨hx, hx0⟩
                rw [hE] at hx
                refine ⟨?_, hx0⟩
                have hx0' : x.1 0 = s := hx0
                obtain ⟨t, ht, hd⟩ := hx
                rw [hx0'] at hd
                exact ⟨t, ht, hd⟩
              calc P (E ∩ {x | x.1 0 = s}) ≤ P ({x | ∃ t : ℝ≥0, (t : ℝ) < T ∧ η < dist (empirical (x.1 t)) (F (empirical s) t)} ∩ {x | x.1 0 = s}) := measure_mono h2
                _ = P {x | x.1 0 = s} * ((P {x | x.1 0 = s})⁻¹ * P ({x | ∃ t : ℝ≥0, (t : ℝ) < T ∧ η < dist (empirical (x.1 t)) (F (empirical s) t)} ∩ {x | x.1 0 = s})) := by
                    rw [← mul_assoc, ENNReal.mul_inv_cancel h0 hfin, one_mul]
                _ ≤ _ := by gcongr
          have hcover : E ⊆ ⋃ s, (E ∩ {x | x.1 0 = s}) := by
            intro x hx
            exact Set.mem_iUnion.2 ⟨x.1 0, hx, rfl⟩
          have hdisj : ∑ s, P {x : RBMSensitivity.Cadlag (NetworkState J C (alternativeRoutes J)) | x.1 0 = s} = 1 := by
            have := sum_measure_preimage_singleton (μ := P) (Finset.univ : Finset (NetworkState J C (alternativeRoutes J)))
              (f := fun x : RBMSensitivity.Cadlag (NetworkState J C (alternativeRoutes J)) => x.1 0) (fun s _ => hA s)
            rw [Finset.coe_univ, Set.preimage_univ, measure_univ] at this
            exact this
          calc P E ≤ P (⋃ s, (E ∩ {x | x.1 0 = s})) := measure_mono hcover
            _ ≤ ∑ s, P (E ∩ {x | x.1 0 = s}) := measure_iUnion_fintype_le _ _
            _ ≤ ∑ s, P {x | x.1 0 = s} * ENNReal.ofReal (K / J) := Finset.sum_le_sum (fun s _ => hs s)
            _ = ENNReal.ofReal (K / J) := by rw [← Finset.sum_mul, hdisj, one_mul]
        clear LAglob LAabel LB1a LB1d LB1 LB2 LB3mass LB3grid LB3 LC0 LC1 LC2 LD0 LDswap LDpair LDcard LDarr LD1 LD2 LE_emp LE_occ LE_cum LE_lt LE_simplex LE_up LE_down LE_sq LE_routes LE_occsum LE_deathtot LE_alg LFa LFb LFc LF
        obtain ⟨F, hFc, hFL, hFs⟩ := LA C nu hnu
        refine ⟨F, ?_, hFs, ?_⟩
        · obtain ⟨L, hL0, hL⟩ := hFL
          refine measurable_pi_lambda _ (fun t => Continuous.measurable ?_)
          refine (LipschitzWith.of_dist_le_mul (K := ⟨Real.exp (L * t), (Real.exp_pos _).le⟩) (fun z w => hL z w t)).continuous
        intro f hfm hfb hfc
        have hFm : Measurable F := by
          obtain ⟨L, hL0, hL⟩ := hFL
          refine measurable_pi_lambda _ (fun t => Continuous.measurable ?_)
          refine (LipschitzWith.of_dist_le_mul (K := ⟨Real.exp (L * t), (Real.exp_pos _).le⟩) (fun z w => hL z w t)).continuous
        obtain ⟨hgc, hunif⟩ := LG C F hFc hFL f hfc
        obtain ⟨bd, hbd⟩ := hfb
        have hbd0 : 0 ≤ bd := (abs_nonneg _).trans (hbd (fun _ _ => 0))
        rw [integral_map hFm.aemeasurable hfm.aestronglyMeasurable]
        have hlim := hinit (fun z => f (F z)) hgc ⟨bd, fun z => hbd _⟩
        have hev : ∀ J, Measurable (fun (x : RBMSensitivity.Cadlag (NetworkState J C (alternativeRoutes J))) (t : ℝ≥0) => empirical (x.1 t)) := by
          intro J
          refine measurable_pi_lambda _ (fun t => ?_)
          have h1 : Measurable (fun x : RBMSensitivity.Cadlag (NetworkState J C (alternativeRoutes J)) => x.1 t) :=
            Measurable.of_comap_le (le_iSup (fun t : ℝ≥0 => MeasurableSpace.comap (fun ζ : RBMSensitivity.Cadlag (NetworkState J C (alternativeRoutes J)) => ζ.1 t) inferInstance) t)
          have h2 : Measurable (empirical : NetworkState J C (alternativeRoutes J) → _) := fun _ _ => trivial
          exact h2.comp h1
        have e1 : ∀ J, ∫ x, f x ∂(empiricalLaw (P J)) = ∫ x, f (fun t => empirical (x.1 t)) ∂(P J) := by
          intro J
          rw [empiricalLaw, integral_map (hev J).aemeasurable hfm.aestronglyMeasurable]
        have e2 : ∀ J, ∫ x, f (F x) ∂((empiricalLaw (P J)).map (fun x => x 0)) = ∫ x, f (F (empirical (x.1 0))) ∂(P J) := by
          intro J
          rw [empiricalLaw, Measure.map_map (measurable_pi_apply 0) (hev J)]
          exact integral_map (f := fun z => f (F z)) ((measurable_pi_apply 0).comp (hev J)).aemeasurable (hfm.comp hFm).aestronglyMeasurable
        simp only [e2] at hlim
        simp only [e1]
        have hdiff : Filter.Tendsto (fun J => ∫ x, f (fun t => empirical (x.1 t)) ∂(P J) - ∫ x, f (F (empirical (x.1 0))) ∂(P J)) Filter.atTop (nhds 0) := by
          rw [Metric.tendsto_atTop]
          intro δ hδ
          obtain ⟨N, hN⟩ := hunif (δ/4) (by linarith)
          obtain ⟨K, hK0, hK⟩ := LH C nu hnu F (fun z hz => (hFs z hz).1) ((N:ℝ)+1) (1/((N:ℝ)+1)) (by positivity) (by positivity)
          obtain ⟨N2, hN2⟩ := exists_nat_gt (2 * bd * K / (δ/4))
          refine ⟨max 3 N2, fun J hJ => ?_⟩
          have hJ3 : 3 ≤ J := (le_max_left _ _).trans hJ
          have hJ2 : (N2:ℝ) ≤ J := by exact_mod_cast (le_max_right _ _).trans hJ
          have hJ0 : (0:ℝ) < J := by exact_mod_cast (by omega : 0 < J)
          have hPJ := hP J hJ3
          have hprob : IsProbabilityMeasure (P J) := hPJ.1
          have hb := hK J hJ3 (P J) hPJ
          obtain ⟨E, hE⟩ : ∃ E, E = toMeasurable (P J) {x : RBMSensitivity.Cadlag (NetworkState J C (alternativeRoutes J)) | ∃ t : ℝ≥0, (t : ℝ) < (N:ℝ)+1 ∧ 1/((N:ℝ)+1) < dist (empirical (x.1 t)) (F (empirical (x.1 0)) t)} := ⟨_, rfl⟩
          have hEm : MeasurableSet E := by rw [hE]; exact measurableSet_toMeasurable _ _
          have hEb : (P J).real E ≤ K / J := by
            rw [measureReal_def, hE, measure_toMeasurable]
            exact ENNReal.toReal_le_of_le_ofReal (by positivity) hb
          have hi1 : Integrable (fun x : RBMSensitivity.Cadlag (NetworkState J C (alternativeRoutes J)) => f (fun t => empirical (x.1 t))) (P J) :=
            Integrable.of_bound (hfm.comp (hev J)).aestronglyMeasurable bd (Filter.Eventually.of_forall (fun x => hbd _))
          have hi2 : Integrable (fun x : RBMSensitivity.Cadlag (NetworkState J C (alternativeRoutes J)) => f (F (empirical (x.1 0)))) (P J) :=
            Integrable.of_bound ((hfm.comp hFm).comp ((measurable_pi_apply 0).comp (hev J))).aestronglyMeasurable bd (Filter.Eventually.of_forall (fun x => hbd _))
          rw [dist_zero_right, ← integral_sub hi1 hi2]
          have hi3 : Integrable (fun x => δ/4 + E.indicator (fun _ => 2 * bd) x) (P J) :=
            (integrable_const _).add ((integrable_const _).indicator hEm)
          have hbound := norm_integral_le_of_norm_le hi3 (f := fun x : RBMSensitivity.Cadlag (NetworkState J C (alternativeRoutes J)) => f (fun t => empirical (x.1 t)) - f (F (empirical (x.1 0)))) (Filter.Eventually.of_forall (fun x => by
            by_cases hx : x ∈ E
            · rw [Set.indicator_of_mem hx, Real.norm_eq_abs]
              have a1 := hbd (fun t => empirical (x.1 t))
              have a2 := hbd (F (empirical (x.1 0)))
              rw [abs_le] at a1 a2 ⊢
              constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
            · rw [Set.indicator_of_notMem hx, add_zero, Real.norm_eq_abs]
              have hcad : RBMSensitivity.IsRCLL (fun t => empirical (x.1 t)) := by
                have : DiscreteTopology (NetworkState J C (alternativeRoutes J)) := ⟨rfl⟩
                have hce : Continuous (empirical : NetworkState J C (alternativeRoutes J) → _) := continuous_of_discreteTopology
                intro t
                obtain ⟨h1, l, h2⟩ := x.2 t
                exact ⟨hce.continuousAt.comp_continuousWithinAt h1, empirical l, (hce.tendsto l).comp h2⟩
              refine hN (empirical (x.1 0)) ?_ ⟨fun t => empirical (x.1 t), hcad⟩ ?_
              · obtain ⟨K2, _, hK2⟩ := LE C nu hnu
                exact (hK2 J hJ3 _).1
              · intro t ht
                by_contra hcon
                apply hx
                rw [hE]
                exact subset_toMeasurable _ _ ⟨t, ht, not_le.1 hcon⟩))
          refine lt_of_le_of_lt hbound ?_
          rw [integral_add (integrable_const _) ((integrable_const _).indicator hEm), integral_indicator_const _ hEm, integral_const, probReal_univ]
          simp only [smul_eq_mul, one_mul]
          have h5 : 2 * bd * K / (δ/4) < J := lt_of_lt_of_le hN2 hJ2
          rw [div_lt_iff₀ (by linarith)] at h5
          have h6 : (P J).real E * (2 * bd) ≤ K / J * (2 * bd) := by gcongr
          have h7 : K / J * (2 * bd) ≤ δ/4 := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hJ0]; linarith
          linarith
        have := hdiff.add hlim
        simpa using this
