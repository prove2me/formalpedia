-- Prove2me | solution 1 for MaxPressure.FluidStab.Supplement.stability_requires_static_planning
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:11:30.436461+00:00
-- url     : https://prove2.me/submissions/55254b4e-6a0f-4a85-a1d3-27fdea2fd9d6

import Mathlib
import Definitions.hex_85.hex_f5.Def_MaxPressure_FluidStab_Supplement_Histories

open MaxPressure
open MaxPressure.FluidStab
open MaxPressure.FluidStab.Supplement

open MeasureTheory Filter Topology

theorem solution
    {I J K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (N : FluidStab.Network I J K) (P : Throughput.Primitives I J Ω)
    (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (hN : N.Standing) (hP : P.Valid (throughputNetwork N) Pr)
    (hstable : ∃ p : Policy I J Ω,
      Admissible N P Pr p false ∧ Stable N Pr p false) :
    ∃ x : Fin J → ℝ, ∃ ρ : ℝ, ρ ≤ 1 ∧ LPFeasible N x ρ := by
      classical
      obtain ⟨p, hadm, hstab⟩ := hstable
      obtain ⟨hA01, hB01, hBne, hIS, hAk, hAin, hinp, hinpk, hm, hPnn, hP00⟩ := hN
      obtain ⟨hη0, -, -, hPhiB, hPhi00, hPhisum, hPhi0, hPhimono, hgood⟩ := hP
      have hI : 1 ≤ I := by
        by_contra hI
        obtain ⟨ω, -⟩ := hgood.exists
        obtain ⟨j, hj, -⟩ := hinp
        have h1 := hPhisum j 0 1 ω le_rfl hj
        have h2 := hPhi00 j 1 ω le_rfl
        have : ∀ i' : Fin (I+1), i' = 0 := fun i' => Fin.ext (by omega)
        rw [Fintype.sum_eq_single 0 (fun i' hi' => absurd (this i') hi')] at h1
        omega
      have L1 : ∀ (a : ℕ → ℝ) (c α β : ℝ) (g : ℕ → ℕ), Tendsto (fun k : ℕ => a k / k) atTop (𝓝 c) →
          (∀ n, (g n : ℝ) ≤ α * n + β) →
          Tendsto (fun n : ℕ => (a (g n) - c * g n) / n) atTop (𝓝 0) := by
        intro a c α β g ha hg
        rw [Metric.tendsto_atTop]
        intro ε hε
        set ε' := ε / (2 * (|α| + 1)) with hε'
        have hε'pos : 0 < ε' := by positivity
        obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 ha ε' hε'pos
        set C := ∑ k ∈ Finset.range (K+1), |a k - c * k| with hC
        have hC0 : 0 ≤ C := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
        have hbound : ∀ k : ℕ, |a k - c * k| ≤ ε' * k + C := by
          intro k
          by_cases hk : k ≤ K
          · have : |a k - c * k| ≤ C := Finset.single_le_sum (f := fun k => |a k - c * k|)
              (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))
            have : 0 ≤ ε' * k := by positivity
            linarith
          · have hk1 := hK k (by omega)
            rw [Real.dist_eq] at hk1
            have hkpos : (0:ℝ) < k := by
              have : 0 < k := by omega
              exact_mod_cast this
            have : a k / k - c = (a k - c * k) / k := by field_simp
            rw [this, abs_div, abs_of_pos hkpos, div_lt_iff₀ hkpos] at hk1
            linarith
        obtain ⟨N0, hN0⟩ := exists_nat_gt ((ε' * |β| + C) * 2 / ε)
        refine ⟨N0 + 1, fun n hn => ?_⟩
        have hnpos : (0:ℝ) < n := by
          have : 0 < n := by omega
          exact_mod_cast this
        have hN0n : (N0:ℝ) + 1 ≤ n := by exact_mod_cast hn
        rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hnpos, div_lt_iff₀ hnpos]
        have h1 := hbound (g n)
        have h2 := hg n
        have h3 : ε' * (g n) ≤ ε' * (|α| * n + |β|) := by
          apply mul_le_mul_of_nonneg_left _ hε'pos.le
          have := le_abs_self α
          have := le_abs_self β
          nlinarith
        have h4 : ε' * |α| ≤ ε / 2 := by
          rw [hε', div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [abs_nonneg α]
        have h5 : (ε' * |β| + C) < ε / 2 * n := by
          have : (ε' * |β| + C) * 2 / ε < n := by linarith
          rw [div_lt_iff₀ hε] at this
          linarith
        nlinarith [mul_le_mul_of_nonneg_right h4 hnpos.le]
      let s : InitialState I J := ⟨fun _ => 0, fun _ => none, fun _ _ => 0, fun _ _ => ⟨1, by omega⟩⟩
      have hs : s.Legal N false := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [s, Fin.ext_iff]
      obtain ⟨-, hLae⟩ := hadm s hs
      have hSae := hstab s hs
      obtain ⟨ω, hgω, hLω, hSω⟩ := (hgood.and (hLae.and hSae)).exists
      obtain ⟨-, -, -, -, -, -, hV, -, hT, hrate, -, -, -, -, hZ, -⟩ := hLω
      set h := p s ω with hh
      have hV' : ∀ j (t : ℝ), 0 ≤ t →
          BellWilliams2001.ThresholdPolicy.partialSum (fun l => P.eta j l ω) (finished h j t) ≤ h.T t j ∧
          h.T t j ≤ BellWilliams2001.ThresholdPolicy.partialSum (fun l => P.eta j l ω) (finished h j t + 1) :=
        fun j t ht => hV j t ht
      have hZ' : ∀ (t : ℝ) i, 0 ≤ t → h.Z t i = ∑ i' : Fin (I + 1), ∑ j : Fin J,
          (P.Phi j i' i.succ (finished h j t * if N.B j i' = 1 then 1 else 0) ω : ℝ) -
          ∑ j, (finished h j t : ℝ) * N.B j i.succ := by
        intro t i ht
        have := hZ t i ht
        simpa [s, delayedPrimitives] using this
      have hS' : ∀ i, Tendsto (fun t : ℝ => h.Z t i / t) atTop (𝓝 0) := hSω
      have hgV : ∀ j, Tendsto (fun n : ℕ =>
          BellWilliams2001.ThresholdPolicy.partialSum (fun l => P.eta j l ω) n / n) atTop (𝓝 (N.m j)) :=
        hgω.1
      have hgPhi : ∀ j i i', Tendsto (fun l : ℕ => (P.Phi j i i' l ω : ℝ) / l) atTop (𝓝 (N.P j i i')) :=
        hgω.2
      have hrate' : ∀ u : ℝ, 0 ≤ u → (∀ j, 0 ≤ h.rate u j) ∧ (∀ k, ∑ j, N.A k j * h.rate u j ≤ 1) ∧
          (∀ k, N.inputProc k → ∑ j, N.A k j * h.rate u j = 1) := fun u hu => hrate u hu
      have hTint : ∀ j (t : ℝ), 0 ≤ t → IntervalIntegrable (fun u => h.rate u j) volume 0 t := by
        intro j t ht
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
        exact (((hT j).2.2 t ht).1)
      have hsumint : ∀ k (t : ℝ), 0 ≤ t →
          ∑ j, N.A k j * h.T t j = ∫ u in (0:ℝ)..t, ∑ j, N.A k j * h.rate u j := by
        intro k t ht
        rw [intervalIntegral.integral_finsetSum (fun j _ => (hTint j t ht).const_mul _)]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [intervalIntegral.integral_const_mul, ((hT j).2.2 t ht).2]
      have hT0 : ∀ j (t : ℝ), 0 ≤ t → 0 ≤ h.T t j := by
        intro j t ht
        rw [((hT j).2.2 t ht).2]
        exact intervalIntegral.integral_nonneg ht (fun u hu => (hrate' u hu.1).1 j)
      have hTA : ∀ k (t : ℝ), 0 ≤ t → ∑ j, N.A k j * h.T t j ≤ t := by
        intro k t ht
        rw [hsumint k t ht]
        have hi : IntervalIntegrable (fun u => ∑ j, N.A k j * h.rate u j) volume 0 t := by
          have := IntervalIntegrable.sum (s := Finset.univ) (fun j _ => (hTint j t ht).const_mul (N.A k j))
          have e : (fun u => ∑ j, N.A k j * h.rate u j) = ∑ j, fun u => N.A k j * h.rate u j := by
            ext u; simp [Finset.sum_apply]
          rw [e]; exact this
        calc (∫ u in (0:ℝ)..t, ∑ j, N.A k j * h.rate u j) ≤ ∫ u in (0:ℝ)..t, (1:ℝ) :=
              intervalIntegral.integral_mono_on ht hi intervalIntegrable_const
                (fun u hu => (hrate' u hu.1).2.1 k)
          _ = t := by simp
      have hTin : ∀ k (t : ℝ), 0 ≤ t → N.inputProc k → ∑ j, N.A k j * h.T t j = t := by
        intro k t ht hk
        rw [hsumint k t ht, intervalIntegral.integral_congr (g := fun _ => (1:ℝ))]
        · simp
        · intro u hu
          rw [Set.uIcc_of_le ht] at hu
          exact (hrate' u hu.1).2.2 k hk
      have hAnn : ∀ k j, 0 ≤ N.A k j := fun k j => by rcases hA01 k j with h | h <;> rw [h] <;> norm_num
      have hTle : ∀ j (t : ℝ), 0 ≤ t → h.T t j ≤ t := by
        intro j t ht
        obtain ⟨k, hk⟩ := hAk j
        have := Finset.single_le_sum (f := fun j => N.A k j * h.T t j)
          (fun j _ => mul_nonneg (hAnn k j) (hT0 j t ht)) (Finset.mem_univ j)
        simp only [hk, one_mul] at this
        linarith [hTA k t ht]
      set V : Fin J → ℕ → ℝ := fun j k =>
        BellWilliams2001.ThresholdPolicy.partialSum (fun l => P.eta j l ω) k with hVdef
      set f : Fin J → ℕ → ℕ := fun j n => finished h j (n : ℝ) with hfdef
      have hfbound : ∀ j, ∃ α β : ℝ, ∀ n, (f j n : ℝ) ≤ α * n + β := by
        intro j
        have hmj := hm j
        obtain ⟨K0, hK0⟩ := (hgV j).eventually (lt_mem_nhds (show N.m j / 2 < N.m j by linarith)) |>.exists_forall_of_atTop
        refine ⟨2 / N.m j, K0 + 1, fun n => ?_⟩
        by_cases hfn : f j n ≤ K0
        · have : (f j n : ℝ) ≤ K0 := by exact_mod_cast hfn
          have : 0 ≤ 2 / N.m j * n := by positivity
          linarith
        · have hK := hK0 (f j n) (by omega)
          have hfpos : (0:ℝ) < f j n := by
            have : 0 < f j n := by omega
            exact_mod_cast this
          rw [lt_div_iff₀ hfpos] at hK
          have h1 := (hV' j n (Nat.cast_nonneg n)).1
          have h2 := hTle j n (Nat.cast_nonneg n)
          have h3 : BellWilliams2001.ThresholdPolicy.partialSum (fun l => P.eta j l ω) (f j n) ≤ n :=
            le_trans h1 h2
          have h4 : (f j n : ℝ) ≤ 2 * n / N.m j := by
            rw [le_div_iff₀ hmj]; nlinarith
          have : (0:ℝ) ≤ K0 + 1 := by positivity
          rw [div_mul_eq_mul_div]
          linarith
      have L2 : ∀ j, Tendsto (fun n : ℕ => (h.T n j - N.m j * f j n) / n) atTop (𝓝 0) := by
        intro j
        obtain ⟨α, β, hαβ⟩ := hfbound j
        have A1 := L1 (V j) (N.m j) α β (f j) (hgV j) hαβ
        have A2 := L1 (V j) (N.m j) α (β + 1) (fun n => f j n + 1) (hgV j)
          (fun n => by push_cast; linarith [hαβ n])
        have A3 := A2.add (tendsto_const_div_atTop_nhds_zero_nat (N.m j))
        rw [add_zero] at A3
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le A1 A3 (fun n => ?_) (fun n => ?_)
        · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
          linarith [(hV' j n (Nat.cast_nonneg n)).1]
        · simp only
          rw [← add_div]
          apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
          have := (hV' j n (Nat.cast_nonneg n)).2
          push_cast
          linarith
      have L3 : ∀ j (i' : Fin (I+1)) (i : Fin I), Tendsto (fun n : ℕ =>
          ((P.Phi j i' i.succ (f j n * if N.B j i' = 1 then 1 else 0) ω : ℝ) -
            (if N.B j i' = 1 then N.P j i' i.succ * f j n else 0)) / n) atTop (𝓝 0) := by
        intro j i' i
        by_cases hb : N.B j i' = 1
        · simp only [hb, if_true, mul_one]
          obtain ⟨α, β, hαβ⟩ := hfbound j
          exact L1 (fun l => (P.Phi j i' i.succ l ω : ℝ)) _ α β (f j) (hgPhi j i' i.succ) hαβ
        · simp [hb, hPhi0]
      have hRT : ∀ i : Fin I, Tendsto (fun n : ℕ => ((FluidStab.R N).mulVec (h.T n)) i / n) atTop (𝓝 0) := by
        intro i
        let E : Fin J → ℕ → ℝ := fun j n => FluidStab.μ N j * N.B j i.succ * (h.T n j - N.m j * f j n)
            - ∑ i' : Fin (I+1), FluidStab.μ N j * N.B j i' * N.P j i' i.succ * (h.T n j - N.m j * f j n)
            + ∑ i' : Fin (I+1), ((P.Phi j i' i.succ (f j n * if N.B j i' = 1 then 1 else 0) ω : ℝ) -
                (if N.B j i' = 1 then N.P j i' i.succ * f j n else 0))
        have hE : ∀ j, Tendsto (fun n : ℕ => E j n / n) atTop (𝓝 0) := by
          intro j
          have t1 := (L2 j).const_mul (FluidStab.μ N j * N.B j i.succ)
          have t2 := tendsto_finsetSum (Finset.univ : Finset (Fin (I+1)))
            (fun i' _ => (L2 j).const_mul (FluidStab.μ N j * N.B j i' * N.P j i' i.succ))
          have t3 := tendsto_finsetSum (Finset.univ : Finset (Fin (I+1))) (fun i' _ => L3 j i' i)
          have := (t1.sub t2).add t3
          simp only [mul_zero, Finset.sum_const_zero, sub_zero, add_zero] at this
          refine this.congr (fun n => ?_)
          simp only [E, add_div, sub_div, Finset.sum_div, mul_div_assoc]
        have hid : ∀ n : ℕ, ((FluidStab.R N).mulVec (h.T n)) i = -h.Z n i + ∑ j, E j n := by
          intro n
          rw [hZ' n i (Nat.cast_nonneg n)]
          simp only [Matrix.mulVec, dotProduct, FluidStab.R]
          rw [Finset.sum_comm (f := fun i' j => (P.Phi j i' i.succ (finished h j n * if N.B j i' = 1 then 1 else 0) ω : ℝ)),
            neg_sub, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          simp only [E]
          rw [Finset.sum_sub_distrib]
          have hite : ∑ i' : Fin (I+1), (if N.B j i' = 1 then N.P j i' i.succ * (f j n : ℝ) else 0) =
              (f j n : ℝ) * ∑ i' : Fin (I+1), N.B j i' * N.P j i' i.succ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun i' _ => ?_)
            rcases hB01 j i' with hb | hb <;> simp [hb] <;> ring
          have hmu : ∑ i' : Fin (I+1), FluidStab.μ N j * N.B j i' * N.P j i' i.succ * (h.T n j - N.m j * f j n) =
              FluidStab.μ N j * (h.T n j - N.m j * f j n) * ∑ i' : Fin (I+1), N.B j i' * N.P j i' i.succ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun i' _ => ?_)
            ring
          rw [hite, hmu]
          have hμm : FluidStab.μ N j * N.m j = 1 := by
            simp only [FluidStab.μ]; field_simp [(hm j).ne']
          linear_combination (N.B j i.succ * (f j n : ℝ) - (f j n : ℝ) * ∑ i' : Fin (I+1), N.B j i' * N.P j i' i.succ) * hμm
        have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin J)) (fun j _ => hE j)
        have hZn : Tendsto (fun n : ℕ => h.Z n i / n) atTop (𝓝 0) :=
          (hS' i).comp tendsto_natCast_atTop_atTop
        have := hZn.neg.add hsum
        simp only [neg_zero, Finset.sum_const_zero, add_zero] at this
        refine this.congr (fun n => ?_)
        rw [hid n, add_div, neg_div, Finset.sum_div]
      let y : ℕ → Fin J → ℝ := fun n => (n:ℝ)⁻¹ • h.T n
      have hyA : ∀ k n, ∑ j, N.A k j * y n j = (n:ℝ)⁻¹ * ∑ j, N.A k j * h.T n j := by
        intro k n
        simp only [y, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      have hyle : ∀ k n, ∑ j, N.A k j * y n j ≤ 1 := by
        intro k n
        rw [hyA]
        rcases Nat.eq_zero_or_pos n with hn | hn
        · subst hn; simp
        · have hnpos : (0:ℝ) < n := by exact_mod_cast hn
          rw [inv_mul_le_iff₀ hnpos, mul_one]
          exact hTA k n (Nat.cast_nonneg n)
      have hyin : ∀ k n, 1 ≤ n → N.inputProc k → ∑ j, N.A k j * y n j = 1 := by
        intro k n hn hk
        rw [hyA, hTin k n (Nat.cast_nonneg n) hk]
        have hnpos : (0:ℝ) < n := by exact_mod_cast hn
        field_simp
      have hy0 : ∀ n j, 0 ≤ y n j := by
        intro n j
        simp only [y, Pi.smul_apply, smul_eq_mul]
        exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)) (hT0 j n (Nat.cast_nonneg n))
      have hyIcc : ∀ n, y n ∈ Set.Icc (0 : Fin J → ℝ) 1 := by
        intro n
        constructor
        · intro j
          exact hy0 n j
        · intro j
          obtain ⟨k, hk⟩ := hAk j
          have := Finset.single_le_sum (f := fun j' => N.A k j' * y n j')
            (fun j' _ => mul_nonneg (hAnn k j') (hy0 n j')) (Finset.mem_univ j)
          simp only [hk, one_mul] at this
          simp only [Pi.one_apply]
          linarith [hyle k n]
      obtain ⟨x, hxIcc, φ, hφ, hφlim⟩ := isCompact_Icc.tendsto_subseq hyIcc
      have hφtop : Tendsto φ atTop atTop := hφ.tendsto_atTop
      have hcontA : ∀ k, Continuous (fun v : Fin J → ℝ => ∑ j, N.A k j * v j) := fun k =>
        continuous_finset_sum _ (fun j _ => continuous_const.mul (continuous_apply j))
      refine ⟨x, 1, le_rfl, ?_, ?_, ?_, ?_⟩
      · have h1 : Tendsto (fun n => (FluidStab.R N).mulVec (y (φ n))) atTop
            (𝓝 ((FluidStab.R N).mulVec x)) :=
          ((Continuous.matrix_mulVec continuous_const continuous_id).tendsto x).comp hφlim
        have h2 : Tendsto (fun n => (FluidStab.R N).mulVec (y (φ n))) atTop (𝓝 0) := by
          rw [tendsto_pi_nhds]
          intro i
          refine ((hRT i).comp hφtop).congr (fun n => ?_)
          simp only [Function.comp, y, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
          rw [div_eq_inv_mul]
        exact tendsto_nhds_unique h1 h2
      · intro k _
        exact le_of_tendsto' (((hcontA k).tendsto x).comp hφlim) (fun n => hyle k (φ n))
      · intro k hk
        refine tendsto_nhds_unique (((hcontA k).tendsto x).comp hφlim) (tendsto_const_nhds.congr' ?_)
        filter_upwards [eventually_ge_atTop 1] with n hn
        exact (hyin k (φ n) (le_trans hn (hφ.id_le n)) hk).symm
      · intro j
        exact hxIcc.1 j
