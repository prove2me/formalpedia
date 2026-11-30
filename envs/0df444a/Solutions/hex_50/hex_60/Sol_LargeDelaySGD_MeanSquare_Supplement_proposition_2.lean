-- Prove2me | solution 1 for LargeDelaySGD.MeanSquare.Supplement.proposition_2
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:23:39.249593+00:00
-- url     : https://prove2.me/submissions/92e78685-5ca5-4495-ae84-e181147e0eb8

import Mathlib
import Definitions.hex_f5.hex_46.Def_LargeDelaySGD_MeanSquare_Model
import Definitions.hex_aa.hex_2a.Def_SolodovSvaiterVI_Alg21_projOnto
import Definitions.hex_04.hex_f0.Def_LargeDelaySGD_MeanSquare_Supplement_Constrained

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

open LargeDelaySGD
open LargeDelaySGD.MeanSquare
open LargeDelaySGD.MeanSquare.Supplement

theorem solution {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (X : Set (EuclideanSpace ℝ (Fin d)))
    (hXc : IsCompact X) (hXcv : Convex ℝ X) (hXne : X.Nonempty)
    (hA1 : ConstrainedAssumption1 F μ X) (hA3 : VariationallyCoherent F μ X)
    (hA4 : Assumption4 X (solutionSet F μ X))
    (α : ℕ → ℝ) (s : ℕ → ℕ) (hA2 : Assumption2 α s)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : ℕ → Ω → Ξ) (hω : IIDNoise P μ ω)
    (Y₀ : EuclideanSpace ℝ (Fin d)) (Y : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hY : IsLazyDASGD F X α s ω Y₀ Y) :
    ∀ᵐ a ∂P, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k => Metric.infDist (proj X (Y (φ k) a)) (solutionSet F μ X)) atTop (𝓝 0) := by
        have hpX : ∀ y, proj X y ∈ X := by
          intro y
          have hex : ∃ p ∈ X, ∀ x ∈ X, ‖y - p‖ ≤ ‖y - x‖ := by
            obtain ⟨p, hp, hmin⟩ := hXc.exists_isMinOn hXne
              ((continuous_const.sub continuous_id).norm.continuousOn)
            exact ⟨p, hp, fun x hx => hmin hx⟩
          simp only [proj, SolodovSvaiterVI.Alg21.projOnto, dif_pos hex]
          exact (Classical.choose_spec hex).1
        have hpVI : ∀ y, ∀ x ∈ X, inner ℝ (y - proj X y) (x - proj X y) ≤ 0 := by
          intro y x hx
          have hex : ∃ p ∈ X, ∀ x ∈ X, ‖y - p‖ ≤ ‖y - x‖ := by
            obtain ⟨p, hp, hmin⟩ := hXc.exists_isMinOn hXne
              ((continuous_const.sub continuous_id).norm.continuousOn)
            exact ⟨p, hp, fun x hx => hmin hx⟩
          have hmin : ∀ z ∈ X, ‖y - proj X y‖ ≤ ‖y - z‖ := by
            simp only [proj, SolodovSvaiterVI.Alg21.projOnto, dif_pos hex]
            exact (Classical.choose_spec hex).2
          set p := proj X y with hp
          have hpX' : p ∈ X := hpX y
          set a := inner ℝ (y - p) (x - p) with ha
          set b := ‖x - p‖ ^ 2 with hb
          have key : ∀ t : ℝ, 0 < t → t ≤ 1 → 2 * a ≤ t * b := by
            intro t ht0 ht1
            have hz : p + t • (x - p) ∈ X := by
              have := hXcv hpX' hx (by linarith : (0:ℝ) ≤ 1 - t) ht0.le (by ring)
              convert this using 1
              rw [smul_sub, sub_smul, one_smul]; abel
            have h1 := hmin _ hz
            have h2 : ‖y - p‖ ^ 2 ≤ ‖y - (p + t • (x - p))‖ ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) h1 2
            have h3 : y - (p + t • (x - p)) = (y - p) - t • (x - p) := by abel
            rw [h3, norm_sub_sq_real (y - p) (t • (x - p)), inner_smul_right, norm_smul, mul_pow,
              Real.norm_eq_abs, sq_abs, ← ha, ← hb] at h2
            have : t * (2 * a) ≤ t * (t * b) := by nlinarith
            exact le_of_mul_le_mul_left this ht0
          by_contra hneg
          push Not at hneg
          have hb0 : 0 ≤ b := by positivity
          set t := min 1 (a / (b + 1)) with htdef
          have ht0 : 0 < t := lt_min one_pos (div_pos hneg (by linarith))
          have ht1 : t ≤ 1 := min_le_left _ _
          have ht2 : t ≤ a / (b + 1) := min_le_right _ _
          have hk := key t ht0 ht1
          have : t * (b + 1) ≤ a := by rwa [le_div_iff₀ (by linarith)] at ht2
          nlinarith
        have hpLip : ∀ y y', ‖proj X y - proj X y'‖ ≤ ‖y - y'‖ := by
          intro y y'
          have h1 := hpVI y (proj X y') (hpX y')
          have h2 := hpVI y' (proj X y) (hpX y)
          set p := proj X y
          set q := proj X y'
          have h3 : ‖p - q‖ ^ 2 ≤ inner ℝ (y - y') (p - q) := by
            rw [← real_inner_self_eq_norm_sq]
            have e1 : inner ℝ (y - p) (q - p) + inner ℝ (y' - q) (p - q) =
                inner ℝ (p - q) (p - q) - inner ℝ (y - y') (p - q) := by
              simp only [inner_sub_left, inner_sub_right, real_inner_comm]; ring
            linarith
          have h4 : inner ℝ (y - y') (p - q) ≤ ‖y - y'‖ * ‖p - q‖ := real_inner_le_norm _ _
          rcases eq_or_lt_of_le (norm_nonneg (p - q)) with h | h
          · rw [← h]; exact norm_nonneg _
          · nlinarith
        have hEnn : ∀ xs ∈ X, ∀ y, 0 ≤ energyAt X xs y := by
          intro xs hxs y
          have h1 := hpVI y xs hxs
          have e : energyAt X xs y = ‖proj X y - xs‖ ^ 2 - 2 * inner ℝ (y - proj X y) (xs - proj X y) := by
            simp only [energyAt]
            rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
            simp only [inner_sub_left, inner_sub_right, real_inner_comm]; ring
          rw [e]; nlinarith [sq_nonneg ‖proj X y - xs‖]
        have hEstep : ∀ xs y v, energyAt X xs (y - v) ≤
            energyAt X xs y - 2 * inner ℝ v (proj X y - xs) + ‖v‖ ^ 2 := by
          intro xs y v
          have h1 := hpVI y (proj X (y - v)) (hpX (y - v))
          have h2 : 0 ≤ ‖v + (proj X (y - v) - proj X y)‖ ^ 2 := sq_nonneg _
          simp only [energyAt]
          set p := proj X y
          set q := proj X (y - v)
          rw [← real_inner_self_eq_norm_sq] at h2
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
            ← real_inner_self_eq_norm_sq]
          simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
            real_inner_comm] at h1 h2 ⊢
          nlinarith
        have hBall : Tendsto α atTop (𝓝 0) ∧
            Tendsto (fun n => ∑ i ∈ Finset.range n, α (i + 1)) atTop atTop ∧
            Tendsto s atTop atTop ∧
            Tendsto (fun n => ∑ r ∈ Finset.Ico (s n) n, α (r + 1)) atTop (𝓝 0) := by
          obtain ⟨hαpos, hsle, hreg⟩ := hA2
          have L : ∀ a b : ℝ, 0 < a → 0 < b → Real.log b - Real.log a ≤ (b - a) / a := by
            intro a b ha hb
            rw [← Real.log_div hb.ne' ha.ne', sub_div, div_self ha.ne']
            exact Real.log_le_sub_one_of_pos (div_pos hb ha)
          have hsGen : ∀ K q : ℝ, 0 ≤ q → (∀ n : ℕ, (n:ℝ) ≤ s n + K * ((s n : ℝ) + 1) ^ q) →
              Tendsto s atTop atTop := by
            intro K q hq hK
            refine Filter.tendsto_atTop.2 fun M => Filter.eventually_atTop.2
              ⟨⌈(M:ℝ) + |K| * ((M:ℝ) + 1) ^ q⌉₊ + 1, fun n hn => ?_⟩
            by_contra hlt
            push Not at hlt
            have h1 : ((s n : ℝ) + 1) ^ q ≤ ((M : ℝ) + 1) ^ q :=
              Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : s n + 1 ≤ M + 1)) hq
            have h2 : K * ((s n : ℝ) + 1) ^ q ≤ |K| * ((M : ℝ) + 1) ^ q :=
              calc K * ((s n : ℝ) + 1) ^ q ≤ |K| * ((s n : ℝ) + 1) ^ q :=
                    mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
                _ ≤ _ := mul_le_mul_of_nonneg_left h1 (abs_nonneg K)
            have h3 : (s n : ℝ) ≤ M := by exact_mod_cast hlt.le
            have h4 : ((⌈(M:ℝ) + |K| * ((M:ℝ) + 1) ^ q⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
            push_cast at h4
            have h5 := Nat.le_ceil ((M:ℝ) + |K| * ((M:ℝ) + 1) ^ q)
            linarith [hK n]
          have divGen : ¬ Summable α →
              Tendsto (fun n => ∑ i ∈ Finset.range n, α (i + 1)) atTop atTop := by
            intro hns
            have : ¬ Summable (fun i => α (i + 1)) := fun h => hns ((summable_nat_add_iff 1).1 h)
            exact (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun i => (hαpos _).le)).1 this
          have notSumGen : ∀ (G : ℕ → ℝ) (R : ℕ), Tendsto G atTop atTop →
              (∀ r ≥ R, G (r + 1) - G r ≤ α r) → ¬ Summable α := by
            intro G R hG hle hsum
            have hs' : Summable (fun i => α (i + R)) := (summable_nat_add_iff R).2 hsum
            have hbd : ∀ n, G (n + R) ≤ G R + ∑' i, α (i + R) := by
              intro n
              have e : ∑ i ∈ Finset.range n, (G (i + 1 + R) - G (i + R)) = G (n + R) - G R := by
                rw [Finset.sum_range_sub (fun i => G (i + R))]; simp
              have h1 : ∑ i ∈ Finset.range n, (G (i + 1 + R) - G (i + R)) ≤
                  ∑ i ∈ Finset.range n, α (i + R) :=
                Finset.sum_le_sum fun i _ => by
                  have := hle (i + R) (by omega); rwa [show i + R + 1 = i + 1 + R by ring] at this
              have h2 : ∑ i ∈ Finset.range n, α (i + R) ≤ ∑' i, α (i + R) :=
                hs'.sum_le_tsum _ (fun i _ => (hαpos _).le)
              linarith
            obtain ⟨n, hn⟩ := ((hG.comp (tendsto_add_atTop_nat R)).eventually_gt_atTop
              (G R + ∑' i, α (i + R))).exists
            exact absurd (hbd n) (not_le.2 hn)
          have α0Gen : ∀ c : ℝ, ∀ N : ℕ, (∀ n ≥ N, α n ≤ c / n) → Tendsto α atTop (𝓝 0) := by
            intro c N h
            exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
              (tendsto_const_div_atTop_nhds_zero_nat c)
              (Eventually.of_forall fun n => (hαpos n).le) (eventually_atTop.2 ⟨N, h⟩)
          have hnn : ∀ n, 0 ≤ ∑ r ∈ Finset.Ico (s n) n, α (r + 1) := fun n =>
            Finset.sum_nonneg fun r _ => (hαpos _).le
          -- generic: per-term bound gives count * bound
          have cntGen : ∀ n (B : ℝ), (∀ r, s n ≤ r → α (r + 1) ≤ B) →
              ∑ r ∈ Finset.Ico (s n) n, α (r + 1) ≤ ((n : ℝ) - s n) * B := by
            intro n B hB
            have := Finset.sum_le_card_nsmul (Finset.Ico (s n) n) (fun r => α (r + 1)) B
              (fun r hr => hB r (Finset.mem_Ico.1 hr).1)
            rw [Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub (hsle n)] at this
            exact this
          have δGen : Tendsto s atTop atTop → ∀ (g : ℕ → ℝ) (M : ℕ), Tendsto g atTop (𝓝 0) →
              (∀ n, M ≤ s n → ∑ r ∈ Finset.Ico (s n) n, α (r + 1) ≤ g n) →
              Tendsto (fun n => ∑ r ∈ Finset.Ico (s n) n, α (r + 1)) atTop (𝓝 0) := by
            intro hsT g M hg hle
            exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
              (Eventually.of_forall hnn) ((hsT.eventually_ge_atTop M).mono fun n hn => hle n hn)
          rcases hreg with h | h | h | h
          · -- bounded
            obtain ⟨⟨D, hD⟩, hsq, hns⟩ := h
            have hα0' : Tendsto α atTop (𝓝 0) := by
              have h1 := hsq.tendsto_atTop_zero
              have : α = fun n => Real.sqrt (α n ^ 2) :=
                funext fun n => (Real.sqrt_sq (hαpos n).le).symm
              rw [this]
              have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
              rw [Real.sqrt_zero] at h2; exact h2
            have hsT : Tendsto s atTop atTop := hsGen D 1 zero_le_one (fun n => by
              have := (by exact_mod_cast hD n : (n:ℝ) ≤ s n + D)
              rw [Real.rpow_one]; nlinarith [(Nat.cast_nonneg D : (0:ℝ) ≤ D), (Nat.cast_nonneg (s n) : (0:ℝ) ≤ s n)])
            refine ⟨hα0', divGen hns, hsT, ?_⟩
            rw [Metric.tendsto_atTop]
            intro ε hε
            obtain ⟨M, hM⟩ := eventually_atTop.1
              (hα0'.eventually (gt_mem_nhds (show (0:ℝ) < ε / (D + 1) by positivity)))
            obtain ⟨n0, hn0⟩ := eventually_atTop.1 (hsT.eventually_ge_atTop M)
            refine ⟨n0, fun n hn => ?_⟩
            have hle := cntGen n (ε / (D + 1)) (fun r hr => (hM (r+1) (by have := hn0 n hn; omega)).le)
            have hcard : (n : ℝ) - s n ≤ D := by
              have := (by exact_mod_cast hD n : (n:ℝ) ≤ s n + D); linarith
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn n)]
            calc _ ≤ _ := hle
              _ ≤ (D:ℝ) * (ε / (D + 1)) := mul_le_mul_of_nonneg_right hcard (by positivity)
              _ < ε := by
                rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
          · -- sublinear
            obtain ⟨p, hp0, hp1, ⟨K, hK⟩, c, hc, N, hN⟩ := h
            have hsT := hsGen K p hp0.le hK
            have hns : ¬ Summable α := by
              intro hs
              apply Real.not_summable_one_div_natCast
              have h2 : Summable (fun n : ℕ => 1 / ((n + N : ℕ) : ℝ)) := by
                refine (((summable_nat_add_iff N).2 hs).div_const c).congr fun n => ?_
                rw [hN (n+N) (by omega), div_right_comm, div_self hc.ne']
              exact (summable_nat_add_iff N).1 h2
            refine ⟨α0Gen c N (fun n hn => (hN n hn).le), divGen hns, hsT, ?_⟩
            refine δGen hsT (fun n => c * |K| * ((s n : ℝ) + 1) ^ (p - 1)) N ?_ ?_
            · have h1 : Tendsto (fun n => (s n : ℝ) + 1) atTop atTop :=
                tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp hsT)
              have h2 := (tendsto_rpow_neg_atTop (show 0 < 1 - p by linarith)).comp h1
              rw [neg_sub] at h2
              have h3 := h2.const_mul (c * |K|)
              rw [mul_zero] at h3; exact h3
            · intro n hn
              have hpos : (0:ℝ) < (s n : ℝ) + 1 := by positivity
              calc _ ≤ ((n:ℝ) - s n) * (c / ((s n : ℝ) + 1)) := cntGen n _ (fun r hr => by
                    rw [hN (r+1) (by omega)]; push_cast
                    exact div_le_div_of_nonneg_left hc.le hpos
                      (by exact_mod_cast (by omega : s n + 1 ≤ r + 1)))
                _ ≤ (|K| * ((s n : ℝ) + 1) ^ p) * (c / ((s n : ℝ) + 1)) := by
                    apply mul_le_mul_of_nonneg_right _ (by positivity)
                    have := hK n
                    have : K * ((s n : ℝ) + 1) ^ p ≤ |K| * ((s n : ℝ) + 1) ^ p :=
                      mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
                    linarith
                _ = _ := by rw [Real.rpow_sub_one hpos.ne']; field_simp
          · -- linear
            obtain ⟨⟨K, hK⟩, c, hc, N, hN⟩ := h
            have hsT := hsGen K 1 zero_le_one (fun n => by rw [Real.rpow_one]; exact hK n)
            have hlog1 : ∀ x : ℝ, 3 ≤ x → 1 < Real.log x := fun x hx => by
              rw [Real.lt_log_iff_exp_lt (by linarith)]
              have := Real.exp_one_lt_d9; linarith
            have hns : ¬ Summable α := by
              refine notSumGen (fun r => c * Real.log (Real.log r)) (max N 3)
                ((Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
                  tendsto_natCast_atTop_atTop)).const_mul_atTop hc) ?_
              intro r hr
              have hr3 : (3:ℝ) ≤ r := by exact_mod_cast (le_of_max_le_right hr)
              have hl := hlog1 r hr3
              have hl' : Real.log r ≤ Real.log (r+1) := Real.log_le_log (by linarith) (by linarith)
              have e1 := L r (r+1) (by linarith) (by linarith)
              have e2 := L (Real.log r) (Real.log (r+1)) (by linarith) (by linarith)
              rw [hN r (le_of_max_le_left hr)]
              push_cast
              have : Real.log (Real.log ((r:ℝ) + 1)) - Real.log (Real.log r) ≤
                  1 / (r * Real.log r) := by
                calc _ ≤ _ := e2
                  _ ≤ (((r:ℝ) + 1 - r) / r) / Real.log r :=
                      div_le_div_of_nonneg_right e1 (by linarith)
                  _ = _ := by rw [add_sub_cancel_left, div_div]
              calc c * Real.log (Real.log ((r:ℝ) + 1)) - c * Real.log (Real.log r)
                  = c * (Real.log (Real.log ((r:ℝ) + 1)) - Real.log (Real.log r)) := by ring
                _ ≤ c * (1 / (r * Real.log r)) := mul_le_mul_of_nonneg_left this hc.le
                _ = _ := by ring
            have hα0' : Tendsto α atTop (𝓝 0) := α0Gen c (max N 3) (fun n hn => by
              have hn3 : (3:ℝ) ≤ n := by exact_mod_cast (le_of_max_le_right hn)
              have hl := hlog1 n hn3
              rw [hN n (le_of_max_le_left hn)]
              exact div_le_div_of_nonneg_left hc.le (by linarith) (by nlinarith))
            refine ⟨hα0', divGen hns, hsT, ?_⟩
            refine δGen hsT (fun n => c * |K| / Real.log ((s n : ℝ) + 1)) (max N 2) ?_ ?_
            · have h1 : Tendsto (fun n => (s n : ℝ) + 1) atTop atTop :=
                tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp hsT)
              exact Tendsto.div_atTop tendsto_const_nhds (Real.tendsto_log_atTop.comp h1)
            · intro n hn
              have hs3 : (3:ℝ) ≤ (s n : ℝ) + 1 := by
                have : 2 ≤ s n := le_of_max_le_right hn
                have : (2:ℝ) ≤ s n := by exact_mod_cast this
                linarith
              have hl := hlog1 _ hs3
              have hpos : (0:ℝ) < ((s n : ℝ) + 1) * Real.log ((s n : ℝ) + 1) := by positivity
              calc _ ≤ ((n:ℝ) - s n) * (c / (((s n : ℝ) + 1) * Real.log ((s n : ℝ) + 1))) :=
                    cntGen n _ (fun r hr => by
                      rw [hN (r+1) (by have := le_of_max_le_left hn; omega)]; push_cast
                      have hr' : (s n : ℝ) + 1 ≤ (r:ℝ) + 1 := by exact_mod_cast (by omega : s n + 1 ≤ r + 1)
                      apply div_le_div_of_nonneg_left hc.le hpos
                      exact mul_le_mul hr' (Real.log_le_log (by linarith) hr') (by linarith) (by linarith))
                _ ≤ (|K| * ((s n : ℝ) + 1)) * (c / (((s n : ℝ) + 1) * Real.log ((s n : ℝ) + 1))) := by
                    apply mul_le_mul_of_nonneg_right _ (by positivity)
                    have := hK n
                    have : K * ((s n : ℝ) + 1) ≤ |K| * ((s n : ℝ) + 1) :=
                      mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
                    linarith
                _ = _ := by field_simp
          · -- polynomial
            obtain ⟨q, hq1, ⟨K, hK⟩, c, hc, N, hN⟩ := h
            have hsT : Tendsto s atTop atTop := hsGen K q (by linarith) hK
            set N1 := max N 27 with hN1
            have hl3 : ∀ x : ℝ, 27 ≤ x → 3 ≤ Real.log x := by
              intro x hx
              have h27 : Real.log 27 = 3 * Real.log 3 := by
                rw [show (27:ℝ) = 3 ^ 3 by norm_num, Real.log_pow]; norm_num
              have h3 : 1 < Real.log 3 := by
                rw [Real.lt_log_iff_exp_lt (by norm_num)]
                have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
              have := Real.log_le_log (by norm_num) hx
              linarith
            have hll1 : ∀ x : ℝ, 27 ≤ x → 1 ≤ Real.log (Real.log x) := by
              intro x hx
              rw [Real.le_log_iff_exp_le (by linarith [hl3 x hx])]
              have e := Real.exp_one_lt_d9; have := hl3 x hx; norm_num at e; linarith
            have hαf : ∀ n : ℕ, N1 ≤ n → α n = c / ((n:ℝ) * Real.log n * Real.log (Real.log n)) :=
              fun n hn => hN n (le_trans (le_max_left _ _) hn)
            have hn27 : ∀ n : ℕ, N1 ≤ n → (27:ℝ) ≤ n := fun n hn => by
              have : 27 ≤ n := le_trans (le_max_right _ _) hn
              exact_mod_cast this
            -- α → 0
            have hα0' : Tendsto α atTop (𝓝 0) := α0Gen c N1 (fun n hn => by
              rw [hαf n hn]
              have h1 := hn27 n hn
              have h2 := hl3 n h1
              have h3 := hll1 n h1
              apply div_le_div_of_nonneg_left hc.le (by positivity)
              have h4 : 1 ≤ Real.log n * Real.log (Real.log n) :=
                one_le_mul_of_one_le_of_one_le (by linarith) h3
              have h5 := mul_le_mul_of_nonneg_left h4 (show (0:ℝ) ≤ n by linarith)
              linarith)
            set Gf : ℝ → ℝ := fun x => Real.log (Real.log (Real.log x)) with hGf
            -- increments
            have hup : ∀ r : ℕ, N1 ≤ r → Gf (r + 1) - Gf r ≤
                1 / ((r:ℝ) * Real.log r * Real.log (Real.log r)) := by
              intro r hr
              have h1 := hn27 r hr
              have a1 := hl3 r h1; have b1 := hll1 r h1
              have a2 := hl3 (r + 1) (by linarith); have b2 := hll1 (r + 1) (by linarith)
              have e1 := L r (r + 1) (by linarith) (by linarith)
              have e2 := L (Real.log r) (Real.log (r + 1)) (by linarith) (by linarith)
              have e3 := L (Real.log (Real.log r)) (Real.log (Real.log (r + 1))) (by linarith) (by linarith)
              simp only [hGf]
              refine e3.trans ?_
              rw [div_le_div_iff₀ (by linarith) (by positivity)]
              have f2 : Real.log (Real.log (r + 1)) - Real.log (Real.log r) ≤ 1 / ((r:ℝ) * Real.log r) := by
                refine e2.trans ?_
                rw [div_le_div_iff₀ (by linarith) (by positivity)]
                have : Real.log (r + 1) - Real.log r ≤ 1 / r := by
                  refine e1.trans (le_of_eq ?_); ring
                have hr0 : (0:ℝ) < r := by linarith
                rw [le_div_iff₀ hr0] at this
                linarith [mul_le_mul_of_nonneg_right this (show (0:ℝ) ≤ Real.log r by linarith)]
              have hp : (0:ℝ) < (r:ℝ) * Real.log r := by positivity
              rw [le_div_iff₀ hp] at f2
              linarith [mul_le_mul_of_nonneg_right f2 (show (0:ℝ) ≤ Real.log (Real.log r) by linarith)]
            have hdown : ∀ r : ℕ, N1 ≤ r → α (r + 1) ≤ c * (Gf ((r:ℝ) + 1) - Gf r) := by
              intro r hr
              have h1 := hn27 r hr
              have a1 := hl3 r h1; have b1 := hll1 r h1
              have a2 := hl3 (r + 1) (by linarith); have b2 := hll1 (r + 1) (by linarith)
              have e1 := L (r + 1) r (by linarith) (by linarith)
              have e2 := L (Real.log (r + 1)) (Real.log r) (by linarith) (by linarith)
              have e3 := L (Real.log (Real.log (r + 1))) (Real.log (Real.log r)) (by linarith) (by linarith)
              rw [hαf (r + 1) (by omega)]
              push_cast
              rw [div_le_iff₀ (by positivity)]
              simp only [hGf]
              set A := (r:ℝ) + 1
              set lA := Real.log A
              set llA := Real.log lA
              have f1 : 1 ≤ A * (Real.log A - Real.log r) := by
                have : Real.log r - Real.log A ≤ (r - A) / A := e1
                rw [le_div_iff₀ (by positivity)] at this; simp only [A] at this ⊢; linarith
              have f2 : 1 ≤ A * lA * (llA - Real.log (Real.log r)) := by
                have : Real.log (Real.log r) - llA ≤ (Real.log r - lA) / lA := e2
                rw [le_div_iff₀ (by positivity)] at this
                linarith [mul_le_mul_of_nonneg_left this (show (0:ℝ) ≤ A by positivity)]
              have f3 : 1 ≤ A * lA * llA * (Real.log llA - Real.log (Real.log (Real.log r))) := by
                have : Real.log (Real.log (Real.log r)) - Real.log llA ≤ (Real.log (Real.log r) - llA) / llA := e3
                rw [le_div_iff₀ (by positivity)] at this
                linarith [mul_le_mul_of_nonneg_left this (mul_pos (show (0:ℝ) < A by positivity) (show (0:ℝ) < lA by positivity)).le]
              linarith [mul_le_mul_of_nonneg_left f3 hc.le]
            have hGT : Tendsto (fun r : ℕ => c * Gf r) atTop atTop :=
              Tendsto.const_mul_atTop hc (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
                (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)))
            have hns : ¬ Summable α := notSumGen (fun r => c * Gf r) N1 hGT (fun r hr => by
              have := hup r hr
              rw [hαf r hr]
              have : c * Gf ((r:ℝ) + 1) - c * Gf r ≤ c * (1 / ((r:ℝ) * Real.log r * Real.log (Real.log r))) := by
                rw [← mul_sub]; exact mul_le_mul_of_nonneg_left this hc.le
              push_cast; rw [mul_one_div] at this; exact this)
            refine ⟨hα0', divGen hns, hsT, ?_⟩
            -- δ → 0
            set C' : ℝ := (Real.log (1 + |K|) + q) / 3 + q with hC'
            refine δGen hsT (fun n => c * C' / Real.log (Real.log (s n))) N1 ?_ ?_
            · exact Tendsto.div_atTop tendsto_const_nhds (Real.tendsto_log_atTop.comp
                (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hsT)))
            · intro n hn
              have hs27 := hn27 (s n) hn
              have hn' : (s n : ℝ) ≤ n := by exact_mod_cast hsle n
              have hsum : ∑ r ∈ Finset.Ico (s n) n, α (r + 1) ≤ c * (Gf n - Gf (s n)) := by
                have tel : ∑ r ∈ Finset.Ico (s n) n, (Gf ((r:ℝ) + 1) - Gf r) = Gf n - Gf (s n) := by
                  rw [Finset.sum_Ico_eq_sub _ (hsle n)]
                  have := Finset.sum_range_sub (fun r : ℕ => Gf r) n
                  have h2 := Finset.sum_range_sub (fun r : ℕ => Gf r) (s n)
                  push_cast at this h2
                  rw [this, h2]; ring
                rw [← tel, Finset.mul_sum]
                exact Finset.sum_le_sum (fun r hr => hdown r (le_trans hn (Finset.mem_Ico.1 hr).1))
              refine hsum.trans ?_
              rw [mul_div_assoc]
              refine mul_le_mul_of_nonneg_left ?_ hc.le
              -- Gf n - Gf s ≤ C' / loglog s
              set x : ℝ := (s n : ℝ) with hxdef
              have a1 := hl3 x hs27; have b1 := hll1 x hs27
              have a2 := hl3 n (by linarith); have b2 := hll1 n (by linarith)
              have e3 := L (Real.log (Real.log x)) (Real.log (Real.log n)) (by linarith) (by linarith)
              have e2 := L (Real.log x) (Real.log n) (by linarith) (by linarith)
              have e1 := L x (x + 1) (by linarith) (by linarith)
              -- log n ≤ log(1+|K|) + q * log(x+1)
              have hx1 : 1 ≤ x + 1 := by linarith
              have hpow : x + 1 ≤ (x + 1) ^ q := by
                have := Real.rpow_le_rpow_of_exponent_le hx1 hq1; rwa [Real.rpow_one] at this
              have hnb : (n:ℝ) ≤ (1 + |K|) * (x + 1) ^ q := by
                have := hK n
                have : K * (x + 1) ^ q ≤ |K| * (x + 1) ^ q :=
                  mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
                linarith
              have hlogn : Real.log n ≤ Real.log (1 + |K|) + q * Real.log (x + 1) := by
                have := Real.log_le_log (by linarith) hnb
                rwa [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by linarith)] at this
              have hlx1 : Real.log (x + 1) ≤ Real.log x + 1 := by
                have : (x + 1 - x) / x ≤ 1 := by rw [div_le_one (by linarith)]; linarith
                linarith
              have hK0 : 0 ≤ Real.log (1 + |K|) := Real.log_nonneg (by linarith [abs_nonneg K])
              have hq0 : 0 ≤ q := by linarith
              have hratio : (Real.log n - Real.log x) / Real.log x ≤ C' := by
                rw [div_le_iff₀ (by linarith)]
                simp only [hC']
                linarith [mul_le_mul_of_nonneg_left hlx1 hq0,
                  mul_nonneg (show 0 ≤ Real.log (1 + |K|) + q by linarith) (show 0 ≤ Real.log x - 3 by linarith)]
              have : Real.log (Real.log n) - Real.log (Real.log x) ≤ C' := e2.trans hratio
              simp only [hGf]
              refine e3.trans ?_
              exact div_le_div_of_nonneg_right this (by linarith)
        have hα0 : Tendsto α atTop (𝓝 0) := hBall.1
        have hαdiv : Tendsto (fun n => ∑ i ∈ Finset.range n, α (i + 1)) atTop atTop := hBall.2.1
        have hsTend : Tendsto s atTop atTop := hBall.2.2.1
        have hδ : Tendsto (fun n => ∑ r ∈ Finset.Ico (s n) n, α (r + 1)) atTop (𝓝 0) := hBall.2.2.2
        -- trivial case
        by_cases hXs : (solutionSet F μ X) = ∅
        · refine Filter.Eventually.of_forall (fun a => ⟨id, strictMono_id, ?_⟩)
          simp [hXs]
        obtain ⟨xs, hxs⟩ := Set.nonempty_iff_ne_empty.mpr hXs
        have hxsX : xs ∈ X := hxs.1
        set h : EuclideanSpace ℝ (Fin d) → ℝ := fun x => ∫ ξ, inner ℝ (stochGrad F x ξ) (x - xs) ∂μ with hh
        -- (E) compactness
        have hhnn : ∀ x ∈ X, 0 ≤ h x := fun x hx => (hA3 xs hxs x hx).1
        have hcpos : ∀ ε > 0, ∃ c > 0, ∀ x ∈ X, ε ≤ Metric.infDist x (solutionSet F μ X) → c ≤ h x := by
          intro ε hε
          have hhX : ∀ x ∈ X, h x = inner ℝ (meanGrad F μ x) (x - xs) := by
            intro x hx
            have hint : Integrable (stochGrad F x) μ := (hA1.memLp x hx).integrable one_le_two
            simp only [hh, meanGrad]
            rw [real_inner_comm, ← integral_inner hint]
            congr 1
            funext ξ
            exact real_inner_comm _ _
          obtain ⟨L, hL⟩ := hA1.lipschitz
          have hcont : ContinuousOn h X := by
            have : ContinuousOn (fun x => inner ℝ (meanGrad F μ x) (x - xs)) X :=
              hL.continuousOn.inner (continuousOn_id.sub continuousOn_const)
            exact this.congr hhX
          set K : Set (EuclideanSpace ℝ (Fin d)) :=
            X ∩ {x | ε ≤ Metric.infDist x (solutionSet F μ X)} with hKdef
          have hK : IsCompact K :=
            hXc.inter_right (isClosed_le continuous_const (Metric.continuous_infDist_pt _))
          rcases K.eq_empty_or_nonempty with hKe | hKne
          · refine ⟨1, one_pos, fun x hx hxε => ?_⟩
            have hxK : x ∈ K := ⟨hx, hxε⟩
            rw [hKe] at hxK
            exact absurd hxK (Set.notMem_empty x)
          · obtain ⟨x0, hx0K, hmin⟩ := hK.exists_isMinOn hKne (hcont.mono Set.inter_subset_left)
            refine ⟨h x0, ?_, fun x hx hxε => hmin ⟨hx, hxε⟩⟩
            rcases (hhnn x0 hx0K.1).lt_or_eq with hlt | heq
            · exact hlt
            · exfalso
              have hmem := (hA3 xs hxs x0 hx0K.1).2 heq.symm
              have h2 : ε ≤ Metric.infDist x0 (solutionSet F μ X) := hx0K.2
              rw [Metric.infDist_zero_of_mem hmem] at h2
              linarith
        -- (C) probabilistic
        set G : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
          fun k a => stochGrad F (proj X (Y (s k) a)) (ω (k + 1) a) with hG
        obtain ⟨B, hB0, hGB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ k, Integrable (fun a => ‖G k a‖ ^ 2) P ∧
            ∫ a, ‖G k a‖ ^ 2 ∂P ≤ B := by
          have hpL : LipschitzWith 1 (proj X) := LipschitzWith.of_dist_le_mul
            (fun (y y' : EuclideanSpace ℝ (Fin d)) => by
              rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]; exact hpLip y y')
          have hpc : Continuous (proj X) := hpL.continuous
          have hgm := hA1.measurable_grad
          set g : X × Ξ → EuclideanSpace ℝ (Fin d) :=
            fun p => stochGrad F (p.1 : EuclideanSpace ℝ (Fin d)) p.2 with hg
          let 𝓕 : ℕ → MeasurableSpace Ω :=
            fun n => ⨆ i ∈ Set.Iic n, MeasurableSpace.comap (ω i) inferInstance
          have h𝓕mono : ∀ m n, m ≤ n → 𝓕 m ≤ 𝓕 n := fun m n hmn =>
            biSup_mono (fun i hi => le_trans (Set.mem_Iic.mp hi) hmn)
          have h𝓕le : ∀ n, 𝓕 n ≤ (inferInstance : MeasurableSpace Ω) := fun n =>
            iSup₂_le fun i _ => (hω.measurable i).comap_le
          have hω𝓕 : ∀ i n, i ≤ n → Measurable[𝓕 n] (ω i) := fun i n hin =>
            Measurable.of_comap_le (le_iSup₂ (f := fun j (_ : j ∈ Set.Iic n) =>
              MeasurableSpace.comap (ω j) inferInstance) i hin)
          have hY𝓕 : ∀ n, Measurable[𝓕 n] (Y n) := by
            intro n
            induction n using Nat.strong_induction_on with
            | _ n ih =>
              rcases n with _ | n
              · have : Y 0 = fun _ => Y₀ := funext hY.1
                rw [this]; exact measurable_const
              · have : Y (n + 1) = fun a => Y n a - α (n + 1) •
                    g (⟨proj X (Y (s n) a), hpX _⟩, ω (n + 1) a) := funext (hY.2 n)
                rw [this]
                have h1 : Measurable[𝓕 (n + 1)] (Y n) :=
                  (ih n (Nat.lt_succ_self n)).mono (h𝓕mono _ _ (Nat.le_succ n)) le_rfl
                have h2 : Measurable[𝓕 (n + 1)] (Y (s n)) :=
                  (ih (s n) (Nat.lt_succ_of_le (hA2.2.1 n))).mono
                    (h𝓕mono _ _ (le_trans (hA2.2.1 n) (Nat.le_succ n))) le_rfl
                have h3 : Measurable[𝓕 (n + 1)] (fun a => (⟨proj X (Y (s n) a), hpX _⟩ : X)) :=
                  (hpc.measurable.comp h2).subtype_mk
                have h4 : Measurable[𝓕 (n + 1)]
                    (fun a => g (⟨proj X (Y (s n) a), hpX _⟩, ω (n + 1) a)) :=
                  hgm.comp (h3.prodMk (hω𝓕 _ _ le_rfl))
                exact h1.sub (h4.const_smul (α (n + 1)))
          set Z : ℕ → Ω → X := fun k a => ⟨proj X (Y (s k) a), hpX _⟩ with hZdef
          have hZ𝓕 : ∀ k, Measurable[𝓕 (s k)] (Z k) := fun k =>
            (hpc.measurable.comp (hY𝓕 (s k))).subtype_mk
          have hZ : ∀ k, Measurable (Z k) := fun k => (hZ𝓕 k).mono (h𝓕le _) le_rfl
          have hind : ∀ k, IndepFun (Z k) (ω (k + 1)) P := by
            intro k
            rw [IndepFun_iff_Indep]
            have hI := indep_iSup_of_disjoint
              (m := fun i => MeasurableSpace.comap (ω i) inferInstance)
              (fun i => (hω.measurable i).comap_le) ((iIndepFun_iff_iIndep _ _ _).mp hω.indep)
              (S := Set.Iic (s k)) (T := {k + 1}) (by
                rw [Set.disjoint_singleton_right]; have := hA2.2.1 k; simp; omega)
            refine indep_of_indep_of_le_left (indep_of_indep_of_le_right hI ?_) ?_
            · exact le_iSup₂ (f := fun j (_ : j ∈ ({k + 1} : Set ℕ)) =>
                MeasurableSpace.comap (ω j) inferInstance) (k + 1) rfl
            · exact (hZ𝓕 k).comap_le
          have hpair : ∀ k, Measurable (fun a => (Z k a, ω (k + 1) a)) := fun k =>
            (hZ k).prodMk (hω.measurable _)
          have hlaw : ∀ k, P.map (fun a => (Z k a, ω (k + 1) a)) = (P.map (Z k)).prod μ := by
            intro k
            rw [← hω.law (k + 1)]
            exact (indepFun_iff_map_prod_eq_prod_map_map (hZ k).aemeasurable
              (hω.measurable _).aemeasurable).mp (hind k)
          obtain ⟨B0, hB0'⟩ := hA1.second_moment
          refine ⟨max B0 0, le_max_right _ _, fun k => ?_⟩
          have : IsProbabilityMeasure (P.map (Z k)) := Measure.isProbabilityMeasure_map (hZ k).aemeasurable
          set ν := P.map (Z k) with hν
          have hqsm : StronglyMeasurable (fun p : X × Ξ => ‖g p‖ ^ 2) :=
            (hgm.norm.pow_const 2).stronglyMeasurable
          have hqint : Integrable (fun p : X × Ξ => ‖g p‖ ^ 2) (ν.prod μ) := by
            refine (integrable_prod_iff hqsm.aestronglyMeasurable).mpr
              ⟨ae_of_all _ fun x => ?_, ?_⟩
            · have hm : MemLp (stochGrad F (x : EuclideanSpace ℝ (Fin d))) ((2 : ℕ) : ENNReal) μ := by
                simpa using hA1.memLp x x.2
              exact hm.integrable_norm_pow two_ne_zero
            refine Integrable.of_bound (hqsm.norm.integral_prod_right').aestronglyMeasurable
              (max B0 0) (ae_of_all _ fun x => ?_)
            have h0 : 0 ≤ ∫ ξ, ‖‖g (x, ξ)‖ ^ 2‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
            rw [Real.norm_of_nonneg h0]
            simp only [norm_pow, norm_norm]
            exact (hB0' x x.2).trans (le_max_left _ _)
          have hqint' : Integrable (fun p : X × Ξ => ‖g p‖ ^ 2)
              (P.map (fun a => (Z k a, ω (k + 1) a))) := by rw [hlaw k]; exact hqint
          have hEq : (∫ a, ‖G k a‖ ^ 2 ∂P) =
              ∫ p, ‖g p‖ ^ 2 ∂(P.map (fun a => (Z k a, ω (k + 1) a))) :=
            (integral_map (hpair k).aemeasurable hqsm.aestronglyMeasurable).symm
          refine ⟨?_, ?_⟩
          · exact (integrable_map_measure hqsm.aestronglyMeasurable (hpair k).aemeasurable).mp hqint'
          · rw [hEq, hlaw k, integral_prod _ hqint]
            calc ∫ x, ∫ ξ, ‖g (x, ξ)‖ ^ 2 ∂μ ∂ν ≤ ∫ x, max B0 0 ∂ν :=
                  integral_mono hqint.integral_prod_left (integrable_const _)
                    (fun x => (hB0' x x.2).trans (le_max_left _ _))
              _ = max B0 0 := by simp
        have hGmean : ∀ k, Integrable (fun a => inner ℝ (G k a) (proj X (Y (s k) a) - xs)) P ∧
            Integrable (fun a => h (proj X (Y (s k) a))) P ∧
            ∫ a, inner ℝ (G k a) (proj X (Y (s k) a) - xs) ∂P = ∫ a, h (proj X (Y (s k) a)) ∂P := by
          have hpL : LipschitzWith 1 (proj X) := LipschitzWith.of_dist_le_mul
            (fun (y y' : EuclideanSpace ℝ (Fin d)) => by
              rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]; exact hpLip y y')
          have hpc : Continuous (proj X) := hpL.continuous
          have hgm := hA1.measurable_grad
          set g : X × Ξ → EuclideanSpace ℝ (Fin d) :=
            fun p => stochGrad F (p.1 : EuclideanSpace ℝ (Fin d)) p.2 with hg
          let 𝓕 : ℕ → MeasurableSpace Ω :=
            fun n => ⨆ i ∈ Set.Iic n, MeasurableSpace.comap (ω i) inferInstance
          have h𝓕mono : ∀ m n, m ≤ n → 𝓕 m ≤ 𝓕 n := fun m n hmn =>
            biSup_mono (fun i hi => le_trans (Set.mem_Iic.mp hi) hmn)
          have h𝓕le : ∀ n, 𝓕 n ≤ (inferInstance : MeasurableSpace Ω) := fun n =>
            iSup₂_le fun i _ => (hω.measurable i).comap_le
          have hω𝓕 : ∀ i n, i ≤ n → Measurable[𝓕 n] (ω i) := fun i n hin =>
            Measurable.of_comap_le (le_iSup₂ (f := fun j (_ : j ∈ Set.Iic n) =>
              MeasurableSpace.comap (ω j) inferInstance) i hin)
          have hY𝓕 : ∀ n, Measurable[𝓕 n] (Y n) := by
            intro n
            induction n using Nat.strong_induction_on with
            | _ n ih =>
              rcases n with _ | n
              · have : Y 0 = fun _ => Y₀ := funext hY.1
                rw [this]; exact measurable_const
              · have : Y (n + 1) = fun a => Y n a - α (n + 1) •
                    g (⟨proj X (Y (s n) a), hpX _⟩, ω (n + 1) a) := funext (hY.2 n)
                rw [this]
                have h1 : Measurable[𝓕 (n + 1)] (Y n) :=
                  (ih n (Nat.lt_succ_self n)).mono (h𝓕mono _ _ (Nat.le_succ n)) le_rfl
                have h2 : Measurable[𝓕 (n + 1)] (Y (s n)) :=
                  (ih (s n) (Nat.lt_succ_of_le (hA2.2.1 n))).mono
                    (h𝓕mono _ _ (le_trans (hA2.2.1 n) (Nat.le_succ n))) le_rfl
                have h3 : Measurable[𝓕 (n + 1)] (fun a => (⟨proj X (Y (s n) a), hpX _⟩ : X)) :=
                  (hpc.measurable.comp h2).subtype_mk
                have h4 : Measurable[𝓕 (n + 1)]
                    (fun a => g (⟨proj X (Y (s n) a), hpX _⟩, ω (n + 1) a)) :=
                  hgm.comp (h3.prodMk (hω𝓕 _ _ le_rfl))
                exact h1.sub (h4.const_smul (α (n + 1)))
          set Z : ℕ → Ω → X := fun k a => ⟨proj X (Y (s k) a), hpX _⟩ with hZdef
          have hZ𝓕 : ∀ k, Measurable[𝓕 (s k)] (Z k) := fun k =>
            (hpc.measurable.comp (hY𝓕 (s k))).subtype_mk
          have hZ : ∀ k, Measurable (Z k) := fun k => (hZ𝓕 k).mono (h𝓕le _) le_rfl
          have hind : ∀ k, IndepFun (Z k) (ω (k + 1)) P := by
            intro k
            rw [IndepFun_iff_Indep]
            have hI := indep_iSup_of_disjoint
              (m := fun i => MeasurableSpace.comap (ω i) inferInstance)
              (fun i => (hω.measurable i).comap_le) ((iIndepFun_iff_iIndep _ _ _).mp hω.indep)
              (S := Set.Iic (s k)) (T := {k + 1}) (by
                rw [Set.disjoint_singleton_right]; have := hA2.2.1 k; simp; omega)
            refine indep_of_indep_of_le_left (indep_of_indep_of_le_right hI ?_) ?_
            · exact le_iSup₂ (f := fun j (_ : j ∈ ({k + 1} : Set ℕ)) =>
                MeasurableSpace.comap (ω j) inferInstance) (k + 1) rfl
            · exact (hZ𝓕 k).comap_le
          have hpair : ∀ k, Measurable (fun a => (Z k a, ω (k + 1) a)) := fun k =>
            (hZ k).prodMk (hω.measurable _)
          have hlaw : ∀ k, P.map (fun a => (Z k a, ω (k + 1) a)) = (P.map (Z k)).prod μ := by
            intro k
            rw [← hω.law (k + 1)]
            exact (indepFun_iff_map_prod_eq_prod_map_map (hZ k).aemeasurable
              (hω.measurable _).aemeasurable).mp (hind k)
          obtain ⟨B0, hB0'⟩ := hA1.second_moment
          intro k
          have : IsProbabilityMeasure (P.map (Z k)) := Measure.isProbabilityMeasure_map (hZ k).aemeasurable
          set ν := P.map (Z k) with hν
          have hqsm : StronglyMeasurable (fun p : X × Ξ => ‖g p‖ ^ 2) :=
            (hgm.norm.pow_const 2).stronglyMeasurable
          have hqint : Integrable (fun p : X × Ξ => ‖g p‖ ^ 2) (ν.prod μ) := by
            refine (integrable_prod_iff hqsm.aestronglyMeasurable).mpr
              ⟨ae_of_all _ fun x => ?_, ?_⟩
            · have hm : MemLp (stochGrad F (x : EuclideanSpace ℝ (Fin d))) ((2 : ℕ) : ENNReal) μ := by
                simpa using hA1.memLp x x.2
              exact hm.integrable_norm_pow two_ne_zero
            refine Integrable.of_bound (hqsm.norm.integral_prod_right').aestronglyMeasurable
              (max B0 0) (ae_of_all _ fun x => ?_)
            have h0 : 0 ≤ ∫ ξ, ‖‖g (x, ξ)‖ ^ 2‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
            rw [Real.norm_of_nonneg h0]
            simp only [norm_pow, norm_norm]
            exact (hB0' x x.2).trans (le_max_left _ _)
          obtain ⟨R, hR⟩ : ∃ R, ∀ x ∈ X, ‖x - xs‖ ≤ R := by
            obtain ⟨C, hC⟩ := hXc.isBounded.exists_norm_le
            exact ⟨C + ‖xs‖, fun x hx => (norm_sub_le _ _).trans (by linarith [hC x hx])⟩
          have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR xs hxsX)
          let f : X × Ξ → ℝ := fun p => inner ℝ (g p) ((p.1 : EuclideanSpace ℝ (Fin d)) - xs)
          have hfsm : StronglyMeasurable f :=
            (hgm.inner ((measurable_subtype_coe.comp measurable_fst).sub_const xs)).stronglyMeasurable
          have hfint : Integrable f (ν.prod μ) := by
            refine ((hqint.add (integrable_const 1)).const_mul R).mono' hfsm.aestronglyMeasurable
              (ae_of_all _ fun p => ?_)
            rw [Real.norm_eq_abs]
            have hg2 : 0 ≤ ‖g p‖ ^ 2 - ‖g p‖ + 1 := by nlinarith [sq_nonneg (‖g p‖ - 1)]
            calc |f p| ≤ ‖g p‖ * ‖(p.1 : EuclideanSpace ℝ (Fin d)) - xs‖ :=
                  abs_real_inner_le_norm _ _
              _ ≤ ‖g p‖ * R := mul_le_mul_of_nonneg_left (hR _ p.1.2) (norm_nonneg _)
              _ ≤ R * (‖g p‖ ^ 2 + 1) := by nlinarith [mul_nonneg hR0 hg2]
          let H : X → ℝ := fun x => ∫ ξ, f (x, ξ) ∂μ
          have hHint : Integrable H ν := hfint.integral_prod_left
          have hHsm : StronglyMeasurable H := hfsm.integral_prod_right'
          have hfint' : Integrable f (P.map (fun a => (Z k a, ω (k + 1) a))) := by
            rw [hlaw k]; exact hfint
          refine ⟨?_, ?_, ?_⟩
          · exact (integrable_map_measure hfsm.aestronglyMeasurable (hpair k).aemeasurable).mp hfint'
          · exact (integrable_map_measure hHsm.aestronglyMeasurable (hZ k).aemeasurable).mp hHint
          · have e1 : (∫ a, inner ℝ (G k a) (proj X (Y (s k) a) - xs) ∂P) =
                ∫ p, f p ∂(P.map (fun a => (Z k a, ω (k + 1) a))) :=
              (integral_map (hpair k).aemeasurable hfsm.aestronglyMeasurable).symm
            have e2 : (∫ a, h (proj X (Y (s k) a)) ∂P) = ∫ x, H x ∂ν :=
              (integral_map (hZ k).aemeasurable hHsm.aestronglyMeasurable).symm
            rw [e1, e2, hlaw k, integral_prod _ hfint]
        have hsle : ∀ n, s n ≤ n := hA2.2.1
        have hαpos : ∀ n, 0 < α n := hA2.1
        have hYsum : ∀ n a, Y n a = Y₀ - ∑ r ∈ Finset.range n, α (r + 1) • G r a := by
          intro n a
          induction n with
          | zero => simp [hY.1 a]
          | succ n ih =>
            rw [hY.2 n a, Finset.sum_range_succ, ih]
            simp only [hG]
            abel
        have hYdiff : ∀ n a, ‖proj X (Y n a) - proj X (Y (s n) a)‖ ≤
            ∑ r ∈ Finset.Ico (s n) n, α (r + 1) * ‖G r a‖ := by
          intro n a
          refine (hpLip _ _).trans ?_
          rw [hYsum n a, hYsum (s n) a, ← Finset.sum_range_add_sum_Ico _ (hsle n)]
          have e : ∀ u v : EuclideanSpace ℝ (Fin d), Y₀ - (u + v) - (Y₀ - u) = -v := by
            intro u v; abel
          rw [e, norm_neg]
          refine (norm_sum_le _ _).trans (le_of_eq ?_)
          refine Finset.sum_congr rfl (fun r _ => ?_)
          rw [norm_smul, Real.norm_of_nonneg (hαpos _).le]
        set T : ℕ → Ω → ℝ := fun k a =>
          -2 * α (k + 1) * inner ℝ (G k a) (proj X (Y (s k) a) - xs) +
            (α (k + 1) * ∑ r ∈ Finset.Ico (s k) k, α (r + 1) * (‖G k a‖ ^ 2 + ‖G r a‖ ^ 2) +
              α (k + 1) ^ 2 * ‖G k a‖ ^ 2) with hT
        set E0 := energyAt X xs Y₀ with hE0
        have hpt : ∀ n a, energyAt X xs (Y n a) ≤ E0 + ∑ k ∈ Finset.range n, T k a := by
          intro n a
          induction n with
          | zero => simp [hY.1 a, hE0]
          | succ n ih =>
            rw [Finset.sum_range_succ]
            have hstep := hEstep xs (Y n a) (α (n + 1) • G n a)
            have hYn : Y (n + 1) a = Y n a - α (n + 1) • G n a := hY.2 n a
            rw [← hYn] at hstep
            have h1 : inner ℝ (α (n + 1) • G n a) (proj X (Y n a) - xs) =
                α (n + 1) * inner ℝ (G n a) (proj X (Y (s n) a) - xs) +
                α (n + 1) * inner ℝ (G n a) (proj X (Y n a) - proj X (Y (s n) a)) := by
              rw [real_inner_smul_left, ← mul_add, ← inner_add_right]
              congr 2; abel
            have h2 : ‖α (n + 1) • G n a‖ ^ 2 = α (n + 1) ^ 2 * ‖G n a‖ ^ 2 := by
              rw [norm_smul, Real.norm_of_nonneg (hαpos _).le, mul_pow]
            have h3 : -inner ℝ (G n a) (proj X (Y n a) - proj X (Y (s n) a)) ≤
                ‖G n a‖ * ∑ r ∈ Finset.Ico (s n) n, α (r + 1) * ‖G r a‖ := by
              have := abs_real_inner_le_norm (G n a) (proj X (Y n a) - proj X (Y (s n) a))
              have := neg_le_abs (inner ℝ (G n a) (proj X (Y n a) - proj X (Y (s n) a)))
              linarith [mul_le_mul_of_nonneg_left (hYdiff n a) (norm_nonneg (G n a))]
            have h4 : 2 * (‖G n a‖ * ∑ r ∈ Finset.Ico (s n) n, α (r + 1) * ‖G r a‖) ≤
                ∑ r ∈ Finset.Ico (s n) n, α (r + 1) * (‖G n a‖ ^ 2 + ‖G r a‖ ^ 2) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_le_sum (fun r _ => ?_)
              have := hαpos (r + 1)
              linarith [mul_nonneg this.le (sq_nonneg (‖G n a‖ - ‖G r a‖))]
            have hα := hαpos (n + 1)
            have h5 : T n a = -2 * α (n + 1) * inner ℝ (G n a) (proj X (Y (s n) a) - xs) +
                (α (n + 1) * ∑ r ∈ Finset.Ico (s n) n, α (r + 1) * (‖G n a‖ ^ 2 + ‖G r a‖ ^ 2) +
                  α (n + 1) ^ 2 * ‖G n a‖ ^ 2) := rfl
            rw [h5]
            rw [h1, h2] at hstep
            linarith [mul_le_mul_of_nonneg_left h3 hα.le, mul_le_mul_of_nonneg_left h4 hα.le]
        have hTint : ∀ k, Integrable (T k) P := by
          intro k
          refine ((hGmean k).1.const_mul _).add (((integrable_finset_sum _ (fun r _ =>
            (((hGB k).1.add (hGB r).1).const_mul _))).const_mul _).add ((hGB k).1.const_mul _))
        set I : ℕ → ℝ := fun k => ∫ a, h (proj X (Y (s k) a)) ∂P with hI
        set δ : ℕ → ℝ := fun k => ∑ r ∈ Finset.Ico (s k) k, α (r + 1) with hδdef
        have hTle : ∀ k, ∫ a, T k a ∂P ≤ -2 * α (k + 1) * I k + α (k + 1) * (2 * B * δ k) +
            α (k + 1) ^ 2 * B := by
          intro k
          have hα := hαpos (k + 1)
          have hint2 : ∀ r, Integrable (fun a => ‖G k a‖ ^ 2 + ‖G r a‖ ^ 2) P :=
            fun r => (hGB k).1.add (hGB r).1
          have iA : Integrable (fun a => -2 * α (k + 1) * inner ℝ (G k a) (proj X (Y (s k) a) - xs)) P :=
            (hGmean k).1.const_mul _
          have iS : Integrable (fun a => ∑ r ∈ Finset.Ico (s k) k, α (r + 1) * (‖G k a‖ ^ 2 + ‖G r a‖ ^ 2)) P :=
            integrable_finset_sum _ (fun r _ => ((hint2 r).const_mul _))
          have iB : Integrable (fun a => α (k + 1) * ∑ r ∈ Finset.Ico (s k) k, α (r + 1) * (‖G k a‖ ^ 2 + ‖G r a‖ ^ 2)) P :=
            iS.const_mul _
          have iC : Integrable (fun a => α (k + 1) ^ 2 * ‖G k a‖ ^ 2) P := (hGB k).1.const_mul _
          have iBC : Integrable (fun a => α (k + 1) * ∑ r ∈ Finset.Ico (s k) k, α (r + 1) * (‖G k a‖ ^ 2 + ‖G r a‖ ^ 2) +
              α (k + 1) ^ 2 * ‖G k a‖ ^ 2) P := iB.add iC
          simp only [hT]
          rw [integral_add iA iBC, integral_add iB iC]
          rw [integral_const_mul, integral_const_mul, integral_const_mul, (hGmean k).2.2,
            integral_finset_sum _ (fun r _ => ((hint2 r).const_mul _))]
          have hs : ∑ r ∈ Finset.Ico (s k) k, ∫ a, α (r + 1) * (‖G k a‖ ^ 2 + ‖G r a‖ ^ 2) ∂P ≤
              2 * B * δ k := by
            simp only [hδdef, Finset.mul_sum]
            refine Finset.sum_le_sum (fun r _ => ?_)
            rw [integral_const_mul, integral_add (hGB k).1 (hGB r).1]
            have := hαpos (r + 1)
            linarith [mul_le_mul_of_nonneg_left (add_le_add (hGB k).2 (hGB r).2) this.le]
          have := (hGB k).2
          linarith [mul_le_mul_of_nonneg_left hs hα.le, mul_le_mul_of_nonneg_left this (sq_nonneg (α (k+1)))]
        have hmain : ∀ n, 0 ≤ E0 + ∑ k ∈ Finset.range n,
            (-2 * α (k + 1) * I k + α (k + 1) * (2 * B * δ k) + α (k + 1) ^ 2 * B) := by
          intro n
          have h0 : 0 ≤ ∫ a, (E0 + ∑ k ∈ Finset.range n, T k a) ∂P :=
            integral_nonneg (fun a => (hEnn xs hxsX _).trans (hpt n a))
          rw [integral_add (integrable_const _) (integrable_finset_sum _ (fun k _ => hTint k)),
            integral_finset_sum _ (fun k _ => hTint k)] at h0
          simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h0
          linarith [Finset.sum_le_sum (fun k (_ : k ∈ Finset.range n) => hTle k)]
        have hInn : ∀ k, 0 ≤ I k := fun k => integral_nonneg (fun a => hhnn _ (hpX _))
        -- key: the bad event is null
        have hnull : ∀ ε > 0, ∀ N : ℕ,
            P {a | ∀ n ≥ N, ε ≤ Metric.infDist (proj X (Y n a)) (solutionSet F μ X)} = 0 := by
          intro ε hε N
          set A := {a | ∀ n ≥ N, ε ≤ Metric.infDist (proj X (Y n a)) (solutionSet F μ X)} with hA
          by_contra hne
          obtain ⟨c, hc, hcx⟩ := hcpos ε hε
          set q := P.real A with hq
          have hqpos : 0 < q := by
            rw [hq, measureReal_def]
            exact ENNReal.toReal_pos hne (measure_ne_top _ _)
          have hIlow : ∀ k, N ≤ s k → c * q ≤ I k := by
            intro k hk
            have := mul_meas_ge_le_integral_of_nonneg (μ := P)
              (Filter.Eventually.of_forall (fun a => hhnn _ (hpX (Y (s k) a)))) (hGmean k).2.1 c
            refine le_trans ?_ this
            refine mul_le_mul_of_nonneg_left (measureReal_mono (fun a ha => ?_)) hc.le
            exact hcx _ (hpX _) (ha (s k) hk)
          have hα1 : Tendsto (fun k => α (k + 1)) atTop (𝓝 0) := hα0.comp (tendsto_add_atTop_nat 1)
          have hev : ∀ᶠ k in atTop, N ≤ s k ∧ 2 * B * δ k + α (k + 1) * B ≤ c * q := by
            have hlim : Tendsto (fun k => 2 * B * δ k + α (k + 1) * B) atTop (𝓝 0) := by
              have := (hδ.const_mul (2 * B)).add (hα1.mul_const B)
              simpa using this
            exact (hsTend.eventually_ge_atTop N).and (hlim.eventually (ge_mem_nhds (by positivity)))
          obtain ⟨K0, hK0⟩ := eventually_atTop.1 hev
          set b : ℕ → ℝ := fun k => -2 * α (k + 1) * I k + α (k + 1) * (2 * B * δ k) +
            α (k + 1) ^ 2 * B with hb
          have hbK : ∀ k ≥ K0, b k ≤ -(c * q) * α (k + 1) := by
            intro k hk
            obtain ⟨h1, h2⟩ := hK0 k hk
            have h3 := hIlow k h1
            have := hαpos (k + 1)
            simp only [hb]
            linarith [mul_le_mul_of_nonneg_left h2 this.le, mul_le_mul_of_nonneg_left h3 this.le]
          set M := (E0 + ∑ k ∈ Finset.range K0, b k) / (c * q) + ∑ k ∈ Finset.range K0, α (k + 1)
          obtain ⟨n, hn1, hn2⟩ := ((hαdiv.eventually_gt_atTop M).and (eventually_ge_atTop K0)).exists
          have h0 := hmain n
          rw [← Finset.sum_range_add_sum_Ico _ hn2] at h0
          have hIco : ∑ k ∈ Finset.Ico K0 n, b k ≤ -(c * q) * ∑ k ∈ Finset.Ico K0 n, α (k + 1) := by
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum (fun k hk => hbK k (Finset.mem_Ico.1 hk).1)
          have hsplit := Finset.sum_range_add_sum_Ico (fun k => α (k + 1)) hn2
          have hcq : 0 < c * q := mul_pos hc hqpos
          have hM : M * (c * q) = E0 + ∑ k ∈ Finset.range K0, b k +
              (∑ k ∈ Finset.range K0, α (k + 1)) * (c * q) := by
            simp only [M]; field_simp
          have : M < ∑ k ∈ Finset.range K0, α (k + 1) + ∑ k ∈ Finset.Ico K0 n, α (k + 1) := by
            rw [hsplit]; exact hn1
          linarith [mul_lt_mul_of_pos_right this hcq]
        -- conclude
        have hae : ∀ m N : ℕ, ∀ᵐ a ∂P, ∃ n ≥ N,
            Metric.infDist (proj X (Y n a)) (solutionSet F μ X) < 1 / ((m : ℝ) + 1) := by
          intro m N
          rw [ae_iff]
          have := hnull (1 / ((m : ℝ) + 1)) (by positivity) N
          refine le_antisymm (le_trans (measure_mono ?_) this.le) bot_le
          intro a ha
          simp only [Set.mem_setOf_eq, not_exists, not_and, not_lt] at ha ⊢
          exact ha
        have hae2 : ∀ᵐ a ∂P, ∀ m N : ℕ, ∃ n ≥ N,
            Metric.infDist (proj X (Y n a)) (solutionSet F μ X) < 1 / ((m : ℝ) + 1) := by
          rw [ae_all_iff]; intro m; rw [ae_all_iff]; exact hae m
        filter_upwards [hae2] with a ha
        obtain ⟨φ, hφ, hφP⟩ := extraction_forall_of_frequently (P := fun m n =>
          Metric.infDist (proj X (Y n a)) (solutionSet F μ X) < 1 / ((m : ℝ) + 1))
          (fun m => frequently_atTop.2 (fun N => by
            obtain ⟨n, hn, h⟩ := ha m N; exact ⟨n, hn, h⟩))
        refine ⟨φ, hφ, ?_⟩
        refine squeeze_zero (fun k => Metric.infDist_nonneg) (fun k => (hφP k).le)
          tendsto_one_div_add_atTop_nhds_zero_nat
