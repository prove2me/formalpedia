-- Prove2me | solution 1 for GreedyRS.Greedy.Supplement.theorem5_enhanced
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:19:07.990421+00:00
-- url     : https://prove2.me/submissions/1a057d17-3114-4d97-83ee-79465c455eba

import Mathlib
import Definitions.hex_d4.hex_d2.Def_GreedyRS_Greedy_Supplement_Enhanced

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

set_option autoImplicit false

open GreedyRS
open GreedyRS.Greedy
open GreedyRS.Greedy.Supplement

/-- Theorem 5: the calibrated EFG+ lower bound, with n¹ in C and n^G in the survival event. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (μ : ℕ → ℝ) (v : ℕ → ℝ≥0) (X : ℕ → ℕ → Ω → ℝ)
    (hX : NormalArray P μ v X) (hv : ∀ i, 0 < v i)
    (γ σbar : ℝ) (hγ : 0 < γ) (hσbar : 0 < σbar)
    (hgap : ∀ i, 1 ≤ i → μ i ≤ μ 0 - γ) (hvar : ∀ i, (v i : ℝ) ≤ σbar ^ 2)
    (G : ℕ) (hG : 2 ≤ G) (n0 : ℝ) (hn0 : (G : ℝ) ≤ n0)
    (nsd : ℕ) (hnsd : 1 ≤ nsd) (ng : ℝ)
    (hng : Cn0 (γ / σbar) (groupLevel n0 G 1) < ENNReal.ofReal (n0 + ng)) :
    (∃ γ0 ∈ Set.Ioo 0 γ,
      Cn0 ((γ - γ0) / σbar) (groupLevel n0 G 1) = ENNReal.ofReal (n0 + ng)) ∧
    ∀ γ0 ∈ Set.Ioo 0 γ,
      Cn0 ((γ - γ0) / σbar) (groupLevel n0 G 1) = ENNReal.ofReal (n0 + ng) →
      P {ω | AboveFrom (runMean (freshTail nsd (fun i j => X i j ω)) 0)
        (groupLevel n0 G G) (μ 0 - γ0)} ≤
      Filter.liminf (fun k : ℕ => plusPCS P X k nsd G n0
        ⌊((nsd : ℝ) + n0 + ng) * k⌋₊) Filter.atTop := by
          have hmono : ∀ x y : ℝ, x ≤ y → ∀ m : ℕ, Cn0 y m ≤ Cn0 x m := by
            intro x y hxy m
            unfold Cn0
            refine lintegral_mono fun z => ?_
            unfold crossTime
            have : (⨅ (n : ℕ) (_ : m ≤ n ∧ zbar z n < x), (n : ℕ∞)) ≥
                ⨅ (n : ℕ) (_ : m ≤ n ∧ zbar z n < y), (n : ℕ∞) := by
              refine iInf_mono fun n => ?_
              refine le_iInf fun h => ?_
              exact iInf_le_of_le ⟨h.1, lt_of_lt_of_le h.2 hxy⟩ le_rfl
            exact ENat.toENNReal_le.mpr this
          have hn1 : 1 ≤ groupLevel n0 G 1 := by
            unfold groupLevel groupDenom
            have hG' : (2:ℝ) ≤ G := by exact_mod_cast hG
            have h2 : (4:ℝ) ≤ 2 ^ G := by
              calc (4:ℝ) = 2 ^ 2 := by norm_num
                _ ≤ 2 ^ G := pow_le_pow_right₀ (by norm_num) hG
            have hcast : ((2 ^ G - 1 : ℕ) : ℝ) = (2:ℝ) ^ G - 1 := by
              rw [Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow]; norm_num
            rw [Nat.one_le_floor_iff, hcast]
            simp only [Nat.sub_self, pow_zero, mul_one]
            rw [le_div_iff₀ (by linarith)]
            nlinarith
          have hP : IsProbabilityMeasure stdNormalSeq := by unfold stdNormalSeq; infer_instance
          have hind : iIndepFun (fun (j : ℕ) (z : ℕ → ℝ) => z j) stdNormalSeq := by
            unfold stdNormalSeq
            exact iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
          have hlaw1 : ∀ j : ℕ, stdNormalSeq.map (fun z : ℕ → ℝ => z j) = gaussianReal 0 1 := by
            intro j; unfold stdNormalSeq; exact Measure.infinitePi_map_eval _ j
          have hSmeas : ∀ n : ℕ, Measurable (fun z : ℕ → ℝ => ∑ j ∈ Finset.range n, z j) := by
            intro n; fun_prop
          have hsum : ∀ n : ℕ, stdNormalSeq.map (fun z : ℕ → ℝ => ∑ j ∈ Finset.range n, z j)
              = gaussianReal 0 (n : ℝ≥0) := by
            intro n
            induction n with
            | zero => simp [gaussianReal_zero_var]
            | succ n ih =>
              have hi := hind.indepFun_finsetSum_of_notMem (fun j => measurable_pi_apply j)
                (s := Finset.range n) (i := n) (by simp)
              have := gaussianReal_add_gaussianReal_of_indepFun hi
                (by rw [← ih]; congr 1; ext z; simp [Finset.sum_apply]) (hlaw1 n)
              simp only [zero_add] at this
              rw [show (fun z : ℕ → ℝ => ∑ j ∈ Finset.range (n+1), z j)
                  = (∑ j ∈ Finset.range n, fun z : ℕ → ℝ => z j) + (fun z => z n) by
                    ext z; simp [Finset.sum_range_succ, Finset.sum_apply], this]
              congr 1; push_cast; ring
          have hnoatom : ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, stdNormalSeq {z | zbar z n = x} = 0 := by
            intro n hn x
            have hn' : (n : ℝ) ≠ 0 := by positivity
            have : {z : ℕ → ℝ | zbar z n = x} =
                (fun z : ℕ → ℝ => ∑ j ∈ Finset.range n, z j) ⁻¹' {n * x} := by
              ext z; simp only [zbar, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
              constructor
              · intro h; rw [← h]; field_simp
              · intro h; rw [h]; field_simp
            rw [this, ← Measure.map_apply (hSmeas n) (measurableSet_singleton _), hsum n]
            have : NullSingletonClass (gaussianReal 0 (n : ℝ≥0)) :=
              nullSingletonClass_gaussianReal (by exact_mod_cast (show n ≠ 0 by omega))
            exact measure_singleton _
          have htail : ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 < x →
              stdNormalSeq {z | x ≤ zbar z n} ≤ ENNReal.ofReal (Real.exp (-(n * x ^ 2 / 2))) := by
            intro n hn x hx
            have hn' : (0 : ℝ) < n := by exact_mod_cast hn
            have : {z : ℕ → ℝ | x ≤ zbar z n} =
                (fun z : ℕ → ℝ => ∑ j ∈ Finset.range n, z j) ⁻¹' {y | n * x ≤ y} := by
              ext z; simp only [zbar, Set.mem_ofPred_eq, Set.mem_preimage]
              rw [le_div_iff₀ hn', mul_comm]
            rw [this, ← Measure.map_apply (hSmeas n) (show MeasurableSet {y : ℝ | (n:ℝ) * x ≤ y} from measurableSet_Ici), hsum n]
            have hc := measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 (n : ℝ≥0)) (X := id) (t := x)
              (n * x) hx.le (integrable_exp_mul_gaussianReal x)
            rw [mgf_id_gaussianReal] at hc
            rw [← ofReal_measureReal]
            apply ENNReal.ofReal_le_ofReal
            refine le_trans hc ?_
            rw [← Real.exp_add]
            apply le_of_eq; congr 1; push_cast; ring
          have hzm : ∀ n : ℕ, Measurable (fun z : ℕ → ℝ => zbar z n) := by
            intro n; unfold zbar; fun_prop
          have hpt : ∀ x : ℝ, ∀ m : ℕ, ∀ z : ℕ → ℝ, ((crossTime x m z : ℕ∞) : ℝ≥0∞) ≤
              (m : ℝ≥0∞) + ∑' n : ℕ, Set.indicator {z : ℕ → ℝ | x ≤ zbar z (m + n)} 1 z := by
            intro x m z
            have key : ∀ K : ℕ, ((m + K : ℕ) : ℕ∞) ≤ crossTime x m z →
                (K : ℝ≥0∞) ≤ ∑' n : ℕ, Set.indicator {z : ℕ → ℝ | x ≤ zbar z (m + n)} 1 z := by
              intro K hK
              have h1 : ∀ n < K, Set.indicator {z : ℕ → ℝ | x ≤ zbar z (m + n)} (1 : (ℕ → ℝ) → ℝ≥0∞) z
                  = 1 := by
                intro n hn
                rw [Set.indicator_of_mem]; · rfl
                simp only [Set.mem_ofPred_eq]
                by_contra hlt
                push Not at hlt
                have : crossTime x m z ≤ ((m + n : ℕ) : ℕ∞) :=
                  iInf₂_le (m + n) ⟨by omega, hlt⟩
                have := hK.trans this
                have := ENat.natCast_le_natCast.mp this
                omega
              calc (K : ℝ≥0∞) = ∑ n ∈ Finset.range K,
                    Set.indicator {z : ℕ → ℝ | x ≤ zbar z (m + n)} (1 : (ℕ → ℝ) → ℝ≥0∞) z := by
                    rw [Finset.sum_congr rfl (fun n hn => h1 n (Finset.mem_range.mp hn))]; simp
                _ ≤ _ := ENNReal.sum_le_tsum _
            generalize hT : crossTime x m z = T at key
            induction T using ENat.recTopCoe with
            | top =>
              have : ∑' n : ℕ, Set.indicator {z : ℕ → ℝ | x ≤ zbar z (m + n)} (1 : (ℕ → ℝ) → ℝ≥0∞) z = ⊤ := by
                refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
                obtain ⟨K, hK⟩ := exists_nat_gt (r : ℝ)
                refine le_trans ?_ (key K le_top)
                exact_mod_cast hK.le
              rw [this]; simp
            | coe N =>
              by_cases hN : N ≤ m
              · simp only [ENat.toENNReal_coe]
                exact le_trans (by exact_mod_cast hN) le_self_add
              · have := key (N - m) (by rw [show m + (N - m) = N by omega])
                simp only [ENat.toENNReal_coe]
                calc (N : ℝ≥0∞) = (m : ℝ≥0∞) + ((N - m : ℕ) : ℝ≥0∞) := by
                      rw [← Nat.cast_add]; congr 1; omega
                  _ ≤ _ := by gcongr
          have hfin : ∀ x : ℝ, 0 < x → ∀ m : ℕ, 1 ≤ m → Cn0 x m < ⊤ := by
            intro x hx m hm
            unfold Cn0
            refine lt_of_le_of_lt (lintegral_mono (hpt x m)) ?_
            rw [lintegral_add_right _ (by
              exact Measurable.ennreal_tsum fun n => (measurable_one.indicator
                (measurableSet_le measurable_const (hzm _))))]
            rw [lintegral_const, measure_univ, mul_one]
            rw [lintegral_tsum (fun n => (measurable_one.indicator
                (measurableSet_le measurable_const (hzm _))).aemeasurable)]
            simp_rw [lintegral_indicator_one (measurableSet_le measurable_const (hzm _))]
            refine ENNReal.add_lt_top.mpr ⟨by simp, ?_⟩
            have hle : ∀ n : ℕ, stdNormalSeq {z : ℕ → ℝ | x ≤ zbar z (m + n)} ≤
                ENNReal.ofReal (Real.exp (-(m * x ^ 2 / 2)) * Real.exp (-(x ^ 2 / 2)) ^ n) := by
              intro n
              refine (htail (m + n) (by omega) x hx).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
              rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
            have hsumm : Summable (fun n : ℕ => Real.exp (-(m * x ^ 2 / 2)) * Real.exp (-(x ^ 2 / 2)) ^ n) :=
              (summable_geometric_of_lt_one (Real.exp_pos _).le
                (Real.exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_pos hx]))).mul_left _
            refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hle) ?_
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsumm]
            exact ENNReal.ofReal_lt_top
          have hctm : ∀ x : ℝ, ∀ m : ℕ, Measurable (fun z => ((crossTime x m z : ℕ∞) : ℝ≥0∞)) := by
            intro x m
            have : (fun z => ((crossTime x m z : ℕ∞) : ℝ≥0∞)) =
                fun z => ⨅ n : ℕ, (if m ≤ n ∧ zbar z n < x then ((n : ℕ∞) : ℝ≥0∞) else ⊤) := by
              ext z
              unfold crossTime
              rw [ENat.toENNReal_iInf]
              congr 1; ext n
              split_ifs with h
              · simp [h]
              · simp [h]
            rw [this]
            refine Measurable.iInf fun n => ?_
            refine Measurable.ite ?_ measurable_const measurable_const
            exact (MeasurableSet.const _).inter (measurableSet_lt (hzm n) measurable_const)
          have hctanti : ∀ x y : ℝ, x ≤ y → ∀ m : ℕ, ∀ z : ℕ → ℝ, crossTime y m z ≤ crossTime x m z := by
            intro x y hxy m z
            unfold crossTime
            refine iInf_mono fun n => ?_
            refine le_iInf fun h => ?_
            exact iInf_le_of_le ⟨h.1, lt_of_lt_of_le h.2 hxy⟩ le_rfl
          have hloc : ∀ x0 : ℝ, ∀ m N : ℕ, ∀ z : ℕ → ℝ, crossTime x0 m z = (N : ℕ∞) →
              (∀ n, zbar z n ≠ x0) → ∀ᶠ x in 𝓝 x0, crossTime x m z = (N : ℕ∞) := by
            intro x0 m N z hN hne
            have hlow : ∀ n, m ≤ n → zbar z n < x0 → N ≤ n := by
              intro n h1 h2
              have : crossTime x0 m z ≤ (n : ℕ∞) := iInf₂_le n ⟨h1, h2⟩
              rw [hN] at this; exact_mod_cast this
            have hwit : m ≤ N ∧ zbar z N < x0 := by
              have : crossTime x0 m z < ((N + 1 : ℕ) : ℕ∞) := by
                rw [hN]; exact_mod_cast Nat.lt_succ_self N
              unfold crossTime at this
              obtain ⟨n, hn⟩ := iInf_lt_iff.mp this
              obtain ⟨hp, hn2⟩ := iInf_lt_iff.mp hn
              have h3 : n ≤ N := by have := ENat.natCast_lt_natCast.mp hn2; omega
              have h4 := hlow n hp.1 hp.2
              obtain rfl : n = N := le_antisymm h3 h4
              exact hp
            have hgt : ∀ n ∈ Finset.Ico m N, x0 < zbar z n := by
              intro n hn
              rw [Finset.mem_Ico] at hn
              rcases lt_or_gt_of_ne (hne n) with h | h
              · have := hlow n hn.1 h; omega
              · exact h
            have e1 : ∀ᶠ x in 𝓝 x0, zbar z N < x := lt_mem_nhds hwit.2
            have e2 : ∀ᶠ x in 𝓝 x0, ∀ n ∈ Finset.Ico m N, x < zbar z n :=
              (Finset.eventually_all _).mpr fun n hn => gt_mem_nhds (hgt n hn)
            filter_upwards [e1, e2] with x hx1 hx2
            apply le_antisymm
            · exact iInf₂_le N ⟨hwit.1, hx1⟩
            · refine le_iInf₂ fun n hn => ?_
              by_contra hlt
              push Not at hlt
              have hlt' : n < N := by exact_mod_cast hlt
              have := hx2 n (Finset.mem_Ico.mpr ⟨hn.1, hlt'⟩)
              linarith [hn.2]
          have hcontC : ∀ x0 : ℝ, 0 < x0 → ∀ m : ℕ, 1 ≤ m → ContinuousAt (fun x => Cn0 x m) x0 := by
            intro x0 hx0 m hm
            unfold ContinuousAt Cn0
            refine tendsto_lintegral_filter_of_dominated_convergence
              (fun z => ((crossTime (x0 / 2) m z : ℕ∞) : ℝ≥0∞))
              (Eventually.of_forall fun x => hctm x m) ?_ ?_ ?_
            · filter_upwards [lt_mem_nhds (show x0 / 2 < x0 by linarith)] with x hx
              exact Eventually.of_forall fun z => ENat.toENNReal_le.mpr (hctanti _ _ hx.le m z)
            · exact (hfin (x0 / 2) (by linarith) m hm).ne
            · have hae1 : ∀ᵐ z ∂stdNormalSeq, ((crossTime x0 m z : ℕ∞) : ℝ≥0∞) < ⊤ :=
                ae_lt_top (hctm x0 m) (hfin x0 hx0 m hm).ne
              have hae2 : ∀ᵐ z ∂stdNormalSeq, ∀ n, zbar z n ≠ x0 := by
                rw [ae_all_iff]
                intro n
                rcases Nat.eq_zero_or_pos n with h | h
                · subst h; exact Eventually.of_forall fun z => by simp [zbar]; exact hx0.ne
                · rw [ae_iff]; simpa using hnoatom n h x0
              filter_upwards [hae1, hae2] with z h1 h2
              have hne : crossTime x0 m z ≠ ⊤ := by
                intro h; rw [h] at h1; simp at h1
              obtain ⟨N, hN⟩ := WithTop.ne_top_iff_exists.mp hne
              refine tendsto_const_nhds.congr' ?_
              filter_upwards [hloc x0 m N z hN.symm h2] with x hx
              rw [hx, ← hN]; rfl
          have hdiv : ∀ m : ℕ, 1 ≤ m → ∀ R : ℝ≥0∞, R < ⊤ → ∃ x : ℝ, 0 < x ∧ R ≤ Cn0 x m := by
            have hperm : ∀ σ : ℕ ≃ ℕ, stdNormalSeq.map (fun z : ℕ → ℝ => z ∘ σ) = stdNormalSeq := by
              intro σ
              have := Measure.infinitePi_map_piCongrLeft (fun _ : ℕ => gaussianReal 0 1) σ.symm
              unfold stdNormalSeq
              convert this using 2
              ext z b
              have h := Equiv.piCongrLeft_apply_apply (P := fun _ : ℕ => ℝ) σ.symm z (σ b)
              rw [Equiv.symm_apply_apply] at h
              rw [MeasurableEquiv.coe_piCongrLeft, h]; rfl
            have hpermm : ∀ σ : ℕ ≃ ℕ, Measurable (fun z : ℕ → ℝ => z ∘ σ) := by
              intro σ; exact measurable_pi_lambda _ (fun i => measurable_pi_apply _)
            have hrot : ∀ N : ℕ, 0 < N → ∀ r : ℕ, ∃ σ : ℕ ≃ ℕ, ∀ i < N, σ i = (r + i) % N := by
              intro N hN r
              have ha : r % N < N := Nat.mod_lt _ hN
              refine ⟨{ toFun := fun i => if i < N then (r % N + i) % N else i
                        invFun := fun j => if j < N then (j + (N - r % N)) % N else j
                        left_inv := ?_
                        right_inv := ?_ }, ?_⟩
              · intro i
                by_cases hi : i < N
                · simp only [hi, if_true, Nat.mod_lt _ hN]
                  rw [Nat.mod_add_mod, show r % N + i + (N - r % N) = i + N by omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt hi]
                · simp [hi]
              · intro j
                by_cases hj : j < N
                · simp only [hj, if_true, Nat.mod_lt _ hN]
                  rw [Nat.add_mod_mod, show r % N + (j + (N - r % N)) = j + N by omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt hj]
                · simp [hj]
              · intro i hi
                simp only [Equiv.coe_fn_mk, hi, if_true]
                rw [Nat.mod_add_mod]
            have hcyc : ∀ N : ℕ, 0 < N → ∀ z : ℕ → ℝ, 0 < ∑ i ∈ Finset.range N, z i →
                ∃ r < N, ∀ k, 1 ≤ k → k ≤ N → 0 < ∑ i ∈ Finset.range k, z ((r + i) % N) := by
              intro N hN z hS
              set Ps : ℕ → ℝ := fun j => ∑ i ∈ Finset.range j, z i with hPs
              have hne : (Finset.range N).Nonempty := ⟨0, by simpa using hN⟩
              obtain ⟨j0, hj0, hmin⟩ := Finset.exists_min_image (Finset.range N) Ps hne
              set F := (Finset.range N).filter (fun j => Ps j = Ps j0) with hF
              have hFne : F.Nonempty := ⟨j0, Finset.mem_filter.mpr ⟨hj0, rfl⟩⟩
              have hrF : F.max' hFne ∈ F := F.max'_mem hFne
              set r := F.max' hFne with hr
              have hrN : r < N := Finset.mem_range.mp (Finset.mem_filter.mp hrF).1
              have hrmin : ∀ j < N, Ps r ≤ Ps j := by
                intro j hj; have : Ps r = Ps j0 := (Finset.mem_filter.mp hrF).2
                rw [this]; exact hmin j (Finset.mem_range.mpr hj)
              have hrstrict : ∀ j, r < j → j < N → Ps r < Ps j := by
                intro j h1 h2
                rcases (hrmin j h2).lt_or_eq with h | h
                · exact h
                · exfalso
                  have hjF : j ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h2,
                    by rw [← h]; exact (Finset.mem_filter.mp hrF).2⟩
                  have := F.le_max' j hjF
                  omega
              have hP0 : Ps 0 = 0 := by simp [hPs]
              have hPN : 0 < Ps N := hS
              refine ⟨r, hrN, fun k hk1 hkN => ?_⟩
              by_cases hk : r + k ≤ N
              · have : ∑ i ∈ Finset.range k, z ((r + i) % N) = Ps (r + k) - Ps r := by
                  simp only [hPs]
                  rw [Finset.sum_range_add, add_sub_cancel_left]
                  refine Finset.sum_congr rfl fun i hi => ?_
                  rw [Nat.mod_eq_of_lt (by simp at hi; omega)]
                rw [this, sub_pos]
                rcases hk.lt_or_eq with h | h
                · exact hrstrict _ (by omega) h
                · rw [h]; have := hrmin 0 hN; linarith
              · push Not at hk
                have hsplit : Ps N = Ps r + ∑ i ∈ Finset.range (N - r), z (r + i) := by
                  simp only [hPs]
                  conv_lhs => rw [show N = r + (N - r) by omega]
                  rw [Finset.sum_range_add]
                have : ∑ i ∈ Finset.range k, z ((r + i) % N) = (Ps N - Ps r) + Ps (r + k - N) := by
                  conv_lhs => rw [show k = (N - r) + (r + k - N) by omega]
                  rw [Finset.sum_range_add, hsplit, add_sub_cancel_left]
                  congr 1
                  · refine Finset.sum_congr rfl fun i hi => ?_
                    rw [Nat.mod_eq_of_lt (by simp at hi; omega)]
                  · simp only [hPs]
                    refine Finset.sum_congr rfl fun i hi => ?_
                    simp at hi
                    rw [show r + (N - r + i) = i + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rw [this]
                have := hrmin (r + k - N) (by omega)
                have := hrmin 0 hN
                linarith
            set B : ℕ → Set (ℕ → ℝ) := fun N =>
              {z | ∀ k, 1 ≤ k → k ≤ N → 0 < ∑ i ∈ Finset.range k, z i} with hB
            have hBm : ∀ N, MeasurableSet (B N) := by
              intro N
              have : B N = ⋂ k ∈ Finset.Icc 1 N, {z : ℕ → ℝ | 0 < ∑ i ∈ Finset.range k, z i} := by
                ext z; simp only [hB, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_Icc]
                exact ⟨fun h k hk => h k hk.1 hk.2, fun h k h1 h2 => h k ⟨h1, h2⟩⟩
              rw [this]
              exact Finset.measurableSet_biInter _ fun k _ => measurableSet_lt measurable_const (hSmeas k)
            have hhalf : ∀ N : ℕ, 1 ≤ N →
                1 ≤ 2 * stdNormalSeq {z : ℕ → ℝ | 0 < ∑ i ∈ Finset.range N, z i} := by
              intro N hN
              have e : ∀ s : Set ℝ, MeasurableSet s →
                  stdNormalSeq ((fun z : ℕ → ℝ => ∑ i ∈ Finset.range N, z i) ⁻¹' s)
                    = gaussianReal 0 (N : ℝ≥0) s := by
                intro s hs; rw [← Measure.map_apply (hSmeas N) hs, hsum N]
              have h1 : {z : ℕ → ℝ | 0 < ∑ i ∈ Finset.range N, z i} =
                  (fun z : ℕ → ℝ => ∑ i ∈ Finset.range N, z i) ⁻¹' Set.Ioi 0 := rfl
              rw [h1, e _ measurableSet_Ioi]
              have hm : (gaussianReal 0 (N : ℝ≥0)).map (fun x => -x) = gaussianReal 0 (N : ℝ≥0) := by
                simpa using gaussianReal_map_neg (μ := 0) (v := (N : ℝ≥0))
              have hsym : gaussianReal 0 (N : ℝ≥0) (Set.Iio 0) = gaussianReal 0 (N : ℝ≥0) (Set.Ioi 0) := by
                conv_lhs => rw [← hm]
                rw [Measure.map_apply measurable_neg measurableSet_Iio]
                congr 1; ext x; simp
              have : NullSingletonClass (gaussianReal 0 (N : ℝ≥0)) :=
                nullSingletonClass_gaussianReal (by exact_mod_cast (show N ≠ 0 by omega))
              have hIic : gaussianReal 0 (N : ℝ≥0) (Set.Iic 0) ≤ gaussianReal 0 (N : ℝ≥0) (Set.Ioi 0) := by
                rw [← Set.Iio_union_right, ← hsym]
                refine (measure_union_le _ _).trans ?_
                simp
              have htot : gaussianReal 0 (N : ℝ≥0) (Set.Iic 0) + gaussianReal 0 (N : ℝ≥0) (Set.Ioi 0) = 1 := by
                rw [← measure_union (Set.disjoint_left.mpr fun x h1 h2 => by
                  simp at h1 h2; linarith) measurableSet_Ioi, Set.Iic_union_Ioi, measure_univ]
              calc (1 : ℝ≥0∞) = _ := htot.symm
                _ ≤ gaussianReal 0 (N : ℝ≥0) (Set.Ioi 0) + gaussianReal 0 (N : ℝ≥0) (Set.Ioi 0) := by
                  gcongr
                _ = _ := by rw [two_mul]
            have hBlow : ∀ N : ℕ, 1 ≤ N → 1 ≤ 2 * ((N : ℝ≥0∞) * stdNormalSeq (B N)) := by
              intro N hN
              have := fun r => hrot N hN r
              choose σ hσ using this
              refine (hhalf N hN).trans ?_
              gcongr
              calc stdNormalSeq {z : ℕ → ℝ | 0 < ∑ i ∈ Finset.range N, z i}
                  ≤ stdNormalSeq (⋃ r ∈ Finset.range N, (fun z : ℕ → ℝ => z ∘ σ r) ⁻¹' B N) := by
                    refine measure_mono fun z hz => ?_
                    obtain ⟨r, hr, hpos⟩ := hcyc N hN z hz
                    simp only [Set.mem_iUnion, Set.mem_preimage]
                    refine ⟨r, Finset.mem_range.mpr hr, fun k hk1 hkN => ?_⟩
                    rw [Finset.sum_congr rfl fun i hi => ?_]
                    · exact hpos k hk1 hkN
                    · simp only [Function.comp]; rw [hσ r i (by simp at hi; omega)]
                _ ≤ ∑ r ∈ Finset.range N, stdNormalSeq ((fun z : ℕ → ℝ => z ∘ σ r) ⁻¹' B N) :=
                    measure_biUnion_finset_le _ _
                _ = ∑ r ∈ Finset.range N, stdNormalSeq (B N) := by
                    refine Finset.sum_congr rfl fun r _ => ?_
                    rw [← Measure.map_apply (hpermm _) (hBm N), hperm]
                _ = N * stdNormalSeq (B N) := by simp
            have htop : ∑' N, stdNormalSeq (B N) = ⊤ := by
              by_contra hne
              have hle : ∀ N : ℕ, ((((2 : ℝ≥0) * ((N : ℝ≥0) + 1))⁻¹ : ℝ≥0) : ℝ≥0∞) ≤ stdNormalSeq (B (N + 1)) := by
                intro N
                have h := hBlow (N + 1) (by omega)
                rw [← mul_assoc] at h
                rw [ENNReal.coe_inv (by positivity)]
                push_cast
                rw [ENNReal.inv_le_iff_le_mul (by simp) (fun h => absurd h (by finiteness))]
                convert h using 2; push_cast; ring
              have h2 : ∑' N : ℕ, ((((2 : ℝ≥0) * ((N : ℝ≥0) + 1))⁻¹ : ℝ≥0) : ℝ≥0∞) ≠ ⊤ := by
                refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
                refine ne_top_of_le_ne_top hne ?_
                exact ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective 1) _
              rw [ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe] at h2
              apply Real.not_summable_one_div_natCast
              rw [← summable_nat_add_iff 1]
              have := h2.mul_left 2
              refine this.congr fun N => ?_
              push_cast
              field_simp
            set A : ℝ → ℕ → Set (ℕ → ℝ) := fun x N =>
              {z | ∀ k, 1 ≤ k → k ≤ N → x * k ≤ ∑ i ∈ Finset.range k, z i} with hA
            have hAm : ∀ x N, MeasurableSet (A x N) := by
              intro x N
              have : A x N = ⋂ k ∈ Finset.Icc 1 N, {z : ℕ → ℝ | x * k ≤ ∑ i ∈ Finset.range k, z i} := by
                ext z; simp only [hA, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_Icc]
                exact ⟨fun h k hk => h k hk.1 hk.2, fun h k h1 h2 => h k ⟨h1, h2⟩⟩
              rw [this]
              exact Finset.measurableSet_biInter _ fun k _ => measurableSet_le measurable_const (hSmeas k)
            have hAcross : ∀ x N z, z ∈ A x N → (N : ℕ∞) < crossTime x 1 z := by
              intro x N z hz
              unfold crossTime
              refine lt_of_lt_of_le (show (N : ℕ∞) < ((N + 1 : ℕ) : ℕ∞) by exact_mod_cast Nat.lt_succ_self N) ?_
              refine le_iInf₂ fun n hn => ?_
              by_contra hlt; push Not at hlt
              have hn' : n ≤ N := by have := ENat.natCast_lt_natCast.mp hlt; omega
              have := hz n hn.1 hn'
              have hnpos : (0:ℝ) < n := by exact_mod_cast hn.1
              have h2 := hn.2; unfold zbar at h2; rw [div_lt_iff₀ hnpos] at h2; linarith
            have hptw : ∀ x z M, ∑ N ∈ Finset.range M, (A x N).indicator (1 : (ℕ → ℝ) → ℝ≥0∞) z ≤
                ((crossTime x 1 z : ℕ∞) : ℝ≥0∞) := by
              intro x z M
              have h := fun N => hAcross x N z
              generalize crossTime x 1 z = T at h
              calc ∑ N ∈ Finset.range M, (A x N).indicator (1 : (ℕ → ℝ) → ℝ≥0∞) z
                  ≤ ∑ N ∈ Finset.range M, (if (N : ℕ∞) < T then (1 : ℝ≥0∞) else 0) := by
                    refine Finset.sum_le_sum fun N _ => ?_
                    by_cases hz : z ∈ A x N
                    · simp [Set.indicator_of_mem hz, h N hz]
                    · simp [Set.indicator_of_notMem hz]
                _ = ((((Finset.range M).filter (fun N : ℕ => (N : ℕ∞) < T)).card : ℕ) : ℝ≥0∞) := by
                    rw [Finset.sum_boole]
                _ ≤ (T : ℝ≥0∞) := by
                    induction T using ENat.recTopCoe with
                    | top => simp
                    | coe t =>
                      rw [ENat.toENNReal_coe]
                      exact_mod_cast (Finset.card_le_card (fun N hN => by
                        simp only [Finset.mem_filter, Nat.cast_lt] at hN
                        exact Finset.mem_range.mpr hN.2)).trans (Finset.card_range t).le
            have hClow : ∀ x m M, 1 ≤ m → ∑ N ∈ Finset.range M, stdNormalSeq (A x N) ≤ Cn0 x m := by
              intro x m M hm
              calc ∑ N ∈ Finset.range M, stdNormalSeq (A x N)
                  = ∫⁻ z, ∑ N ∈ Finset.range M, (A x N).indicator (1 : (ℕ → ℝ) → ℝ≥0∞) z ∂stdNormalSeq := by
                    rw [lintegral_finsetSum _ (fun N _ => measurable_one.indicator (hAm x N))]
                    simp_rw [lintegral_indicator_one (hAm x _)]
                _ ≤ ∫⁻ z, ((crossTime x 1 z : ℕ∞) : ℝ≥0∞) ∂stdNormalSeq := lintegral_mono (hptw x · M)
                _ ≤ Cn0 x m := by
                    refine lintegral_mono fun z => ENat.toENNReal_le.mpr ?_
                    unfold crossTime
                    refine iInf_mono fun n => ?_
                    refine le_iInf fun h => ?_
                    exact iInf_le_of_le ⟨le_trans hm h.1, h.2⟩ le_rfl
            have hlim : ∀ N, Tendsto (fun j : ℕ => stdNormalSeq (A (1 / ((j : ℝ) + 1)) N)) atTop
                (𝓝 (stdNormalSeq (B N))) := by
              intro N
              have hmono : Monotone (fun j : ℕ => A (1 / ((j : ℝ) + 1)) N) := by
                intro j j' hjj z hz k hk1 hkN
                refine le_trans ?_ (hz k hk1 hkN)
                gcongr
              have hU : ⋃ j : ℕ, A (1 / ((j : ℝ) + 1)) N = B N := by
                ext z
                simp only [Set.mem_iUnion, hA, hB, Set.mem_ofPred_eq]
                constructor
                · rintro ⟨j, hj⟩ k hk1 hkN
                  refine lt_of_lt_of_le ?_ (hj k hk1 hkN)
                  have : (0:ℝ) < k := by exact_mod_cast hk1
                  positivity
                · intro hz
                  have hev : ∀ k ∈ Finset.Icc 1 N, ∀ᶠ j : ℕ in atTop,
                      1 / ((j : ℝ) + 1) * k ≤ ∑ i ∈ Finset.range k, z i := by
                    intro k hk
                    rw [Finset.mem_Icc] at hk
                    have ht : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1) * k) atTop (𝓝 0) := by
                      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (k : ℝ)
                    exact (ht.eventually (gt_mem_nhds (hz k hk.1 hk.2))).mono fun j hj => hj.le
                  obtain ⟨j, hj⟩ := ((Finset.eventually_all _).mpr hev).exists
                  exact ⟨j, fun k hk1 hkN => hj k (Finset.mem_Icc.mpr ⟨hk1, hkN⟩)⟩
              rw [← hU]
              exact tendsto_measure_iUnion_atTop hmono
            intro m hm R hR
            rw [ENNReal.tsum_eq_iSup_nat] at htop
            obtain ⟨M, hM⟩ := lt_iSup_iff.mp (htop ▸ hR)
            have ht := tendsto_finsetSum (Finset.range M) (fun N _ => hlim N)
            obtain ⟨j, hj⟩ := (ht.eventually (lt_mem_nhds hM)).exists
            refine ⟨1 / ((j : ℝ) + 1), by positivity, ?_⟩
            exact hj.le.trans (hClow _ m M hm)
          have hstrict : ∀ x y : ℝ, 0 < x → x < y → ∀ m : ℕ, 1 ≤ m → Cn0 y m < Cn0 x m := by
            intro x y hx hxy m hm
            let S : Set (ℕ → ℝ) := {z | (m:ℝ) * x < ∑ j ∈ Finset.range m, z j ∧
              (∑ j ∈ Finset.range m, z j) < (m:ℝ) * y}
            have hmpos : (0:ℝ) < m := by exact_mod_cast hm
            have hSpos : stdNormalSeq S ≠ 0 := by
              have heq : stdNormalSeq S = gaussianReal 0 (m : ℝ≥0) (Set.Ioo ((m:ℝ)*x) ((m:ℝ)*y)) := by
                rw [← hsum m, Measure.map_apply (hSmeas m) measurableSet_Ioo]; rfl
              rw [heq]
              intro h
              have := gaussianReal_absolutelyContinuous' 0 (v := (m : ℝ≥0)) (by positivity) h
              have hpos : (0:ℝ≥0∞) < volume (Set.Ioo ((m:ℝ)*x) ((m:ℝ)*y)) := by
                rw [Real.volume_Ioo, ENNReal.ofReal_pos]; nlinarith
              exact hpos.ne' this
            apply lintegral_strict_mono_of_ae_le_of_ae_lt_on (hctm x m).aemeasurable
              (hfin y (hx.trans hxy) m hm).ne (Eventually.of_forall fun z =>
                ENat.toENNReal_le.2 (hctanti x y hxy.le m z)) hSpos
            refine Eventually.of_forall fun z hz => ENat.toENNReal_lt.2 ?_
            have hxm : x < zbar z m := (lt_div_iff₀ hmpos).2 (by simpa [mul_comm] using hz.1)
            have hym : zbar z m < y := (div_lt_iff₀ hmpos).2 (by simpa [mul_comm] using hz.2)
            have hycross : crossTime y m z ≤ (m : ℕ∞) := iInf₂_le m ⟨le_rfl, hym⟩
            refine hycross.trans_lt (lt_of_lt_of_le (show (m : ℕ∞) < ((m+1:ℕ):ℕ∞) by exact_mod_cast Nat.lt_succ_self m) ?_)
            refine le_iInf₂ fun n hn => ?_
            have hmn : m+1 ≤ n := by
              by_contra h; have : n=m := by omega
              subst n; linarith [hn.2]
            exact_mod_cast hmn
          have hunbound : ∀ᵐ z ∂stdNormalSeq, ¬ BddBelow (Set.range fun n => ∑ j ∈ Finset.range n, z j) := by
            classical
            let S : (ℕ → ℝ) → ℕ → ℝ := fun z n => ∑ j ∈ Finset.range n, z j
            let U : Set (ℕ → ℝ) := {z | ¬ BddBelow (Set.range (S z))}
            have hshift : ∀ N z, BddBelow (Set.range (S z)) ↔
                BddBelow (Set.range fun n => ∑ j ∈ Finset.range n, z (N+j)) := by
              intro N z
              have heq : ∀ n, S z (N+n) = S z N + ∑ j ∈ Finset.range n, z (N+j) :=
                fun n => Finset.sum_range_add _ _ _
              constructor
              · rintro ⟨L,hL⟩
                refine ⟨L - S z N, ?_⟩
                rintro _ ⟨n,rfl⟩
                have := hL (Set.mem_range_self (N+n)); rw [heq] at this; linarith
              · rintro ⟨L,hL⟩
                have hf : BddBelow ((S z) '' (Finset.range N : Set ℕ)) :=
                  ((Finset.finite_toSet (Finset.range N)).image (S z)).bddBelow
                obtain ⟨l,hl⟩ := hf
                refine ⟨min l (S z N + L), ?_⟩
                rintro _ ⟨n,rfl⟩
                by_cases hn : n < N
                · exact (min_le_left _ _).trans (hl ⟨n, Finset.mem_range.2 hn, rfl⟩)
                · have h := hL (Set.mem_range_self (n-N))
                  have he := heq (n-N)
                  rw [show N+(n-N)=n by omega] at he
                  exact (min_le_right _ _).trans (by linarith)
            let M : ℕ → MeasurableSpace (ℕ → ℝ) := fun j =>
              (inferInstance : MeasurableSpace ℝ).comap (fun z : ℕ → ℝ => z j)
            have hMle : ∀ j, M j ≤ (inferInstance : MeasurableSpace (ℕ → ℝ)) := fun j => (measurable_pi_apply j).comap_le
            have hUm : MeasurableSet[limsup M atTop] U := by
              rw [limsup_eq_iInf_iSup_of_nat, MeasurableSpace.measurableSet_iInf]
              intro N
              have hev : ∀ j, Measurable[⨆ i ≥ N, M i] (fun z : ℕ → ℝ => z (N+j)) := by
                intro j
                apply measurable_iff_comap_le.2
                exact le_iSup_of_le (N+j) (le_iSup_of_le (by omega) le_rfl)
              have htm : ∀ n, Measurable[⨆ i ≥ N, M i] (fun z : ℕ → ℝ => ∑ j ∈ Finset.range n, z (N+j)) := by
                intro n; exact Finset.measurable_sum _ (fun j _ => hev j)
              have hu : U = {z | ¬ BddBelow (Set.range fun n => ∑ j ∈ Finset.range n, z (N+j))} := by
                ext z; exact not_congr (hshift N z)
              rw [hu]
              exact (measurableSet_bddBelow_range htm).compl
            have hUm' : MeasurableSet U :=
              (limsup_le_iSup.trans (iSup_le hMle)) _ hUm
            have h01 : stdNormalSeq U = 0 ∨ stdNormalSeq U = 1 :=
              measure_zero_or_one_of_measurableSet_limsup_atTop hMle hind.iIndep hUm
            let A : ℕ → Set (ℕ → ℝ) := fun n =>
              {z | S z (n+1) / Real.sqrt (n+1) < -1}
            have hAm : ∀ n, MeasurableSet (A n) := by
              intro n; exact measurableSet_lt ((hSmeas (n+1)).div_const _) measurable_const
            have hAlaw : ∀ n, stdNormalSeq (A n) = gaussianReal 0 1 (Set.Iio (-1)) := by
              intro n
              have hs : 0 < Real.sqrt ((n:ℝ)+1) := Real.sqrt_pos.2 (by positivity)
              have hl : stdNormalSeq.map (fun z => S z (n+1) / Real.sqrt ((n:ℝ)+1)) = gaussianReal 0 1 := by
                rw [show (fun z => S z (n+1) / Real.sqrt ((n:ℝ)+1)) =
                    (fun x : ℝ => x / Real.sqrt ((n:ℝ)+1)) ∘ (fun z => S z (n+1)) from rfl,
                  ← Measure.map_map (by fun_prop) (hSmeas (n+1)), hsum, gaussianReal_map_div_const]
                congr 1
                · simp
                · apply NNReal.coe_injective
                  simp only [NNReal.coe_div, NNReal.coe_mk, NNReal.coe_one, NNReal.coe_natCast]
                  rw [Real.sq_sqrt (by positivity)]
                  push_cast
                  exact div_self (by positivity)
              rw [← hl, Measure.map_apply ((hSmeas (n+1)).div_const _) measurableSet_Iio]
              rfl
            have hp : gaussianReal 0 1 (Set.Iio (-1)) ≠ 0 := by
              intro h
              have h0 := gaussianReal_absolutelyContinuous' 0 (v := 1) (by norm_num) h
              have hpos : (0:ℝ≥0∞) < volume (Set.Iio (-1:ℝ)) := isOpen_Iio.measure_pos volume ⟨-2, by norm_num⟩
              exact hpos.ne' h0
            have hUpos : gaussianReal 0 1 (Set.Iio (-1)) ≤ stdNormalSeq U := by
              calc
                gaussianReal 0 1 (Set.Iio (-1)) = limsup (fun n => ∫⁻ z, (A n).indicator (1 : (ℕ → ℝ) → ℝ≥0∞) z ∂stdNormalSeq) atTop := by
                  simp_rw [lintegral_indicator_one (hAm _), hAlaw]; simp
                _ ≤ ∫⁻ z, limsup (fun n => (A n).indicator (1 : (ℕ → ℝ) → ℝ≥0∞) z) atTop ∂stdNormalSeq :=
                  limsup_lintegral_le 1 (fun n => measurable_one.indicator (hAm n))
                    (fun n => Eventually.of_forall fun z => Set.indicator_le_self' (fun _ _ => by positivity) _)
                    (by simp [lintegral_const, hP])
                _ ≤ ∫⁻ z, U.indicator (1 : (ℕ → ℝ) → ℝ≥0∞) z ∂stdNormalSeq := by
                  apply lintegral_mono
                  intro z
                  by_cases hz : z ∈ U
                  · rw [Set.indicator_of_mem hz]
                    exact limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n =>
                      Set.indicator_le_self' (fun _ _ => by positivity) _)
                  · rw [Set.indicator_of_notMem hz]
                    have hb : BddBelow (Set.range (S z)) := by simpa [U] using hz
                    obtain ⟨L,hL⟩ := hb
                    have ht : Tendsto (fun n : ℕ => Real.sqrt ((n:ℝ)+1)) atTop atTop :=
                      Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
                    have he : ∀ᶠ n : ℕ in atTop, (A n).indicator (1 : (ℕ → ℝ) → ℝ≥0∞) z = 0 := by
                      filter_upwards [ht.eventually_gt_atTop (-L)] with n hn
                      apply Set.indicator_of_notMem
                      intro hh
                      have hnpos : 0 < Real.sqrt ((n:ℝ)+1) := Real.sqrt_pos.2 (by positivity)
                      have hh' : S z (n+1) < -Real.sqrt ((n:ℝ)+1) := by
                        have := (div_lt_iff₀ hnpos).1 hh; linarith
                      have := hL (Set.mem_range_self (n+1)); linarith
                    have heq : (fun n => (A n).indicator (1 : (ℕ → ℝ) → ℝ≥0∞) z) =ᶠ[atTop] (fun _ => 0) := he
                    have ht0 : Tendsto (fun _ : ℕ => (0:ℝ≥0∞)) atTop (𝓝 0) := tendsto_const_nhds
                    have hl : limsup (fun n => (A n).indicator (1 : (ℕ → ℝ) → ℝ≥0∞) z) atTop = 0 :=
                      (Filter.Tendsto.congr' heq.symm ht0).limsup_eq
                    exact hl.le
                _ = stdNormalSeq U := lintegral_indicator_one hUm'
            have hu1 : stdNormalSeq U = 1 := h01.resolve_left (fun h => hp (le_zero_iff.mp (h ▸ hUpos)))
            have : ∀ᵐ z ∂stdNormalSeq, z ∈ U := by
              rw [ae_iff]
              change stdNormalSeq Uᶜ = 0
              rw [measure_compl hUm' (by rw [hu1]; norm_num), measure_univ, hu1]; simp
            exact this
          have hminStd : ∀ᵐ z ∂stdNormalSeq, ∀ c : ℕ, 1 ≤ c → ∃ N, c ≤ N ∧ ∀ n, c ≤ n → zbar z N ≤ zbar z n := by
            classical
            have hId : ∀ j, IdentDistrib (fun z : ℕ → ℝ => z j) id stdNormalSeq (gaussianReal 0 1) := by
              intro j
              exact ⟨(measurable_pi_apply j).aemeasurable, measurable_id.aemeasurable, by simpa using hlaw1 j⟩
            have hLL := strong_law_ae_real (fun (j : ℕ) (z : ℕ → ℝ) => z j)
              ((hId 0).integrable_iff.mpr ((memLp_id_gaussianReal 1).integrable le_rfl))
              (fun i j hij => hind.indepFun hij)
              (fun i => (hId i).trans (hId 0).symm)
            rw [(hId 0).integral_eq] at hLL
            simp only [id_eq, integral_id_gaussianReal] at hLL
            filter_upwards [hunbound, hLL] with z hu hl
            intro c hc
            have hneg : ∃ n, c ≤ n ∧ zbar z n < 0 := by
              by_contra h
              push Not at h
              have he : ∀ᶠ n : ℕ in atTop, (0:ℝ) ≤ ∑ j ∈ Finset.range n, z j := by
                refine eventually_atTop.2 ⟨c, fun n hn => ?_⟩
                have hnpos : (0:ℝ) < n := by exact_mod_cast (hc.trans hn)
                have hh := (le_div_iff₀ hnpos).mp (h n hn)
                simpa using hh
              exact hu (isBoundedUnder_of_eventually_ge he).bddBelow_range
            obtain ⟨n, hn, hneg⟩ := hneg
            have he : ∀ᶠ j : ℕ in atTop, zbar z n < zbar z j := hl.eventually (lt_mem_nhds hneg)
            obtain ⟨M,hM⟩ := eventually_atTop.1 he
            let K := max M n
            have hne : (Finset.Icc c K).Nonempty := ⟨n, Finset.mem_Icc.2 ⟨hn, le_max_right _ _⟩⟩
            obtain ⟨N,hN,hmin⟩ := Finset.exists_min_image (Finset.Icc c K) (zbar z) hne
            refine ⟨N, (Finset.mem_Icc.1 hN).1, fun j hj => ?_⟩
            by_cases hjK : j ≤ K
            · exact hmin j (Finset.mem_Icc.2 ⟨hj,hjK⟩)
            · have h1 : zbar z N ≤ zbar z n := hmin n (Finset.mem_Icc.2 ⟨hn,le_max_right _ _⟩)
              exact h1.trans (hM j (by dsimp [K] at hjK; omega)).le
          have hdet : ∀ (k a c N : ℕ) (x : ℕ → ℕ → ℝ) (s : ℕ → ℕ → ℕ) (T : ℕ → ℕ) (b : ℝ),
            0 < k → c ≤ N →
            (∀ i < k, a ≤ s 0 i ∧ s 0 i ≤ c) →
            (∀ m, s (m+1) = Function.update (s m) (leader k x (s m)) (s m (leader k x (s m)) + 1)) →
            (∀ n, a ≤ n → b < runMean x 0 n) →
            (∀ n, c ≤ n → runMean x 0 N ≤ runMean x 0 n) →
            (∀ i < k, c ≤ T i) →
            (∀ i < k, i ≠ 0 → runMean x i (T i) < b) →
            ∀ m, N + ∑ i ∈ Finset.range k, T i < ∑ i ∈ Finset.range k, s m i → leader k x (s m) = 0 := by
            classical
            intro k a c N x s T b hk hc hinit hstep hbest hmin hT hcross
            have hlead : ∀ t : ℕ → ℕ, leader k x t < k ∧
                ∀ i < k, runMean x i (t i) ≤ runMean x (leader k x t) (t (leader k x t)) := by
              intro t
              unfold leader
              rw [dif_pos hk]
              exact Nat.find_spec (exists_leader k hk x t)
            have hzero : ∀ t : ℕ → ℕ, (∀ i < k, runMean x i (t i) ≤ runMean x 0 (t 0)) → leader k x t = 0 := by
              intro t ht
              unfold leader
              rw [dif_pos hk]
              exact Nat.eq_zero_of_le_zero (Nat.find_min' (exists_leader k hk x t) ⟨hk, ht⟩)
            have hinv : ∀ m,
                (∀ i < k, a ≤ s m i) ∧
                (∀ i < k, i ≠ 0 → s m i ≤ T i) ∧
                (N < s m 0 → ∀ i < k, i ≠ 0 → runMean x i (s m i) ≤ runMean x 0 N) := by
              intro m
              induction m with
              | zero =>
                refine ⟨fun i hi => (hinit i hi).1, fun i hi hne => (hinit i hi).2.trans (hT i hi), ?_⟩
                intro h; have := (hinit 0 hk).2; omega
              | succ m ih =>
                have hL := hlead (s m)
                have hlarge : N < s m 0 → leader k x (s m) = 0 := by
                  intro h
                  apply hzero
                  intro i hi
                  by_cases heq : i = 0
                  · subst i; rfl
                  · exact (ih.2.2 h i hi heq).trans (hmin _ (by omega))
                rw [hstep]
                refine ⟨?_, ?_, ?_⟩
                · intro i hi
                  by_cases heq : i = leader k x (s m)
                  · simp only [heq, Function.update_self]; exact (ih.1 _ hL.1).trans (Nat.le_succ _)
                  · rw [Function.update_of_ne heq]; exact ih.1 i hi
                · intro i hi hne
                  by_cases heq : i = leader k x (s m)
                  · simp only [heq, Function.update_self]
                    have hle := ih.2.1 i hi hne
                    have hlt : s m i < T i := by
                      by_contra hn
                      have he : s m i = T i := by omega
                      have h1 := hL.2 0 hk
                      rw [← heq, he] at h1
                      have h2 := hcross i hi hne
                      have h3 := hbest (s m 0) (ih.1 0 hk)
                      linarith
                    simpa [← heq] using Nat.succ_le_of_lt hlt
                  · rw [Function.update_of_ne heq]; exact ih.2.1 i hi hne
                · intro h i hi hne
                  by_cases hL0 : leader k x (s m) = 0
                  · rw [hL0, Function.update_of_ne hne]
                    have hs0 : Function.update (s m) (leader k x (s m))
                        (s m (leader k x (s m)) + 1) 0 = s m 0 + 1 := by simp [hL0]
                    rw [hs0] at h
                    rcases (show N ≤ s m 0 by omega).eq_or_lt with he | he
                    · have h1 := hL.2 i hi
                      rw [hL0, ← he] at h1
                      exact h1
                    · exact ih.2.2 he i hi hne
                  · have hs0 : Function.update (s m) (leader k x (s m))
                        (s m (leader k x (s m)) + 1) 0 = s m 0 := by
                      rw [Function.update_of_ne (Ne.symm hL0)]
                    rw [hs0] at h
                    exact False.elim (hL0 (hlarge h))
            intro m htot
            by_contra hn
            have hN : s m 0 ≤ N := by
              by_contra h
              have hh : N < s m 0 := by omega
              have hz : leader k x (s m) = 0 := by
                apply hzero
                intro i hi
                by_cases he : i = 0
                · subst i; rfl
                · exact ((hinv m).2.2 hh i hi he).trans (hmin _ (by omega))
              exact hn hz
            have hsum : ∑ i ∈ Finset.range k, s m i ≤ N + ∑ i ∈ Finset.range k, T i := by
              calc
                (∑ i ∈ Finset.range k, s m i) ≤ ∑ i ∈ Finset.range k, ((if i = 0 then N else 0) + T i) := by
                  apply Finset.sum_le_sum
                  intro i hi
                  by_cases he : i = 0
                  · subst i; simpa using hN.trans (Nat.le_add_right N (T 0))
                  · simpa [he] using (hinv m).2.1 i (Finset.mem_range.mp hi) he
                _ = _ := by rw [Finset.sum_add_distrib]; simp [hk.ne']
            omega
          refine ⟨?_, ?_⟩
          · set f : ℝ → ℝ≥0∞ := fun t => Cn0 ((γ - t) / σbar) (groupLevel n0 G 1) with hf
            have hcont : ContinuousOn f (Set.Ico 0 γ) := by
              intro t ht
              have hpos : 0 < (γ - t) / σbar := div_pos (by linarith [ht.2]) hσbar
              refine ContinuousAt.continuousWithinAt ?_
              exact ContinuousAt.comp (f := fun t : ℝ => (γ - t) / σbar)
                (g := fun x => Cn0 x (groupLevel n0 G 1)) (hcontC _ hpos _ hn1)
                (by fun_prop)
            have hbig : ∃ b ∈ Set.Ioo 0 γ, ENNReal.ofReal (n0 + ng) ≤ f b := by
              obtain ⟨x, hx, hRx⟩ := hdiv _ hn1 _ ENNReal.ofReal_lt_top
              set x' := min x (γ / (2 * σbar)) with hx'
              have hx'pos : 0 < x' := lt_min hx (by positivity)
              have hx'le : x' ≤ γ / (2 * σbar) := min_le_right _ _
              have hσx : σbar * x' ≤ γ / 2 := by
                rw [le_div_iff₀ (by positivity)] at hx'le
                nlinarith
              refine ⟨γ - σbar * x', ⟨by nlinarith, by nlinarith⟩, ?_⟩
              have : (γ - (γ - σbar * x')) / σbar = x' := by field_simp; ring
              simp only [hf, this]
              exact hRx.trans (hmono _ _ (min_le_left _ _) _)
            obtain ⟨b, hb, hfb⟩ := hbig
            have hf0 : f 0 < ENNReal.ofReal (n0 + ng) := by simpa [hf] using hng
            obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc hb.1.le
              (hcont.mono (Set.Icc_subset_Ico_right hb.2)) ⟨hf0.le, hfb⟩
            refine ⟨c, ⟨?_, lt_of_le_of_lt hc.2 hb.2⟩, hfc⟩
            rcases hc.1.lt_or_eq with h | h
            · exact h
            · subst h; exact absurd hfc hf0.ne
          · intro γ0 hγ0 hC
            have hcastΔ : ((groupDenom G : ℕ) : ℝ) = (2:ℝ) ^ G - 1 := by
              unfold groupDenom
              rw [Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow]; norm_num
            have hGpos : (0:ℝ) < G := by have : (2:ℝ) ≤ G := by exact_mod_cast hG
                                         linarith
            have hΔpos : (1:ℝ) ≤ (2:ℝ) ^ G - 1 := by
              have : (2:ℝ) ≤ 2 ^ G := by
                calc (2:ℝ) = 2 ^ 1 := by norm_num
                  _ ≤ 2 ^ G := pow_le_pow_right₀ (by norm_num) (by omega)
              linarith
            have hlevel_anti : ∀ r s : ℕ, r ≤ s → groupLevel n0 G s ≤ groupLevel n0 G r := by
              intro r s hrs
              unfold groupLevel
              refine Nat.floor_le_floor ?_
              rw [hcastΔ]
              refine div_le_div_of_nonneg_left (by nlinarith) (by positivity) ?_
              exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hGpos.le
            have hnG : 1 ≤ groupLevel n0 G G := by
              unfold groupLevel
              rw [Nat.one_le_floor_iff, hcastΔ, le_div_iff₀ (by positivity), one_mul]
              have h2 : (2:ℝ) ^ G = 2 * 2 ^ (G - 1) := by
                rw [← pow_succ']; congr 1; omega
              have h3 : (1:ℝ) ≤ 2 ^ (G - 1) := one_le_pow₀ (by norm_num)
              have hn0' : (G:ℝ) ≤ n0 := hn0
              nlinarith
            classical
            let Z : ℕ → ℕ → Ω → ℝ := fun i j ω =>
              (X i (nsd + j) ω - μ i) / Real.sqrt (v i)
            have hspos : ∀ i, 0 < Real.sqrt (v i) := fun i =>
              Real.sqrt_pos.2 (by exact_mod_cast hv i)
            have hZm : ∀ i j, Measurable (Z i j) := by
              intro i j; exact ((hX.meas i _).sub_const _).div_const _
            have hZlaw : ∀ i j, P.map (Z i j) = gaussianReal 0 1 := by
              intro i j
              have h1 : P.map (fun ω => X i (nsd+j) ω - μ i) = gaussianReal 0 (v i) := by
                rw [show (fun ω => X i (nsd+j) ω - μ i) = (fun x : ℝ => x - μ i) ∘ X i (nsd+j) from rfl,
                  ← Measure.map_map (by fun_prop) (hX.meas i _), hX.law]
                simpa using gaussianReal_map_sub_const (μ := μ i) (v := v i) (μ i)
              rw [show Z i j = (fun x : ℝ => x / Real.sqrt (v i)) ∘
                  (fun ω => X i (nsd+j) ω - μ i) from rfl,
                ← Measure.map_map (by fun_prop) ((hX.meas i _).sub_const _), h1, gaussianReal_map_div_const]
              congr 1
              · simp
              · apply NNReal.coe_injective
                simp only [NNReal.coe_div, NNReal.coe_mk, NNReal.coe_one]
                rw [Real.sq_sqrt (v i).coe_nonneg, div_self (ne_of_gt (by exact_mod_cast hv i))]
            have hZi : iIndepFun (fun p : ℕ × ℕ => Z p.1 p.2) P := by
              have h := hX.indep.precomp (g := fun p : ℕ × ℕ => (p.1, nsd + p.2)) (by
                intro p q h
                have h1 := congrArg (fun p : ℕ × ℕ => p.1) h
                have h2 := congrArg (fun p : ℕ × ℕ => p.2) h
                exact Prod.ext h1 (Nat.add_left_cancel h2))
              exact h.comp (fun p x => (x - μ p.1) / Real.sqrt (v p.1)) (by intro p; fun_prop)
            have hZrowm : ∀ i, Measurable (fun ω j => Z i j ω) := by
              intro i; exact measurable_pi_lambda _ (hZm i)
            have hZrowlaw : ∀ i, P.map (fun ω j => Z i j ω) = stdNormalSeq := by
              intro i
              have h := hZi.precomp (g := fun j : ℕ => (i,j)) (by intro a b h; simpa using h)
              rw [h.map_fun_eq_infinitePi_map (hZm i)]
              simp only [hZlaw, stdNormalSeq]
            have hZrowslaw : P.map (fun ω i j => Z i j ω) =
                Measure.infinitePi (fun _ : ℕ => stdNormalSeq) := by
              have h := hZi.map_fun_eq_infinitePi_map (fun (p : ℕ × ℕ) => hZm p.1 p.2)
              simp only [hZlaw] at h
              have hh := congrArg (Measure.map (MeasurableEquiv.curry ℕ ℕ ℝ)) h
              rw [Measure.map_map (by fun_prop) (by fun_prop)] at hh
              exact hh.trans (Measure.infinitePi_map_curry (fun _ _ : ℕ => gaussianReal 0 1))
            have hZrows : iIndepFun (fun i ω j => Z i j ω) P := by
              rw [iIndepFun_iff_map_fun_eq_infinitePi_map hZrowm, hZrowslaw]
              simp only [hZrowlaw]
            have hZmean : ∀ i n ω, 1 ≤ n →
                runMean (freshTail nsd (fun i j => X i j ω)) i n =
                  μ i + Real.sqrt (v i) * zbar (fun j => Z i j ω) n := by
              intro i n ω hn
              have hn' : (n : ℝ) ≠ 0 := by positivity
              dsimp [runMean, freshTail, zbar, Z]
              rw [← Finset.sum_div, Finset.sum_sub_distrib]
              simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              field_simp [ne_of_gt (hspos i), hn']
              <;> ring
            have hLLN : ∀ x : ℝ, 0 < x → ∀ m : ℕ, 1 ≤ m →
                ∀ᵐ ω ∂P, Tendsto (fun k : ℕ =>
                  (∑ i ∈ Finset.range k, (((crossTime x m (fun j => Z i j ω) : ℕ∞) : ℝ≥0∞)).toReal) / k)
                  atTop (𝓝 (Cn0 x m).toReal) ∧
                  (∀ i, crossTime x m (fun j => Z i j ω) ≠ ⊤) := by
              intro x hx m hm
              let F : (ℕ → ℝ) → ℝ := fun z => (((crossTime x m z : ℕ∞) : ℝ≥0∞)).toReal
              have hFm : Measurable F := (hctm x m).ennreal_toReal
              have hFi : Integrable F stdNormalSeq := integrable_toReal_of_lintegral_ne_top
                (hctm x m).aemeasurable (hfin x hx m hm).ne
              have hFint : ∫ z, F z ∂stdNormalSeq = (Cn0 x m).toReal := integral_toReal
                (hctm x m).aemeasurable (ae_lt_top (hctm x m) (hfin x hx m hm).ne)
              have hId : ∀ i, IdentDistrib (fun ω => F (fun j => Z i j ω)) F P stdNormalSeq := by
                intro i
                apply IdentDistrib.comp (u := F) _ hFm
                exact ⟨(hZrowm i).aemeasurable, measurable_id.aemeasurable, by simpa using hZrowlaw i⟩
              have hl := strong_law_ae_real (fun i ω => F (fun j => Z i j ω))
                ((hId 0).integrable_iff.mpr hFi)
                (fun i j hij => (hZrows.indepFun hij).comp hFm hFm)
                (fun i => (hId i).trans (hId 0).symm)
              rw [(hId 0).integral_eq, hFint] at hl
              have hf : ∀ᵐ ω ∂P, ∀ i, crossTime x m (fun j => Z i j ω) ≠ ⊤ := by
                rw [ae_all_iff]
                intro i
                have ha := ae_lt_top (hctm x m) (hfin x hx m hm).ne
                rw [← hZrowlaw i] at ha
                have hb := ae_of_ae_map (hZrowm i).aemeasurable ha
                filter_upwards [hb] with ω hω
                intro h; rw [h] at hω; simp at hω
              filter_upwards [hl, hf] with ω h1 h2 using ⟨h1, h2⟩
            have hFatou : ∀ (E : Set Ω) (S : ℕ → Set Ω),
                (∀ᵐ ω ∂P, ω ∈ E → ∀ᶠ k : ℕ in atTop, ω ∈ S k) →
                P E ≤ liminf (fun k => P (S k)) atTop := by
              intro E S h
              classical
              let M : ℕ → Set Ω := fun k => toMeasurable P (S k)
              let L : Set Ω := ⋃ N : ℕ, ⋂ k ≥ N, M k
              have hLm : MeasurableSet L := MeasurableSet.iUnion fun N =>
                MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => measurableSet_toMeasurable P (S k)
              have hEL : P E ≤ P L := by
                apply measure_mono_ae
                filter_upwards [h] with ω hω
                intro hE
                obtain ⟨N,hN⟩ := eventually_atTop.1 (hω hE)
                exact Set.mem_iUnion.2 ⟨N, Set.mem_iInter.2 fun k => Set.mem_iInter.2 fun hk =>
                  subset_toMeasurable P (S k) (hN k hk)⟩
              calc
                P E ≤ P L := hEL
                _ = ∫⁻ ω, L.indicator (1 : Ω → ℝ≥0∞) ω ∂P := (lintegral_indicator_one hLm).symm
                _ ≤ ∫⁻ ω, liminf (fun k => (M k).indicator (1 : Ω → ℝ≥0∞) ω) atTop ∂P := by
                  apply lintegral_mono
                  intro ω
                  by_cases hω : ω ∈ L
                  · rw [Set.indicator_of_mem hω]
                    obtain ⟨N,hN⟩ := Set.mem_iUnion.1 hω
                    have heq : (fun k => (M k).indicator (1 : Ω → ℝ≥0∞) ω) =ᶠ[atTop] (fun _ => 1) := by
                      refine eventually_atTop.2 ⟨N, fun k hk => ?_⟩
                      exact Set.indicator_of_mem (Set.mem_iInter.1 (Set.mem_iInter.1 hN k) hk) _
                    have ht1 : Tendsto (fun _ : ℕ => (1:ℝ≥0∞)) atTop (𝓝 1) := tendsto_const_nhds
                    exact (Filter.Tendsto.congr' heq.symm ht1).liminf_eq.ge
                  · rw [Set.indicator_of_notMem hω]; exact zero_le
                _ ≤ liminf (fun k => ∫⁻ ω, (M k).indicator (1 : Ω → ℝ≥0∞) ω ∂P) atTop :=
                  lintegral_liminf_le (fun k => measurable_one.indicator (measurableSet_toMeasurable P (S k)))
                _ = liminf (fun k => P (S k)) atTop := by
                  dsimp [M]
                  simp_rw [lintegral_indicator_one (measurableSet_toMeasurable P (S _)), measure_toMeasurable]
            have hbudget : ∀ (T : ℕ → ℕ) (nsd N : ℕ) (R d : ℝ),
                Tendsto (fun k : ℕ => (∑ i ∈ Finset.range k, (T i : ℝ)) / k) atTop (𝓝 d) →
                d < R → ∀ᶠ k : ℕ in atTop, N + ∑ i ∈ Finset.range k, T i < ⌊((nsd:ℝ)+R)*k⌋₊ - nsd*k := by
              intro T nsd N R d hlim hgap
              have hzero : Tendsto (fun k : ℕ => ((N:ℝ)+1) / k) atTop (𝓝 0) :=
                tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
              have ht : Tendsto (fun k : ℕ => (∑ i ∈ Finset.range k, (T i : ℝ)) / k + ((N:ℝ)+1)/k)
                  atTop (𝓝 d) := by simpa using hlim.add hzero
              filter_upwards [ht.eventually (gt_mem_nhds hgap), eventually_ge_atTop 1] with k hk hk1
              have hkpos : (0:ℝ) < k := by exact_mod_cast hk1
              rw [← add_div, div_lt_iff₀ hkpos] at hk
              have hfloor := Nat.sub_one_lt_floor (((nsd:ℝ)+R)*k)
              have hnat : nsd*k+(N+∑ i ∈ Finset.range k, T i) < ⌊((nsd:ℝ)+R)*k⌋₊ := by
                apply Nat.cast_lt (α := ℝ) |>.mp
                push_cast
                nlinarith
              omega
            have hminBest : ∀ᵐ ω ∂P, ∃ N, groupLevel n0 G 1 ≤ N ∧ ∀ n,
                groupLevel n0 G 1 ≤ n →
                  runMean (freshTail nsd (fun i j => X i j ω)) 0 N ≤
                  runMean (freshTail nsd (fun i j => X i j ω)) 0 n := by
              have hh := hminStd
              rw [← hZrowlaw 0] at hh
              have ha := ae_of_ae_map (hZrowm 0).aemeasurable hh
              filter_upwards [ha] with ω hω
              obtain ⟨N,hN,hNm⟩ := hω (groupLevel n0 G 1) hn1
              refine ⟨N,hN,fun n hn => ?_⟩
              rw [hZmean 0 N ω (hn1.trans hN), hZmean 0 n ω (hn1.trans hn)]
              exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hNm n hn) (hspos 0).le)
            have hct_spec : ∀ (x : ℝ) (m : ℕ) (z : ℕ → ℝ), crossTime x m z ≠ ⊤ →
                m ≤ (crossTime x m z).toNat ∧ zbar z (crossTime x m z).toNat < x := by
              intro x m z hfin
              let T := (crossTime x m z).toNat
              have heq : (T : ℕ∞) = crossTime x m z := ENat.coe_toNat hfin
              have hlt : crossTime x m z < ((T+1 : ℕ) : ℕ∞) := by
                rw [← heq]; exact_mod_cast Nat.lt_succ_self T
              unfold crossTime at hlt
              obtain ⟨n,hn⟩ := iInf_lt_iff.mp hlt
              obtain ⟨hp,hn'⟩ := iInf_lt_iff.mp hn
              have hle : (T:ℕ∞) ≤ (n:ℕ∞) := heq ▸ iInf₂_le n hp
              have hne : n = T := by
                have := ENat.natCast_le_natCast.mp hle
                have := ENat.natCast_lt_natCast.mp hn'
                omega
              subst n; exact hp
            have hinit : ∀ k (x : ℕ → ℕ → ℝ) i,
                groupLevel n0 G G ≤ initialSizes k nsd G n0 x i ∧
                  initialSizes k nsd G n0 x i ≤ groupLevel n0 G 1 := by
              intro k x i
              have hsg : 1 ≤ seedGroup k nsd G x i ∧ seedGroup k nsd G x i ≤ G := by
                unfold seedGroup
                have hh := Finset.card_le_card (Finset.filter_subset (s := Finset.Icc 1 (G-1))
                  (p := fun r => groupCutoff k G r ≤ seedRank k nsd x i))
                simp only [Nat.card_Icc] at hh
                omega
              exact ⟨hlevel_anti _ _ hsg.2, hlevel_anti _ _ hsg.1⟩
            have htotal : ∀ k, 0 < k → ∀ (x : ℕ → ℕ → ℝ) m,
                (∑ i ∈ Finset.range k, plusSizes k nsd G n0 x m i) =
                (∑ i ∈ Finset.range k, initialSizes k nsd G n0 x i) + m := by
              intro k hk x m
              induction m with
              | zero => simp [plusSizes]
              | succ m ih =>
                have hL : leader k (freshTail nsd x) (plusSizes k nsd G n0 x m) < k := by
                  unfold leader
                  rw [dif_pos hk]
                  exact (Nat.find_spec (exists_leader k hk (freshTail nsd x) (plusSizes k nsd G n0 x m))).1
                rw [plusSizes, Finset.sum_update_of_mem (Finset.mem_range.2 hL)]
                have hs := Finset.sum_erase_add (Finset.range k) (fun i => plusSizes k nsd G n0 x m i)
                  (Finset.mem_range.2 hL)
                simp only [Finset.sdiff_singleton_eq_erase]
                omega
            let x0 : ℝ := (γ-γ0)/σbar
            let q : ℕ → ℝ := fun j => x0 + 1/((j:ℝ)+1)
            have hx0 : 0 < x0 := div_pos (sub_pos.2 hγ0.2) hσbar
            have hq : ∀ j, 0 < q j := by intro j; dsimp [q]; positivity
            have hAllLLN : ∀ᵐ ω ∂P, ∀ j, Tendsto (fun k : ℕ =>
                  (∑ i ∈ Finset.range k, (((crossTime (q j) (groupLevel n0 G 1) (fun l => Z i l ω) : ℕ∞) : ℝ≥0∞)).toReal) / k)
                  atTop (𝓝 (Cn0 (q j) (groupLevel n0 G 1)).toReal) ∧
                  (∀ i, crossTime (q j) (groupLevel n0 G 1) (fun l => Z i l ω) ≠ ⊤) :=
              ae_all_iff.2 (fun j => hLLN (q j) (hq j) _ hn1)
            have hvarS : ∀ i, Real.sqrt (v i) ≤ σbar := by
              intro i
              exact (Real.sqrt_le_left hσbar.le).2 (hvar i)
            have haecorrect : ∀ᵐ ω ∂P,
                AboveFrom (runMean (freshTail nsd (fun i j => X i j ω)) 0) (groupLevel n0 G G) (μ 0 - γ0) →
                ∀ᶠ k : ℕ in atTop, plusSelect k nsd G n0 ⌊((nsd:ℝ)+n0+ng)*k⌋₊ (fun i j => X i j ω) = 0 := by
              filter_upwards [hminBest, hAllLLN] with ω hminω hLLω
              intro hE
              obtain ⟨N,hN,hNmin⟩ := hminω
              have hsmall : Tendsto (fun j : ℕ => σbar * (1/((j:ℝ)+1))) atTop (𝓝 0) := by
                simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul σbar
              obtain ⟨j,hj⟩ := (hsmall.eventually (gt_mem_nhds (sub_pos.2 hE.2))).exists
              let b : ℝ := μ 0 - γ0 + σbar * (1/((j:ℝ)+1))
              have hbest : ∀ n, groupLevel n0 G G ≤ n →
                  b < runMean (freshTail nsd (fun i j => X i j ω)) 0 n := by
                intro n hn
                have hh := ciInf_le hE.1 (n-groupLevel n0 G G)
                rw [show groupLevel n0 G G + (n-groupLevel n0 G G) = n by omega] at hh
                dsimp [b]; linarith
              let T : ℕ → ℕ := fun i => (crossTime (q j) (groupLevel n0 G 1) (fun l => Z i l ω)).toNat
              have hTspec : ∀ i, groupLevel n0 G 1 ≤ T i ∧ zbar (fun l => Z i l ω) (T i) < q j :=
                fun i => hct_spec _ _ _ ((hLLω j).2 i)
              have hTreal : ∀ i, (((crossTime (q j) (groupLevel n0 G 1) (fun l => Z i l ω) : ℕ∞) : ℝ≥0∞)).toReal = (T i:ℝ) := by
                intro i
                have heq : (T i:ℕ∞) = crossTime (q j) (groupLevel n0 G 1) (fun l => Z i l ω) :=
                  ENat.coe_toNat ((hLLω j).2 i)
                rw [← heq, ENat.toENNReal_coe, ENNReal.toReal_natCast]
              have hTlim : Tendsto (fun k : ℕ => (∑ i ∈ Finset.range k, (T i:ℝ))/k) atTop
                  (𝓝 (Cn0 (q j) (groupLevel n0 G 1)).toReal) := by
                simpa only [hTreal] using (hLLω j).1
              have hCstrict : (Cn0 (q j) (groupLevel n0 G 1)).toReal < n0+ng := by
                apply ENNReal.toReal_lt_of_lt_ofReal
                rw [← hC]
                exact hstrict x0 (q j) hx0 (by dsimp [q]; linarith [show 0 < 1/((j:ℝ)+1) by positivity]) _ hn1
              have hB := hbudget T nsd N (n0+ng) _ hTlim hCstrict
              filter_upwards [hB, eventually_ge_atTop (groupDenom G), eventually_ge_atTop 1] with k hBk hkG hk1
              have hkpos : 0 < k := by omega
              let obs : ℕ → ℕ → ℝ := fun i l => X i l ω
              let m := ⌊((nsd:ℝ)+n0+ng)*k⌋₊ - nsd*k - ∑ i ∈ Finset.range k, initialSizes k nsd G n0 obs i
              have hcost : N + ∑ i ∈ Finset.range k, T i < ∑ i ∈ Finset.range k, plusSizes k nsd G n0 obs m i := by
                rw [htotal k hkpos obs m]
                have hB' : N + ∑ i ∈ Finset.range k, T i < ⌊((nsd:ℝ)+n0+ng)*k⌋₊ - nsd*k := by
                  simpa only [add_assoc] using hBk
                dsimp [m]
                omega
              have hcross : ∀ i < k, i ≠ 0 → runMean (freshTail nsd obs) i (T i) < b := by
                intro i hi hne
                rw [hZmean i (T i) ω (hn1.trans (hTspec i).1)]
                have hi1 : 1 ≤ i := by omega
                have hh : Real.sqrt (v i) * zbar (fun l => Z i l ω) (T i) < σbar * q j :=
                  (mul_lt_mul_of_pos_left (hTspec i).2 (hspos i)).trans_le
                    (mul_le_mul_of_nonneg_right (hvarS i) (hq j).le)
                have hxid : σbar * q j = γ-γ0 + σbar * (1/((j:ℝ)+1)) := by
                  dsimp [q,x0]; field_simp <;> ring
                rw [hxid] at hh
                have hμ := hgap i hi1
                dsimp [b]; linarith
              have hsel : leader k (freshTail nsd obs) (plusSizes k nsd G n0 obs m) = 0 :=
                hdet k (groupLevel n0 G G) (groupLevel n0 G 1) N (freshTail nsd obs)
                  (plusSizes k nsd G n0 obs) T b hkpos hN
                  (fun i hi => hinit k obs i) (fun t => rfl) hbest hNmin
                  (fun i hi => (hTspec i).1) hcross m hcost
              simpa only [plusSelect, if_pos hkG] using hsel
            exact hFatou _ _ haecorrect
