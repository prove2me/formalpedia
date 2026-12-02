-- Prove2me | solution 1 for LefebvreVariations.liuzhang_brw_offspring_to_progeny
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-01T17:45:39.813048+00:00
-- url     : https://prove2.me/submissions/de4c1448-95a6-46d3-9847-4be1d853d754

import Mathlib

open MeasureTheory ProbabilityTheory

section BRWProgenyHelpers

private noncomputable def pgfENN (p : PMF ℕ) (s : ENNReal) : ENNReal := ∑' k : ℕ, p k * s ^ k
private noncomputable def pgfReal (p : PMF ℕ) (s : ℝ) : ℝ := ∑' k : ℕ, (p k).toReal * s ^ k
private lemma pmf_ne_top (p : PMF ℕ) (k : ℕ) : p k ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.le_tsum k).trans p.tsum_coe.le)
private lemma pmf_summable (p : PMF ℕ) : Summable (fun k : ℕ => (p k).toReal) :=
  ENNReal.summable_toReal (by rw [p.tsum_coe]; exact ENNReal.one_ne_top)
private lemma pmf_tsum_toReal (p : PMF ℕ) : ∑' k : ℕ, (p k).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq (pmf_ne_top p), p.tsum_coe, ENNReal.toReal_one]

@[instance_reducible]
private def mOf {Ω : Type*} (ξ : ℕ → ℕ → Ω → ℕ) (ni : ℕ × ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (ξ ni.1 ni.2) inferInstance
@[instance_reducible]
private def mGen {Ω : Type*} (ξ : ℕ → ℕ → Ω → ℕ) (n : ℕ) : MeasurableSpace Ω :=
  ⨆ ni ∈ {ni : ℕ × ℕ | ni.1 < n}, mOf ξ ni
@[instance_reducible]
private def mRow {Ω : Type*} (ξ : ℕ → ℕ → Ω → ℕ) (n m : ℕ) : MeasurableSpace Ω :=
  ⨆ ni ∈ {ni : ℕ × ℕ | ni.1 = n ∧ ni.2 < m}, mOf ξ ni

private lemma mOf_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {ξ : ℕ → ℕ → Ω → ℕ}
    (hξ : ∀ n i, Measurable (ξ n i)) (ni : ℕ × ℕ) : mOf ξ ni ≤ mΩ := (hξ ni.1 ni.2).comap_le
private lemma mRow_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {ξ : ℕ → ℕ → Ω → ℕ}
    (hξ : ∀ n i, Measurable (ξ n i)) (n m : ℕ) : mRow ξ n m ≤ mΩ := iSup₂_le fun p _ => mOf_le hξ p
private lemma mGen_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {ξ : ℕ → ℕ → Ω → ℕ}
    (hξ : ∀ n i, Measurable (ξ n i)) (n : ℕ) : mGen ξ n ≤ mΩ := iSup₂_le fun p _ => mOf_le hξ p
private lemma mset_mem {Ω : Type*} {ξ : ℕ → ℕ → Ω → ℕ} {S : Set (ℕ × ℕ)} {ni : ℕ × ℕ}
    (hni : ni ∈ S) (A : Set ℕ) : MeasurableSet[⨆ p ∈ S, mOf ξ p] (ξ ni.1 ni.2 ⁻¹' A) :=
  (le_biSup (fun p => mOf ξ p) hni) _ ⟨A, MeasurableSpace.measurableSet_top, rfl⟩

private lemma mset_sum {Ω : Type*} (ξ : ℕ → ℕ → Ω → ℕ) (n m a : ℕ) :
    MeasurableSet[mRow ξ n m] {ω | (∑ i ∈ Finset.range m, ξ n i ω) = a} := by
  induction m generalizing a with
  | zero =>
    by_cases ha : 0 = a
    · subst ha; simp
    · have h0 : {ω : Ω | (∑ i ∈ Finset.range 0, ξ n i ω) = a} = ∅ := by ext ω; simp [ha]
      rw [h0]; exact @MeasurableSet.empty _ (mRow ξ n 0)
  | succ m ih =>
    have hset : {ω : Ω | (∑ i ∈ Finset.range (m + 1), ξ n i ω) = a} =
        ⋃ b : ℕ, ({ω | (∑ i ∈ Finset.range m, ξ n i ω) = b} ∩ {ω | b + ξ n m ω = a}) := by
      ext ω; simp [Finset.sum_range_succ]
    rw [hset]
    refine @MeasurableSet.iUnion _ _ (mRow ξ n (m + 1)) _ _ fun b => ?_
    have hle : mRow ξ n m ≤ mRow ξ n (m + 1) := biSup_mono fun p hp => ⟨hp.1, Nat.lt_succ_of_lt hp.2⟩
    have hmem : (n, m) ∈ {ni : ℕ × ℕ | ni.1 = n ∧ ni.2 < m + 1} := ⟨rfl, Nat.lt_succ_self m⟩
    exact @MeasurableSet.inter _ (mRow ξ n (m + 1)) _ _ (hle _ (ih b))
      (mset_mem (S := {ni : ℕ × ℕ | ni.1 = n ∧ ni.2 < m + 1}) hmem {c : ℕ | b + c = a})

private lemma mset_Z {Ω : Type*} (ξ : ℕ → ℕ → Ω → ℕ) (Z : ℕ → Ω → ℕ) (hZ0 : ∀ ω, Z 0 ω = 1)
    (hZ : ∀ n ω, Z (n + 1) ω = ∑ i ∈ Finset.range (Z n ω), ξ n i ω) (n k : ℕ) :
    MeasurableSet[mGen ξ n] {ω | Z n ω = k} := by
  induction n generalizing k with
  | zero =>
    by_cases hk : 1 = k
    · subst hk; rw [show {ω : Ω | Z 0 ω = 1} = Set.univ by ext ω; simp [hZ0]]; exact @MeasurableSet.univ _ (mGen ξ 0)
    · rw [show {ω : Ω | Z 0 ω = k} = ∅ by ext ω; simp [hZ0, hk]]; exact @MeasurableSet.empty _ (mGen ξ 0)
  | succ n ih =>
    have hset : {ω : Ω | Z (n + 1) ω = k} = ⋃ m : ℕ, ({ω | Z n ω = m} ∩ {ω | (∑ i ∈ Finset.range m, ξ n i ω) = k}) := by
      ext ω; simp only [Set.mem_iUnion, Set.mem_inter_iff, hZ]
      exact ⟨fun h => ⟨Z n ω, rfl, h⟩, fun ⟨m, hm, hk⟩ => by change Z n ω = m at hm; change _ = k at hk; show _ = k; rwa [hm]⟩
    rw [hset]
    refine @MeasurableSet.iUnion _ _ (mGen ξ (n + 1)) _ _ fun m => ?_
    have hle1 : mGen ξ n ≤ mGen ξ (n + 1) := biSup_mono fun p hp => Nat.lt_succ_of_lt hp
    have hle2 : mRow ξ n m ≤ mGen ξ (n + 1) := biSup_mono fun p hp => hp.1 ▸ Nat.lt_succ_self n
    exact @MeasurableSet.inter _ (mGen ξ (n + 1)) _ _ (hle1 _ (ih m)) (hle2 _ (mset_sum ξ n m k))

private lemma mset_W {Ω : Type*} (ξ : ℕ → ℕ → Ω → ℕ) (Z : ℕ → Ω → ℕ) (hZ0 : ∀ ω, Z 0 ω = 1)
    (hZ : ∀ n ω, Z (n + 1) ω = ∑ i ∈ Finset.range (Z n ω), ξ n i ω) (n w : ℕ) :
    MeasurableSet[mGen ξ n] {ω | (∑ j ∈ Finset.range n, Z j ω) = w} := by
  induction n generalizing w with
  | zero =>
    by_cases hw : 0 = w
    · subst hw; simp
    · rw [show {ω : Ω | (∑ j ∈ Finset.range 0, Z j ω) = w} = ∅ by ext ω; simp [hw]]; exact @MeasurableSet.empty _ (mGen ξ 0)
  | succ n ih =>
    have hset : {ω : Ω | (∑ j ∈ Finset.range (n + 1), Z j ω) = w} =
        ⋃ a : ℕ, ⋃ b : ℕ, if a + b = w then {ω | (∑ j ∈ Finset.range n, Z j ω) = a} ∩ {ω | Z n ω = b} else ∅ := by
      ext ω; simp only [Set.mem_iUnion]
      constructor
      · intro h
        change (∑ j ∈ Finset.range (n + 1), Z j ω) = w at h
        rw [Finset.sum_range_succ] at h
        refine ⟨∑ j ∈ Finset.range n, Z j ω, Z n ω, ?_⟩
        rw [if_pos h]; exact ⟨rfl, rfl⟩
      · rintro ⟨a, b, h⟩
        split_ifs at h with hab
        · change (∑ j ∈ Finset.range n, Z j ω) = a ∧ Z n ω = b at h
          show (∑ j ∈ Finset.range (n + 1), Z j ω) = w
          rw [Finset.sum_range_succ, h.1, h.2, hab]
        · exact h.elim
    rw [hset]
    have hle : mGen ξ n ≤ mGen ξ (n + 1) := biSup_mono fun p hp => Nat.lt_succ_of_lt hp
    refine @MeasurableSet.iUnion _ _ (mGen ξ (n + 1)) _ _ fun a =>
      @MeasurableSet.iUnion _ _ (mGen ξ (n + 1)) _ _ fun b => ?_
    split_ifs
    · exact @MeasurableSet.inter _ (mGen ξ (n + 1)) _ _ (hle _ (ih a)) (hle _ (mset_Z ξ Z hZ0 hZ n b))
    · exact @MeasurableSet.empty _ (mGen ξ (n + 1))

private lemma sum_pgf {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : PMF ℕ) (ξ : ℕ → ℕ → Ω → ℕ) (hξ_meas : ∀ n i, Measurable (ξ n i))
    (hξ_indep : iIndepFun (fun ni : ℕ × ℕ => ξ ni.1 ni.2) P)
    (hξ_law : ∀ n i k, P (ξ n i ⁻¹' {k}) = p k) (n m : ℕ) (s : ENNReal) :
    ∑' k : ℕ, P {ω | (∑ i ∈ Finset.range m, ξ n i ω) = k} * s ^ k = (pgfENN p s) ^ m := by
  have hind : iIndep (mOf ξ) P := (iIndepFun_iff_iIndep (fun _ => inferInstance) _ P).mp hξ_indep
  induction m with
  | zero =>
    rw [pow_zero, tsum_eq_single 0]
    · simp [measure_univ]
    · intro k hk; rw [show {ω : Ω | (∑ i ∈ Finset.range 0, ξ n i ω) = k} = ∅ by ext ω; simp [Ne.symm hk]]; simp
  | succ m ih =>
    have hpart : ∀ k : ℕ, P {ω | (∑ i ∈ Finset.range (m + 1), ξ n i ω) = k} =
        ∑' a : ℕ, P ({ω | (∑ i ∈ Finset.range m, ξ n i ω) = a} ∩ {ω | a + ξ n m ω = k}) := fun k => by
      rw [show {ω : Ω | (∑ i ∈ Finset.range (m + 1), ξ n i ω) = k} =
          ⋃ a : ℕ, ({ω | (∑ i ∈ Finset.range m, ξ n i ω) = a} ∩ {ω | a + ξ n m ω = k}) by ext ω; simp [Finset.sum_range_succ]]
      exact measure_iUnion (fun a b hab => Set.disjoint_left.mpr fun ω h1 h2 => hab (h1.1.symm.trans h2.1))
        fun a => MeasurableSet.inter (mRow_le hξ_meas n m _ (mset_sum ξ n m a))
          (hξ_meas n m (t := {c : ℕ | a + c = k}) MeasurableSpace.measurableSet_top)
    have hind_step : Indep (mRow ξ n m) (⨆ ni ∈ ({(n, m)} : Set (ℕ × ℕ)), mOf ξ ni) P :=
      indep_iSup_of_disjoint (mOf_le hξ_meas) hind (Set.disjoint_singleton_right.mpr fun h => lt_irrefl m h.2)
    have hmul : ∀ a b : ℕ, P ({ω | (∑ i ∈ Finset.range m, ξ n i ω) = a} ∩ {ω | ξ n m ω = b}) =
        P {ω | (∑ i ∈ Finset.range m, ξ n i ω) = a} * p b := fun a b => by
      have h1 := (Indep_iff _ _ P).mp hind_step _ _ (mset_sum ξ n m a) (mset_mem (Set.mem_singleton (n, m)) {b})
      change P ({ω | (∑ i ∈ Finset.range m, ξ n i ω) = a} ∩ ξ n m ⁻¹' {b}) = _
      rw [h1, hξ_law n m b]
    calc ∑' k : ℕ, P {ω | (∑ i ∈ Finset.range (m + 1), ξ n i ω) = k} * s ^ k
        = ∑' k : ℕ, ∑' a : ℕ, P ({ω | (∑ i ∈ Finset.range m, ξ n i ω) = a} ∩ {ω | a + ξ n m ω = k}) * s ^ k := by
          simp_rw [hpart, ENNReal.tsum_mul_right]
      _ = ∑' a : ℕ, ∑' k : ℕ, P ({ω | (∑ i ∈ Finset.range m, ξ n i ω) = a} ∩ {ω | a + ξ n m ω = k}) * s ^ k := ENNReal.tsum_comm
      _ = ∑' a : ℕ, ∑' b : ℕ, P ({ω | (∑ i ∈ Finset.range m, ξ n i ω) = a} ∩ {ω | ξ n m ω = b}) * s ^ (a + b) := by
          refine tsum_congr fun a => ?_
          have hts := Function.Injective.tsum_eq
            (f := fun k => P ({ω | (∑ i ∈ Finset.range m, ξ n i ω) = a} ∩ {ω | a + ξ n m ω = k}) * s ^ k)
            (g := fun b : ℕ => a + b) (fun _ _ h => Nat.add_left_cancel h) fun k hk => by
              by_contra hnot
              have hempty : {ω : Ω | a + ξ n m ω = k} = ∅ := by
                ext ω; simp only [Set.mem_empty_iff_false, iff_false]; intro heq; exact hnot ⟨ξ n m ω, heq⟩
              exact hk (by simp [hempty])
          rw [← hts]; refine tsum_congr fun b => ?_; congr 2; ext ω; simp
      _ = ∑' a : ℕ, ∑' b : ℕ, (P {ω | (∑ i ∈ Finset.range m, ξ n i ω) = a} * s ^ a) * (p b * s ^ b) := by
          refine tsum_congr fun a => tsum_congr fun b => ?_; rw [hmul a b, pow_add]; ring
      _ = (∑' a : ℕ, P {ω | (∑ i ∈ Finset.range m, ξ n i ω) = a} * s ^ a) * pgfENN p s := by
          simp_rw [ENNReal.tsum_mul_left, pgfENN, ENNReal.tsum_mul_right]
      _ = (pgfENN p s) ^ (m + 1) := by rw [ih, pow_succ]

private lemma lintegral_comp_nat {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℕ) (hX : Measurable X) (g : ℕ → ENNReal) :
    ∫⁻ ω, g (X ω) ∂P = ∑' k : ℕ, g k * P (X ⁻¹' {k}) := by
  have hcov : (⋃ k : ℕ, X ⁻¹' {k}) = Set.univ := by ext ω; simp
  have hmeas : ∀ k : ℕ, MeasurableSet (X ⁻¹' {k}) := fun k => hX (measurableSet_singleton k)
  have hdisj : Pairwise fun i j => Disjoint (X ⁻¹' {i}) (X ⁻¹' {j}) := fun i j hij =>
    Set.disjoint_left.mpr fun ω h1 h2 => hij (h1.symm.trans h2)
  rw [← setLIntegral_univ, ← hcov, lintegral_iUnion hmeas hdisj]
  refine tsum_congr fun k => ?_
  rw [setLIntegral_congr_fun (hmeas k) (fun ω hω => by simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω; rw [hω]),
    setLIntegral_const]

private lemma setLIntegral_comp_nat {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {A : Set Ω} (hA : MeasurableSet A) (X : Ω → ℕ) (hX : Measurable X) (g : ℕ → ENNReal) :
    ∫⁻ ω in A, g (X ω) ∂P = ∑' k : ℕ, g k * P (A ∩ X ⁻¹' {k}) := by
  have hcov : A = ⋃ k : ℕ, (A ∩ X ⁻¹' {k}) := by ext ω; simp
  have hmeas : ∀ k : ℕ, MeasurableSet (A ∩ X ⁻¹' {k}) := fun k => hA.inter (hX (measurableSet_singleton k))
  have hdisj : Pairwise fun i j => Disjoint (A ∩ X ⁻¹' {i}) (A ∩ X ⁻¹' {j}) := fun i j hij =>
    Set.disjoint_left.mpr fun ω h1 h2 => hij (h1.2.symm.trans h2.2)
  conv_lhs => rw [hcov]
  rw [lintegral_iUnion hmeas hdisj]
  refine tsum_congr fun k => ?_
  rw [setLIntegral_congr_fun (hmeas k) (fun ω hω => by simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff] at hω; rw [hω.2]),
    setLIntegral_const]

private lemma exists_s0_pgf_lt (p : PMF ℕ) (hsub : ∑' k : ℕ, (k : ENNReal) * p k < 1)
    {r : ℝ} (hr1 : 1 < r) (hrfin : pgfENN p (ENNReal.ofReal r) < ⊤) :
    ∃ s0 : ℝ, 1 < s0 ∧ pgfENN p (ENNReal.ofReal s0) < ENNReal.ofReal s0 := by
  have hr_pos : 0 < r := by linarith
  have hsum_r : Summable (fun k : ℕ => (p k).toReal * r ^ k) :=
    (ENNReal.summable_toReal hrfin.ne).congr fun k => by rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr_pos.le]
  have hmu_ne_top : (∑' k : ℕ, (k : ENNReal) * p k) ≠ ⊤ := ne_top_of_lt (hsub.trans ENNReal.one_lt_top)
  set μ : ℝ := ∑' k : ℕ, (k : ℝ) * (p k).toReal
  have hmu_lt1 : μ < 1 := by
    have heq : μ = (∑' k : ℕ, (k : ENNReal) * p k).toReal := by
      rw [ENNReal.tsum_toReal_eq (fun k => ENNReal.mul_ne_top (ENNReal.natCast_ne_top k) (pmf_ne_top p k))]
      refine tsum_congr fun k => by rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
    rw [heq]; exact (ENNReal.toReal_lt_toReal hmu_ne_top ENNReal.one_ne_top).mpr hsub
  have hsum_mu : Summable (fun k : ℕ => (k : ℝ) * (p k).toReal) :=
    (ENNReal.summable_toReal hmu_ne_top).congr fun k => by rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have hsum_dom : Summable (fun k : ℕ => (p k).toReal * r ^ k / (r - 1)) := hsum_r.div_const (r - 1)
  have hε : 0 < (1 - μ) / 2 := by linarith
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hsum_dom.hasSum.tendsto_sum_nat ((1 - μ) / 2) hε
  have htail : ∑' k : ℕ, (p (k + K)).toReal * r ^ (k + K) / (r - 1) < (1 - μ) / 2 := by
    have hdist := hK K le_rfl; rw [Real.dist_eq, abs_lt] at hdist
    have hsplit := hsum_dom.sum_add_tsum_nat_add K; linarith
  have hcont : ContinuousAt (fun s : ℝ => s ^ K * μ) 1 := by fun_prop
  obtain ⟨δ0, hδ0, hball⟩ := Metric.continuousAt_iff.mp hcont ((1 - μ) / 2) hε
  set s0 : ℝ := min r (1 + δ0 / 2)
  have hs0_gt1 : 1 < s0 := lt_min hr1 (by linarith)
  have hs0_le_r : s0 ≤ r := min_le_left _ _
  have hs0_pos : 0 < s0 := by linarith
  have hs0_mu : s0 ^ K * μ < μ + (1 - μ) / 2 := by
    have hd : dist s0 1 < δ0 := by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; have := min_le_right r (1 + δ0 / 2); linarith
    have h1 := hball hd; rw [Real.dist_eq, one_pow, one_mul, abs_lt] at h1; linarith
  have hsum_s0 : Summable (fun k : ℕ => (p k).toReal * s0 ^ k) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hs0_pos.le k))
      (fun k => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0_pos.le hs0_le_r k) ENNReal.toReal_nonneg) hsum_r
  have hslope_le : ∀ k : ℕ, (s0 ^ k - 1) / (s0 - 1) ≤ r ^ k / (r - 1) := fun k => by
    have hgs : (s0 ^ k - 1) / (s0 - 1) = ∑ j ∈ Finset.range k, s0 ^ j := by rw [div_eq_iff (by linarith : s0 - 1 ≠ 0), geom_sum_mul]
    have hgr : (r ^ k - 1) / (r - 1) = ∑ j ∈ Finset.range k, r ^ j := by rw [div_eq_iff (by linarith : r - 1 ≠ 0), geom_sum_mul]
    calc (s0 ^ k - 1) / (s0 - 1) = ∑ j ∈ Finset.range k, s0 ^ j := hgs
      _ ≤ ∑ j ∈ Finset.range k, r ^ j := Finset.sum_le_sum fun j _ => pow_le_pow_left₀ hs0_pos.le hs0_le_r j
      _ = (r ^ k - 1) / (r - 1) := hgr.symm
      _ ≤ r ^ k / (r - 1) := div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hslope_head : ∀ k ∈ Finset.range K, (s0 ^ k - 1) / (s0 - 1) ≤ s0 ^ K * (k : ℝ) := fun k hk => by
    rw [show (s0 ^ k - 1) / (s0 - 1) = ∑ j ∈ Finset.range k, s0 ^ j by rw [div_eq_iff (by linarith : s0 - 1 ≠ 0), geom_sum_mul]]
    calc ∑ j ∈ Finset.range k, s0 ^ j ≤ ∑ _j ∈ Finset.range k, s0 ^ K := Finset.sum_le_sum fun j hj =>
            pow_le_pow_right₀ hs0_gt1.le (le_trans (Finset.mem_range.mp hj).le (Finset.mem_range.mp hk).le)
      _ = (k : ℝ) * s0 ^ K := by simp
      _ = s0 ^ K * (k : ℝ) := mul_comm _ _
  have hsum_diff : Summable (fun k : ℕ => (p k).toReal * ((s0 ^ k - 1) / (s0 - 1))) := by
    rw [show (fun k : ℕ => (p k).toReal * ((s0 ^ k - 1) / (s0 - 1))) = fun k => ((p k).toReal * s0 ^ k - (p k).toReal) / (s0 - 1) by ext k; ring]
    exact (hsum_s0.sub (pmf_summable p)).div_const (s0 - 1)
  have hdiff_eq : (pgfReal p s0 - 1) / (s0 - 1) = ∑' k : ℕ, (p k).toReal * ((s0 ^ k - 1) / (s0 - 1)) := by
    have hnum : pgfReal p s0 - 1 = ∑' k : ℕ, ((p k).toReal * s0 ^ k - (p k).toReal) := by
      rw [pgfReal, ← pmf_tsum_toReal p, ← hsum_s0.tsum_sub (pmf_summable p)]
    rw [hnum, ← tsum_div_const]
    exact tsum_congr fun k => by ring
  have hdiff_lt1 : (pgfReal p s0 - 1) / (s0 - 1) < 1 := by
    rw [hdiff_eq, ← hsum_diff.sum_add_tsum_nat_add K]
    have hhead_le : ∑ k ∈ Finset.range K, (p k).toReal * ((s0 ^ k - 1) / (s0 - 1)) ≤ s0 ^ K * μ := by
      calc ∑ k ∈ Finset.range K, (p k).toReal * ((s0 ^ k - 1) / (s0 - 1))
          ≤ ∑ k ∈ Finset.range K, (p k).toReal * (s0 ^ K * (k : ℝ)) :=
            Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hslope_head k hk) ENNReal.toReal_nonneg
        _ = s0 ^ K * ∑ k ∈ Finset.range K, (k : ℝ) * (p k).toReal := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        _ ≤ s0 ^ K * μ := mul_le_mul_of_nonneg_left
            (hsum_mu.sum_le_tsum (Finset.range K) fun k _ => mul_nonneg (Nat.cast_nonneg k) ENNReal.toReal_nonneg) (pow_nonneg hs0_pos.le K)
    have htail_le : ∑' k : ℕ, (p (k + K)).toReal * ((s0 ^ (k + K) - 1) / (s0 - 1)) ≤
        ∑' k : ℕ, (p (k + K)).toReal * r ^ (k + K) / (r - 1) := by
      refine Summable.tsum_le_tsum (fun k => ?_) (hsum_diff.comp_injective (add_left_injective K))
        (hsum_dom.comp_injective (add_left_injective K))
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (hslope_le (k + K)) ENNReal.toReal_nonneg
    linarith
  have hpgf_lt : pgfReal p s0 < s0 := by have := (div_lt_one (by linarith : 0 < s0 - 1)).mp hdiff_lt1; linarith
  refine ⟨s0, hs0_gt1, ?_⟩
  have hpgf_eq : pgfENN p (ENNReal.ofReal s0) = ENNReal.ofReal (pgfReal p s0) := by
    rw [pgfENN, pgfReal, ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hs0_pos.le k)) hsum_s0]
    refine tsum_congr fun k => by rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (pmf_ne_top p k), ENNReal.ofReal_pow hs0_pos.le]
  rw [hpgf_eq]; exact (ENNReal.ofReal_lt_ofReal_iff hs0_pos).mpr hpgf_lt

end BRWProgenyHelpers

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : PMF ℕ) (hsub : ∑' k : ℕ, (k : ENNReal) * p k < 1)
    (ξ : ℕ → ℕ → Ω → ℕ) (hξ_meas : ∀ n i, Measurable (ξ n i))
    (hξ_indep : iIndepFun (fun ni : ℕ × ℕ => ξ ni.1 ni.2) P)
    (hξ_law : ∀ n i k, P (ξ n i ⁻¹' {k}) = p k)
    (Z : ℕ → Ω → ℕ) (hZ0 : ∀ ω, Z 0 ω = 1)
    (hZ : ∀ n ω, Z (n + 1) ω = ∑ i ∈ Finset.range (Z n ω), ξ n i ω) :
    (∃ θ : ℝ, 0 < θ ∧
        ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * (ξ 0 0 ω : ℝ))) ∂P < ⊤) →
      (∃ δ : ℝ, 0 < δ ∧
        ∫⁻ ω, (⨆ N : ℕ, ENNReal.ofReal
          (Real.exp (δ * ∑ j ∈ Finset.range N, (Z j ω : ℝ)))) ∂P < ⊤) := by
  rintro ⟨θ, hθ, hfin⟩
  set r : ℝ := Real.exp θ
  have hr1 : 1 < r := Real.one_lt_exp_iff.mpr hθ
  have hrfin : pgfENN p (ENNReal.ofReal r) < ⊤ := by
    have h1 := lintegral_comp_nat P (ξ 0 0) (hξ_meas 0 0) (fun k => ENNReal.ofReal (Real.exp (θ * (k : ℝ))))
    rw [h1] at hfin
    have heq : pgfENN p (ENNReal.ofReal r) = ∑' k : ℕ, ENNReal.ofReal (Real.exp (θ * (k : ℝ))) * P (ξ 0 0 ⁻¹' {k}) := by
      dsimp [pgfENN, r]
      refine tsum_congr fun k => ?_
      rw [hξ_law 0 0 k, mul_comm, ← ENNReal.ofReal_pow (Real.exp_pos θ).le, ← Real.exp_nat_mul, mul_comm (k : ℝ) θ]
    rwa [heq]
  obtain ⟨s0, hs0_gt1, hpgf_lt⟩ := exists_s0_pgf_lt p hsub hr1 hrfin
  have hs0_pos : 0 < s0 := by linarith
  set b : ENNReal := ENNReal.ofReal s0
  have hb_ge1 : (1 : ENNReal) ≤ b := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hs0_gt1.le
  have hpgf_ne_top : pgfENN p b ≠ ⊤ := ne_top_of_lt (hpgf_lt.trans ENNReal.ofReal_lt_top)
  have hpgf_ge1 : (1 : ENNReal) ≤ pgfENN p b := by
    rw [← p.tsum_coe]; refine ENNReal.tsum_le_tsum fun k => ?_
    calc p k = p k * 1 := (mul_one _).symm
      _ ≤ p k * b ^ k := mul_le_mul_right (one_le_pow₀ hb_ge1) (p k)
  set q : ℝ := (pgfENN p b).toReal
  have hq_pos : 0 < q := by
    have hq1 : 1 ≤ q := by simpa [q] using ENNReal.toReal_mono hpgf_ne_top hpgf_ge1
    linarith
  have hq_lt : q < s0 := by
    have := (ENNReal.toReal_lt_toReal hpgf_ne_top ENNReal.ofReal_ne_top).mpr hpgf_lt
    rwa [ENNReal.toReal_ofReal hs0_pos.le] at this
  set δ : ℝ := Real.log (s0 / q)
  have hδ_pos : 0 < δ := Real.log_pos ((one_lt_div hq_pos).mpr hq_lt)
  set a : ENNReal := ENNReal.ofReal (Real.exp δ)
  have hab_key : a * pgfENN p b = b := by
    have ha_eq : a = ENNReal.ofReal (s0 / q) := by dsimp [a, δ]; rw [Real.exp_log (div_pos hs0_pos hq_pos)]
    rw [ha_eq, ← ENNReal.ofReal_toReal hpgf_ne_top, ← ENNReal.ofReal_mul (div_nonneg hs0_pos.le hq_pos.le),
      div_mul_cancel₀ s0 hq_pos.ne']
  let W : ℕ → Ω → ℕ := fun N ω => ∑ j ∈ Finset.range N, Z j ω
  have hW_meas : ∀ n, Measurable (W n) := fun n s _ => by
    rw [show W n ⁻¹' s = ⋃ w ∈ s, {ω | (∑ j ∈ Finset.range n, Z j ω) = w} by ext ω; simp [W]]
    exact MeasurableSet.biUnion (Set.to_countable s) fun w _ => mGen_le hξ_meas n _ (mset_W ξ Z hZ0 hZ n w)
  have hind : iIndep (mOf ξ) P := (iIndepFun_iff_iIndep (fun _ => inferInstance) _ P).mp hξ_indep
  have hmart : ∀ N : ℕ, ∫⁻ ω, a ^ (W N ω) * b ^ (Z N ω) ∂P = b := by
    intro N; induction N with
    | zero =>
      rw [show (fun ω => a ^ (W 0 ω) * b ^ (Z 0 ω)) = fun _ => b by ext ω; simp [W, hZ0 ω],
        lintegral_const, measure_univ, mul_one]
    | succ N ih =>
      let Aset : ℕ × ℕ → Set Ω := fun wk => {ω | W N ω = wk.1} ∩ {ω | Z N ω = wk.2}
      have hA_mGen : ∀ wk : ℕ × ℕ, MeasurableSet[mGen ξ N] (Aset wk) := fun wk =>
        @MeasurableSet.inter _ (mGen ξ N) _ _ (mset_W ξ Z hZ0 hZ N wk.1) (mset_Z ξ Z hZ0 hZ N wk.2)
      have hA_meas : ∀ wk : ℕ × ℕ, MeasurableSet (Aset wk) := fun wk => mGen_le hξ_meas N _ (hA_mGen wk)
      have hcov : (⋃ wk : ℕ × ℕ, Aset wk) = Set.univ := by ext ω; simp [Aset]
      have hdisj : Pairwise fun x y : ℕ × ℕ => Disjoint (Aset x) (Aset y) := fun x y hne =>
        Set.disjoint_left.mpr fun ω h1 h2 => hne (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))
      have hstep : ∫⁻ ω, a ^ (W (N + 1) ω) * b ^ (Z (N + 1) ω) ∂P =
          ∑' wk : ℕ × ℕ, a ^ wk.1 * b ^ wk.2 * P (Aset wk) := by
        rw [← setLIntegral_univ, ← hcov, lintegral_iUnion hA_meas hdisj]
        refine tsum_congr fun wk => ?_
        have hcongr : ∫⁻ ω in Aset wk, a ^ (W (N + 1) ω) * b ^ (Z (N + 1) ω) ∂P =
            a ^ (wk.1 + wk.2) * ∫⁻ ω in Aset wk, b ^ (∑ i ∈ Finset.range wk.2, ξ N i ω) ∂P := by
          calc ∫⁻ ω in Aset wk, a ^ (W (N + 1) ω) * b ^ (Z (N + 1) ω) ∂P
              = ∫⁻ ω in Aset wk, a ^ (wk.1 + wk.2) * b ^ (∑ i ∈ Finset.range wk.2, ξ N i ω) ∂P :=
                setLIntegral_congr_fun (hA_meas wk) fun ω hω => by
                  have hW1 : W (N + 1) ω = wk.1 + wk.2 := by dsimp [W]; rw [Finset.sum_range_succ]; exact congrArg₂ (· + ·) hω.1 hω.2
                  have hZ1 : Z (N + 1) ω = ∑ i ∈ Finset.range wk.2, ξ N i ω := by rw [hZ, show Z N ω = wk.2 from hω.2]
                  rw [hW1, hZ1]
            _ = a ^ (wk.1 + wk.2) * ∫⁻ ω in Aset wk, b ^ (∑ i ∈ Finset.range wk.2, ξ N i ω) ∂P :=
                lintegral_const_mul _ ((measurable_from_top : Measurable (fun n : ℕ => b ^ n)).comp
                  (Finset.measurable_sum _ fun i _ => hξ_meas N i))
        have hind_row : Indep (mGen ξ N) (mRow ξ N wk.2) P :=
          indep_iSup_of_disjoint (mOf_le hξ_meas) hind (Set.disjoint_left.mpr fun q h1 h2 => by
            have h1' : q.1 < N := h1; have h2' : q.1 = N := h2.1; omega)
        have hsum_A : ∫⁻ ω in Aset wk, b ^ (∑ i ∈ Finset.range wk.2, ξ N i ω) ∂P = P (Aset wk) * (pgfENN p b) ^ wk.2 := by
          rw [setLIntegral_comp_nat P (hA_meas wk) (fun ω => ∑ i ∈ Finset.range wk.2, ξ N i ω)
            (Finset.measurable_sum _ fun i _ => hξ_meas N i) (fun s => b ^ s)]
          have hfac : ∀ s : ℕ, b ^ s * P (Aset wk ∩ (fun ω => ∑ i ∈ Finset.range wk.2, ξ N i ω) ⁻¹' {s}) =
              P (Aset wk) * (P {ω | (∑ i ∈ Finset.range wk.2, ξ N i ω) = s} * b ^ s) := fun s => by
            have h1 := (Indep_iff _ _ P).mp hind_row _ _ (hA_mGen wk) (mset_sum ξ N wk.2 s)
            change b ^ s * P (Aset wk ∩ {ω | (∑ i ∈ Finset.range wk.2, ξ N i ω) = s}) = _
            rw [h1]; ring
          simp_rw [hfac, ENNReal.tsum_mul_left, sum_pgf P p ξ hξ_meas hξ_indep hξ_law N wk.2 b]
        rw [hcongr, hsum_A, pow_add]
        calc a ^ wk.1 * a ^ wk.2 * (P (Aset wk) * (pgfENN p b) ^ wk.2)
            = a ^ wk.1 * (a * pgfENN p b) ^ wk.2 * P (Aset wk) := by rw [mul_pow]; ring
          _ = a ^ wk.1 * b ^ wk.2 * P (Aset wk) := by rw [hab_key]
      have hold : ∫⁻ ω, a ^ (W N ω) * b ^ (Z N ω) ∂P =
          ∑' wk : ℕ × ℕ, a ^ wk.1 * b ^ wk.2 * P (Aset wk) := by
        rw [← setLIntegral_univ, ← hcov, lintegral_iUnion hA_meas hdisj]
        refine tsum_congr fun wk => ?_
        rw [setLIntegral_congr_fun (hA_meas wk) fun ω hω => by rw [show W N ω = wk.1 from hω.1, show Z N ω = wk.2 from hω.2],
          setLIntegral_const]
      rw [hstep, ← hold, ih]
  refine ⟨δ, hδ_pos, ?_⟩
  have hcast_eq : ∀ N ω, ENNReal.ofReal (Real.exp (δ * ∑ j ∈ Finset.range N, (Z j ω : ℝ))) = a ^ (W N ω) := fun N ω => by
    dsimp [a, W]; rw [← ENNReal.ofReal_pow (Real.exp_pos δ).le, ← Real.exp_nat_mul, Nat.cast_sum, mul_comm]
  simp_rw [hcast_eq]
  have hf_meas : ∀ N : ℕ, Measurable (fun ω => a ^ (W N ω)) := fun N =>
    (measurable_from_top : Measurable (fun n : ℕ => a ^ n)).comp (hW_meas N)
  have hf_mono : Monotone (fun N ω => a ^ (W N ω)) := fun N₁ N₂ hN ω =>
    pow_le_pow_right₀ (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hδ_pos.le))
      (Finset.sum_le_sum_of_subset (Finset.range_mono hN))
  rw [MeasureTheory.lintegral_iSup hf_meas hf_mono]
  have hb_lt : b < ⊤ := ENNReal.ofReal_lt_top
  refine lt_of_le_of_lt (iSup_le fun N => ?_) hb_lt
  calc ∫⁻ ω, a ^ (W N ω) ∂P ≤ ∫⁻ ω, a ^ (W N ω) * b ^ (Z N ω) ∂P := lintegral_mono fun ω => by
        calc a ^ (W N ω) = a ^ (W N ω) * 1 := (mul_one _).symm
          _ ≤ a ^ (W N ω) * b ^ (Z N ω) := mul_le_mul_right (one_le_pow₀ hb_ge1) _
    _ = b := hmart N
