-- Prove2me | solution 1 for ShapleyFair.lemma_A_1
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:33:28.866586+00:00
-- url     : https://prove2.me/submissions/2ed55fb2-96ad-43c4-8de4-8c14aa5748b8

import Definitions.hex_ef.hex_84.Def_ShapleyFair_SamplingModel

noncomputable section
open ShapleyFair Finset MeasureTheory ProbabilityTheory
open scoped NNReal

variable {n m : ℕ}

private lemma cube_mem {x : Bundle m} (hx : InCube x) : x ∈ bundleCube m :=
  ⟨fun e => (hx e).1, fun e => (hx e).2⟩

private lemma full_cube : InCube (fullBundle m) := fun _ => ⟨zero_le_one, le_rfl⟩

private lemma value_le_full {I : Instance n m} (hI : IsConcaveInstance I)
    (i : Fin n) {x : Bundle m} (hx : InCube x) : I.value i x ≤ I.value i (fullBundle m) :=
  (hI.2 i).2.1 (cube_mem hx) (cube_mem full_cube) (fun e => (hx e).2)

private lemma coalition_le {I : Instance n m} {S : Finset (Fin n)} {b : ℝ}
    (hb : 0 ≤ b) (h : ∀ z : Allocation n m, IsCoalitionAllocation S (fullBundle m) z →
      ∑ j ∈ S, I.value j (z j) ≤ b) : coalitionValue I S ≤ b := by
  unfold coalitionValue groupWelfare
  split
  · exact hb
  next hS =>
    apply csSup_le
    · obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr hS
      let z : Allocation n m := fun j => if j = a then fullBundle m else 0
      refine ⟨_, z, ?_, ?_, ?_, rfl⟩
      · intro j _ e
        by_cases hj : j = a <;> simp [z, hj, fullBundle]
      · intro j hj
        simp [z, show j ≠ a from fun he => hj (he.symm ▸ ha)]
      · intro e
        rw [sum_eq_single_of_mem a ha]
        · simp [z]
        · intro j _ hj
          simp [z, hj]
    · rintro _ ⟨z, hz, ho, hs, rfl⟩
      exact h z ⟨hz, ho, hs⟩

-- Complete a partial split by giving the unused supply to one member of S.
private lemma partial_le {I : Instance n m} (hI : IsConcaveInstance I)
    (S : Finset (Fin n)) (z : Allocation n m) (hz : ∀ j ∈ S, InCube (z j))
    (hs : ∀ e, ∑ j ∈ S, z j e ≤ 1) : ∑ j ∈ S, I.value j (z j) ≤ coalitionValue I S := by
  unfold coalitionValue groupWelfare
  split
  next hS => simp [hS]
  next hS =>
    obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr hS
    let r : Bundle m := fun e => 1 - ∑ j ∈ S, z j e
    let w : Allocation n m := fun j e => if j ∈ S then z j e + (if j = a then r e else 0) else 0
    have hw (j) (hj : j ∈ S) (e) : w j e = z j e + (if j = a then r e else 0) := by
      simp only [w, if_pos hj]
    have hl (j) (hj : j ∈ S) : z j ≤ w j := by
      intro e
      rw [hw j hj]
      apply le_add_of_nonneg_right
      split
      · exact sub_nonneg.mpr (hs e)
      · exact le_rfl
    have he (e) : ∑ j ∈ S, w j e = 1 := by
      rw [sum_congr rfl (fun j hj => hw j hj e), sum_add_distrib]
      simp [ha, r]
    have hc (j) (hj : j ∈ S) : InCube (w j) := by
      intro e
      have h0 (k) (hk : k ∈ S) : 0 ≤ w k e := (hz k hk e).1.trans (hl k hk e)
      exact ⟨h0 j hj, (single_le_sum h0 hj).trans_eq (he e)⟩
    refine le_trans (sum_le_sum (f := fun j => I.value j (z j))
      (g := fun j => I.value j (w j)) (fun j hj =>
        (hI.2 j).2.1 (cube_mem (hz j hj)) (cube_mem (hc j hj)) (hl j hj))) ?_
    apply le_csSup
    · refine ⟨∑ j ∈ S, I.value j (fullBundle m), ?_⟩
      rintro _ ⟨x, hx, _, _, rfl⟩
      exact sum_le_sum (fun j hj => value_le_full hI j (hx j hj))
    · refine ⟨w, hc, ?_, he, rfl⟩
      intro j hj
      funext e
      simp [w, hj]

private lemma marginal_bounds {I : Instance n m} (hI : IsConcaveInstance I)
    (π : Equiv.Perm (Fin n)) (i : Fin n) :
    marginalContribution I π i ∈ Set.Icc 0 (I.value i (fullBundle m)) := by
  let S := predecessors π i
  have hi : i ∉ S := by simp [S, predecessors]
  have h0 (A : Finset (Fin n)) : 0 ≤ coalitionValue I A := by
    simpa [hI.1.2] using partial_le hI A 0 (by intro j _ e; simp) (by simp)
  change 0 ≤ coalitionValue I (insert i S) - coalitionValue I S ∧
    coalitionValue I (insert i S) - coalitionValue I S ≤ I.value i (fullBundle m)
  constructor
  · apply sub_nonneg.mpr
    apply coalition_le (h0 _)
    intro z hz
    have hzi := hz.2.1 i hi
    have hc : ∀ j ∈ insert i S, InCube (z j) := by
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · intro e; simp [hzi]
      · exact hz.1 j hj
    have h := partial_le hI (insert i S) z hc (by
      intro e
      rw [sum_insert hi, hzi, hz.2.2 e]
      simp [fullBundle])
    simpa [sum_insert hi, hzi, hI.1.2] using h
  · apply sub_le_iff_le_add.mpr
    apply coalition_le (add_nonneg (hI.1.1 i _ full_cube) (h0 _))
    intro z hz
    have hzi := hz.1 i (mem_insert_self i S)
    rw [sum_insert hi]
    refine add_le_add (value_le_full hI i hzi) (partial_le hI S z
      (fun j hj => hz.1 j (mem_insert_of_mem hj)) ?_)
    intro e
    have he := hz.2.2 e
    rw [sum_insert hi] at he
    exact (le_add_of_nonneg_left (hzi e).1).trans_eq he

private lemma first_le_mean {I : Instance n m} (hn : 0 < n) (hI : IsConcaveInstance I)
    (i : Fin n) : I.value i (fullBundle m) ≤ (n : ℝ) * shapleyValue I i := by
  let a : Fin n := ⟨0, hn⟩
  let Z := fun π : Equiv.Perm (Fin n) => marginalContribution I π i
  have h (π : Equiv.Perm (Fin n)) : I.value i (fullBundle m) ≤
      ∑ j : Fin n, Z (Equiv.swap j a * π) := by
    have hp : predecessors (Equiv.swap (π i) a * π) i = ∅ := by
      ext j
      simp [predecessors, Equiv.Perm.mul_apply, a, Fin.lt_def]
    have hb : I.value i (fullBundle m) ≤ Z (Equiv.swap (π i) a * π) := by
      simp only [Z, marginalContribution, hp, insert_empty_eq]
      rw [show coalitionValue I ∅ = 0 by simp [coalitionValue, groupWelfare], sub_zero]
      simpa using partial_le hI {i} (fun _ => fullBundle m) (fun _ _ => full_cube)
        (by simp [fullBundle])
    exact hb.trans (single_le_sum (f := fun j => Z (Equiv.swap j a * π))
      (fun j _ => (marginal_bounds hI _ i).1) (mem_univ (π i)))
  have hall := sum_le_sum (s := univ) (fun π _ => h π)
  rw [sum_comm (f := fun π j => Z (Equiv.swap j a * π))] at hall
  have he (j : Fin n) : (∑ π, Z (Equiv.swap j a * π)) = ∑ π, Z π :=
    Equiv.sum_comp (Equiv.mulLeft (Equiv.swap j a)) Z
  simp only [he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hall
  unfold shapleyValue
  rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm]
  exact hall

private lemma concentration {α : Type} [Fintype α] [Nonempty α]
    (Z : α → ℝ) (φ B ε : ℝ) (T : ℕ) (hT : 0 < (T : ℝ)) (hε : 0 < ε) (hφ : 0 ≤ φ)
    (hB : 0 ≤ B) (hb : ∀ x, Z x ∈ Set.Icc 0 B)
    (hm : (∑ x, Z x) / (Fintype.card α : ℝ) = φ) :
    1 - 2 * Real.exp (-((ε / 3) * φ * T) ^ 2 / (2 * (T * (B / 2) ^ 2))) ≤
      uniformProbability {ω : Fin T → α |
        (1 - ε / 3) * φ ≤ (∑ t, Z (ω t)) / T ∧ (∑ t, Z (ω t)) / T ≤ (1 + ε / 3) * φ} := by
  classical
  let : MeasurableSpace α := ⊤
  let μ : Measure α := (PMF.uniformOfFintype α).toMeasure
  let P := Measure.pi (fun _ : Fin T => μ)
  have hμ (x : α) : μ {x} = (Fintype.card α : ENNReal)⁻¹ := by
    unfold μ
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.uniformOfFintype_apply]
  have hprob (s : Set (Fin T → α)) : uniformProbability s = P.real s := by
    let u := univ.filter (fun ω => ω ∈ s)
    have hu : (u : Set (Fin T → α)) = s := by ext; simp [u]
    have hp (ω : Fin T → α) : P.real {ω} = (Fintype.card (Fin T → α) : ℝ)⁻¹ := by
      simp [P, measureReal_def, Measure.pi_singleton, hμ]
    rw [← hu, ← sum_measureReal_singleton]
    simp [uniformProbability, hp, div_eq_mul_inv]
  have hmean : ∫ x, Z x ∂μ = φ := by
    rw [integral_fintype Integrable.of_finite]
    simp only [measureReal_def, hμ, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      smul_eq_mul, ← mul_sum]
    rwa [← div_eq_inv_mul]
  let X := fun x => Z x - φ
  let c := (‖B - 0‖₊ / 2) ^ 2
  have hX : HasSubgaussianMGF X c μ := by
    have h := hasSubgaussianMGF_of_mem_Icc (μ := μ) (measurable_of_finite Z).aemeasurable
      (ae_of_all _ hb)
    rw [hmean] at h
    exact h
  let Y := fun ω : Fin T → α => ∑ t, X (ω t)
  have hY : HasSubgaussianMGF Y (∑ _ : Fin T, c) P := by
    refine HasSubgaussianMGF.sum_of_iIndepFun (c := fun _ => c)
      (iIndepFun_pi (μ := fun _ : Fin T => μ) (X := fun _ => X)
        (fun _ => (measurable_of_finite X).aemeasurable)) ?_
    intro t _
    have ht := measurePreserving_eval (fun _ : Fin T => μ) t
    exact HasSubgaussianMGF.of_map ht.measurable.aemeasurable (X := X) (by rw [ht.map_eq]; exact hX)
  let r := ε / 3 * φ * T
  have hr : 0 ≤ r := by unfold r; positivity
  let E := {ω : Fin T → α |
    (1 - ε / 3) * φ ≤ (∑ t, Z (ω t)) / T ∧ (∑ t, Z (ω t)) / T ≤ (1 + ε / 3) * φ}
  have hsub : Eᶜ ⊆ {ω | r ≤ Y ω} ∪ {ω | r ≤ (-Y) ω} := by
    intro ω hω
    change ¬ (_ ∧ _) at hω
    change r ≤ Y ω ∨ r ≤ -Y ω
    simp only [Y, X, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, r]
    by_contra! hh
    apply hω
    rw [le_div_iff₀ hT, div_le_iff₀ hT]
    constructor <;> linarith
  have hd := (measureReal_mono (μ := P) hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add (hY.measure_ge_le hr) (hY.neg.measure_ge_le hr)))
  have hc : ((∑ _ : Fin T, c : ℝ≥0) : ℝ) = T * (B / 2) ^ 2 := by
    simp [c, Real.norm_eq_abs, abs_of_nonneg hB]
  rw [probReal_compl_eq_one_sub (Set.toFinite E).measurableSet, hc, ← two_mul] at hd
  rw [hprob]
  exact sub_le_comm.mp hd

theorem solution {n m : ℕ} (hn : 0 < n) (I : Instance n m)
    (hI : IsConcaveInstance I) (i : Fin n) (ε δ : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ ∧ δ < 1) :
    let T := sampleCount n ε δ
    uniformProbability {ω : SampleSpace n T |
      (1 - ε / 3) * shapleyValue I i ≤ sampleEstimate I ω i ∧
      sampleEstimate I ω i ≤ (1 + ε / 3) * shapleyValue I i} ≥
      1 - δ / n := by
  classical
  let T := sampleCount n ε δ
  let φ := shapleyValue I i
  let Z := fun π => marginalContribution I π i
  have hφ : 0 ≤ φ := div_nonneg (sum_nonneg (fun π _ => (marginal_bounds hI π i).1))
    (Nat.cast_nonneg _)
  have hb (π) : Z π ∈ Set.Icc 0 ((n : ℝ) * φ) :=
    ⟨(marginal_bounds hI π i).1, (marginal_bounds hI π i).2.trans (first_le_mean hn hI i)⟩
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hd := hδ.1
  have hn0 : 0 < (n : ℝ) := by positivity
  have hl : 0 < Real.log (2 * n) - Real.log δ :=
    sub_pos.mpr (Real.log_lt_log hd (by linarith [hδ.2]))
  have ht : 9 * (n : ℝ) ^ 2 * (Real.log (2 * n) - Real.log δ) / (2 * ε ^ 2) ≤ T :=
    Nat.le_ceil _
  have hT : 0 < (T : ℝ) := lt_of_lt_of_le (by positivity) ht
  rcases hφ.eq_or_lt with hz | hpos
  · have hzero (π) : marginalContribution I π i = 0 := by
      exact le_antisymm ((hb π).2.trans_eq (by rw [← hz, mul_zero])) (hb π).1
    have hz' : shapleyValue I i = 0 := hz.symm
    simp [sampleEstimate, hz', hzero, uniformProbability, Fintype.card_ne_zero,
      div_self, div_nonneg hd.le hn0.le]
  have hexp : Real.exp (-((ε / 3) * φ * T) ^ 2 / (2 * (T * ((n * φ) / 2) ^ 2))) ≤
      δ / (2 * n) := by
    rw [← Real.exp_log (show 0 < δ / (2 * n) by positivity), Real.exp_le_exp,
      Real.log_div hd.ne' (by positivity)]
    rw [show -((ε / 3) * φ * T) ^ 2 / (2 * (T * ((n * φ) / 2) ^ 2)) =
      -(2 * ε ^ 2 * T) / (9 * n ^ 2) by field_simp; ring]
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at ht
    linarith
  refine le_trans ?_ (concentration Z φ (n * φ) ε T hT hε hφ (by positivity) hb rfl)
  apply sub_le_sub_left
  exact (mul_le_mul_of_nonneg_left hexp (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)
