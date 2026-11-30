-- Prove2me | solution 1 for ColumnRandLP.lemma_EC_1
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T07:25:53.461359+00:00
-- url     : https://prove2.me/submissions/d1a26d57-a7ac-457c-ab01-924b65e2c4a5

import Mathlib

open MeasureTheory ProbabilityTheory

private lemma hoeffding_scalar' (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h : ℝ) :
    (1 - p) * Real.exp (-p * h) + p * Real.exp ((1 - p) * h) ≤ Real.exp (h ^ 2 / 8) := by
  let g : ℝ → ℝ := fun u => 1 - p + p * Real.exp u
  have hg_pos : ∀ u : ℝ, 0 < g u := fun u => by
    dsimp [g]
    rcases eq_or_lt_of_le hp0 with rfl | hp_pos
    · norm_num
    · linarith [sub_nonneg.mpr hp1, mul_pos hp_pos (Real.exp_pos u)]
  let φ : ℝ → ℝ := fun u => -p * u + Real.log (g u)
  let q : ℝ → ℝ := fun u => p * Real.exp u / g u
  have hq0 : ∀ u : ℝ, 0 ≤ q u := fun u =>
    div_nonneg (mul_nonneg hp0 (Real.exp_pos u).le) (hg_pos u).le
  have hq1 : ∀ u : ℝ, q u ≤ 1 := fun u => by
    rw [div_le_one (hg_pos u)]
    dsimp [g]; linarith [sub_nonneg.mpr hp1]
  have hg' : ∀ u : ℝ, HasDerivAt g (p * Real.exp u) u := fun u => by
    simpa [g] using (hasDerivAt_const u (1 - p)).fun_add ((Real.hasDerivAt_exp u).const_mul p)
  have hφ_deriv : ∀ u : ℝ, HasDerivAt φ (-p + q u) u := fun u => by
    simpa [φ, q] using ((hasDerivAt_id u).const_mul (-p)).fun_add ((hg' u).log (hg_pos u).ne')
  have hq_deriv : ∀ u : ℝ, HasDerivAt q (q u * (1 - q u)) u := fun u => by
    have hnum : HasDerivAt (fun x => p * Real.exp x) (p * Real.exp u) u :=
      (Real.hasDerivAt_exp u).const_mul p
    have hd := hnum.fun_div (hg' u) (hg_pos u).ne'
    have hval : ((p * Real.exp u) * g u - (p * Real.exp u) * (p * Real.exp u)) / (g u) ^ 2 =
        q u * (1 - q u) := by
      dsimp [q]; field_simp [(hg_pos u).ne']
    rwa [hval] at hd
  let dφ : ℝ → ℝ := fun u => -p + q u
  have hdφ_deriv : ∀ u : ℝ, HasDerivAt dφ (q u * (1 - q u)) u := fun u => by
    have h0 := (hasDerivAt_const u (-p)).fun_add (hq_deriv u)
    simpa [dφ] using h0
  let ψ : ℝ → ℝ := fun u => u ^ 2 / 8 - φ u
  let dψ : ℝ → ℝ := fun u => u / 4 - dφ u
  have hψ_deriv : ∀ u : ℝ, HasDerivAt ψ (dψ u) u := fun u => by
    have hp2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by
      simpa [sq, two_mul] using (hasDerivAt_id u).fun_mul (hasDerivAt_id u)
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / 8) (u / 4) u := by
      simpa [show 2 * u / 8 = u / 4 by ring] using hp2.div_const 8
    exact h1.fun_sub (hφ_deriv u)
  have hdψ_deriv : ∀ u : ℝ, HasDerivAt dψ (1 / 4 - q u * (1 - q u)) u := fun u => by
    have h1 : HasDerivAt (fun x : ℝ => x / 4) (1 / 4) u := by
      simpa using (hasDerivAt_id u).div_const 4
    exact h1.fun_sub (hdφ_deriv u)
  have hdψ_mono : Monotone dψ :=
    monotone_of_deriv_nonneg (fun u => (hdψ_deriv u).differentiableAt) fun u => by
      rw [(hdψ_deriv u).deriv]
      have hsq : 0 ≤ (q u - 1 / 2) ^ 2 := sq_nonneg _
      linarith
  have hdψ0 : dψ 0 = 0 := by dsimp [dψ, dφ, q, g]; norm_num
  have hψ0 : ψ 0 = 0 := by dsimp [ψ, φ, g]; norm_num
  have hψ_nonneg : 0 ≤ ψ h := by
    rcases le_total 0 h with hh | hh
    · have hmono : MonotoneOn ψ (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun u _ => (hψ_deriv u).continuousAt.continuousWithinAt)
          (fun u _ => (hψ_deriv u).differentiableAt.differentiableWithinAt)
          fun u hu => by
            rw [(hψ_deriv u).deriv, ← hdψ0]
            exact hdψ_mono (show 0 ≤ u from interior_subset hu)
      rw [← hψ0]
      exact hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hh) hh
    · have hanti : AntitoneOn ψ (Set.Iic 0) :=
        antitoneOn_of_deriv_nonpos (convex_Iic 0)
          (fun u _ => (hψ_deriv u).continuousAt.continuousWithinAt)
          (fun u _ => (hψ_deriv u).differentiableAt.differentiableWithinAt)
          fun u hu => by
            have hu0 : u ≤ 0 := Set.mem_Iic.mp (interior_subset hu)
            rw [(hψ_deriv u).deriv, ← hdψ0]
            exact hdψ_mono hu0
      rw [← hψ0]
      exact hanti (Set.mem_Iic.mpr hh) (Set.mem_Iic.mpr le_rfl) hh
  have hexp_eq : (1 - p) * Real.exp (-p * h) + p * Real.exp ((1 - p) * h) = Real.exp (φ h) := by
    dsimp [φ]
    rw [Real.exp_add, Real.exp_log (hg_pos h)]
    dsimp [g]
    have hmul1 : (1 - p) * h = -p * h + h := by ring
    rw [hmul1, Real.exp_add]; ring
  rw [hexp_eq]
  exact Real.exp_le_exp.mpr (sub_nonneg.mp hψ_nonneg)

private lemma hoeffding_interval {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (g : α → ℝ) (hg_meas : Measurable g)
    (L U lam : ℝ) (hL : ∀ x, L ≤ g x) (hU : ∀ x, g x ≤ U) (hLU : L ≤ U)
    (hzero : ∫ x, g x ∂ν = 0) :
    ∫ x, Real.exp (lam * g x) ∂ν ≤ Real.exp (lam ^ 2 * (U - L) ^ 2 / 8) := by
  have hg_int : Integrable g ν :=
    Integrable.of_mem_Icc L U hg_meas.aemeasurable
      (Filter.Eventually.of_forall fun x => ⟨hL x, hU x⟩)
  have hexp_int : Integrable (fun x => Real.exp (lam * g x)) ν := by
    refine Integrable.of_mem_Icc 0 (max (Real.exp (lam * L)) (Real.exp (lam * U)))
      (Real.continuous_exp.measurable.comp (measurable_const.mul hg_meas)).aemeasurable
      (Filter.Eventually.of_forall fun x => ⟨(Real.exp_pos _).le, ?_⟩)
    rcases le_total 0 lam with hlam | hlam
    · exact le_max_of_le_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hU x) hlam))
    · exact le_max_of_le_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hL x) hlam))
  have hL0 : L ≤ 0 := by
    have h1 : ∫ _ : α, L ∂ν ≤ ∫ x, g x ∂ν :=
      integral_mono (integrable_const L) hg_int hL
    simpa [hzero] using h1
  have h0U : 0 ≤ U := by
    have h1 : ∫ x, g x ∂ν ≤ ∫ _ : α, U ∂ν :=
      integral_mono hg_int (integrable_const U) hU
    simpa [hzero] using h1
  rcases eq_or_lt_of_le hLU with rfl | hlt
  · have hg0 : ∀ x, g x = 0 := fun x => le_antisymm (by linarith [hU x]) (by linarith [hL x])
    simp [hg0]
  · have hpos : 0 < U - L := sub_pos.mpr hlt
    let A : ℝ := (U * Real.exp (lam * L) - L * Real.exp (lam * U)) / (U - L)
    let B : ℝ := (Real.exp (lam * U) - Real.exp (lam * L)) / (U - L)
    have hlin : ∀ x, Real.exp (lam * g x) ≤ A + B * g x := fun x => by
      let w₁ : ℝ := (U - g x) / (U - L)
      let w₂ : ℝ := (g x - L) / (U - L)
      have hw₁ : 0 ≤ w₁ := div_nonneg (sub_nonneg.mpr (hU x)) hpos.le
      have hw₂ : 0 ≤ w₂ := div_nonneg (sub_nonneg.mpr (hL x)) hpos.le
      have hsum : w₁ + w₂ = 1 := by dsimp [w₁, w₂]; field_simp [hpos.ne']; ring
      have hcomb : w₁ * (lam * L) + w₂ * (lam * U) = lam * g x := by
        dsimp [w₁, w₂]; field_simp [hpos.ne']; ring
      have hconv := convexOn_exp.2 (Set.mem_univ (lam * L)) (Set.mem_univ (lam * U)) hw₁ hw₂ hsum
      simp only [smul_eq_mul] at hconv
      rw [hcomb] at hconv
      have hrhs : w₁ * Real.exp (lam * L) + w₂ * Real.exp (lam * U) = A + B * g x := by
        dsimp [w₁, w₂, A, B]; field_simp [hpos.ne']; ring
      linarith
    have hA_le : A ≤ Real.exp (lam ^ 2 * (U - L) ^ 2 / 8) := by
      let p : ℝ := -L / (U - L)
      have hp0 : 0 ≤ p := div_nonneg (neg_nonneg.mpr hL0) hpos.le
      have hp1 : p ≤ 1 := by dsimp [p]; rw [div_le_one hpos]; linarith
      have hs := hoeffding_scalar' p hp0 hp1 (lam * (U - L))
      have hA_eq : A = (1 - p) * Real.exp (-p * (lam * (U - L))) +
          p * Real.exp ((1 - p) * (lam * (U - L))) := by
        have h1p : 1 - p = U / (U - L) := by dsimp [p]; field_simp [hpos.ne']; ring
        have he1 : -p * (lam * (U - L)) = lam * L := by dsimp [p]; field_simp [hpos.ne']
        have he2 : (1 - p) * (lam * (U - L)) = lam * U := by rw [h1p]; field_simp [hpos.ne']
        rw [he1, he2, h1p]; dsimp [A]; ring
      rw [hA_eq]
      have hsq : (lam * (U - L)) ^ 2 / 8 = lam ^ 2 * (U - L) ^ 2 / 8 := by ring
      rwa [hsq] at hs
    calc ∫ x, Real.exp (lam * g x) ∂ν
        ≤ ∫ x, (A + B * g x) ∂ν :=
          integral_mono hexp_int ((integrable_const A).add (hg_int.const_mul B)) hlin
      _ = A + B * ∫ x, g x ∂ν := by
          rw [integral_add (integrable_const A) (hg_int.const_mul B), integral_const,
            integral_const_mul]; simp
      _ = A := by rw [hzero, mul_zero, add_zero]
      _ ≤ Real.exp (lam ^ 2 * (U - L) ^ 2 / 8) := hA_le

private lemma mcdiarmid_pi {E : Type*} [MeasurableSpace E] (ν : Measure E)
    [IsProbabilityMeasure ν] :
    ∀ (n : ℕ) (c M lam : ℝ), 0 ≤ c → 0 ≤ M →
      ∀ (F : (Fin n → E) → ℝ), Measurable F → (∀ x, |F x| ≤ M) →
      (∀ x i y, |F (Function.update x i y) - F x| ≤ c) →
      ∫ x, Real.exp (lam * (F x - ∫ z, F z ∂Measure.pi (fun _ : Fin n => ν)))
        ∂Measure.pi (fun _ : Fin n => ν) ≤
        Real.exp ((n : ℝ) * lam ^ 2 * c ^ 2 / 8) := by
  intro n
  induction n with
  | zero =>
    intro c M lam _ _ F _ _ _
    have hmean : ∫ z, F z ∂Measure.pi (fun _ : Fin 0 => ν) = F Fin.elim0 := by
      have hsub : ∀ z : Fin 0 → E, z = Fin.elim0 := fun z => Subsingleton.elim z _
      simp_rw [hsub]
      simp
    rw [hmean]
    have hzero : ∀ x : Fin 0 → E, Real.exp (lam * (F x - F Fin.elim0)) = 1 := fun x => by
      have hsub : x = Fin.elim0 := Subsingleton.elim x _
      rw [hsub, sub_self, mul_zero, Real.exp_zero]
    simp_rw [hzero]
    simp
  | succ n ih =>
    intro c M lam hc hM F hF_meas hF_bound hF_diff
    obtain ⟨u₀, _⟩ : (Set.univ : Set E).Nonempty := Set.nonempty_iff_ne_empty.mpr (fun h => by
      have hμ := measure_univ (μ := ν)
      rw [h, measure_empty] at hμ
      exact zero_ne_one hμ)
    let πn : Measure (Fin n → E) := Measure.pi (fun _ => ν)
    let πn1 : Measure (Fin (n + 1) → E) := Measure.pi (fun _ => ν)
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E) 0).symm
    have hmp : MeasurePreserving e (ν.prod πn) πn1 :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) 0).symm
    have hF_int : Integrable F πn1 :=
      Integrable.of_bound hF_meas.aestronglyMeasurable M (Filter.Eventually.of_forall hF_bound)
    have hFe_int : Integrable (fun p : E × (Fin n → E) => F (e p)) (ν.prod πn) :=
      (hmp.integrable_comp_emb e.measurableEmbedding).mpr hF_int
    let g : (Fin n → E) → ℝ := fun x' => ∫ u, F (e (u, x')) ∂ν
    have hg_meas : Measurable g :=
      (hF_meas.comp e.measurable).stronglyMeasurable.integral_prod_left'.measurable
    have hg_bound : ∀ x', |g x'| ≤ M := fun x' => by
      have hi : Integrable (fun u => F (e (u, x'))) ν :=
        Integrable.of_bound
          (hF_meas.comp (e.measurable.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
          M (Filter.Eventually.of_forall fun u => hF_bound _)
      calc |∫ u, F (e (u, x')) ∂ν|
          ≤ ∫ u, |F (e (u, x'))| ∂ν := abs_integral_le_integral_abs
        _ ≤ ∫ _ : E, M ∂ν := integral_mono hi.abs (integrable_const M) fun u => hF_bound _
        _ = M := by simp
    have he_upd0 : ∀ (u₁ u₂ : E) (x' : Fin n → E),
        Function.update (e (u₂, x')) 0 u₁ = e (u₁, x') := fun u₁ u₂ x' => by
      ext j
      refine Fin.cases ?_ ?_ j
      · simp [e]
      · intro i; simp [e]
    have he_upds : ∀ (u : E) (x' : Fin n → E) (i : Fin n) (y : E),
        Function.update (e (u, x')) (Fin.succ i) y = e (u, Function.update x' i y) :=
      fun u x' i y => by
        ext j
        refine Fin.cases ?_ ?_ j
        · simp [e, (Fin.succ_ne_zero i).symm]
        · intro k
          by_cases hk : k = i
          · subst hk; simp [e]
          · simp [e, hk]
    have hg_diff : ∀ x' i y, |g (Function.update x' i y) - g x'| ≤ c := fun x' i y => by
      have hi1 : Integrable (fun u => F (e (u, Function.update x' i y))) ν :=
        Integrable.of_bound
          (hF_meas.comp (e.measurable.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
          M (Filter.Eventually.of_forall fun u => hF_bound _)
      have hi2 : Integrable (fun u => F (e (u, x'))) ν :=
        Integrable.of_bound
          (hF_meas.comp (e.measurable.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
          M (Filter.Eventually.of_forall fun u => hF_bound _)
      calc |g (Function.update x' i y) - g x'|
          = |∫ u, (F (e (u, Function.update x' i y)) - F (e (u, x'))) ∂ν| := by
            dsimp [g]; rw [← integral_sub hi1 hi2]
        _ ≤ ∫ u, |F (e (u, Function.update x' i y)) - F (e (u, x'))| ∂ν :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _ : E, c ∂ν := integral_mono (hi1.sub hi2).abs (integrable_const c) fun u => by
            rw [← he_upds u x' i y]
            exact hF_diff _ _ _
        _ = c := by simp
    have hmean_eq : ∫ z, F z ∂πn1 = ∫ x', g x' ∂πn := by
      rw [← hmp.integral_comp' F, integral_prod_symm _ hFe_int]
    let Φ : (Fin (n + 1) → E) → ℝ := fun x => Real.exp (lam * (F x - ∫ z, F z ∂πn1))
    have hΦ_bound : ∀ x, ‖Φ x‖ ≤ Real.exp (|lam| * (2 * M)) := fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ?_
      have hm_le : |∫ z, F z ∂πn1| ≤ M := by
        calc |∫ z, F z ∂πn1| ≤ ∫ z, |F z| ∂πn1 := abs_integral_le_integral_abs
          _ ≤ ∫ _ : Fin (n + 1) → E, M ∂πn1 :=
              integral_mono hF_int.abs (integrable_const M) hF_bound
          _ = M := by simp
      have hdiff_le : |F x - ∫ z, F z ∂πn1| ≤ 2 * M :=
        (abs_sub _ _).trans (by linarith [hF_bound x])
      calc lam * (F x - ∫ z, F z ∂πn1) ≤ |lam * (F x - ∫ z, F z ∂πn1)| := le_abs_self _
        _ = |lam| * |F x - ∫ z, F z ∂πn1| := abs_mul _ _
        _ ≤ |lam| * (2 * M) := mul_le_mul_of_nonneg_left hdiff_le (abs_nonneg _)
    have hΦ_meas : Measurable Φ :=
      Real.continuous_exp.measurable.comp (measurable_const.mul (hF_meas.sub measurable_const))
    have hΦ_int : Integrable Φ πn1 :=
      Integrable.of_bound hΦ_meas.aestronglyMeasurable _ (Filter.Eventually.of_forall hΦ_bound)
    have hΦe_int : Integrable (fun p : E × (Fin n → E) => Φ (e p)) (ν.prod πn) :=
      (hmp.integrable_comp_emb e.measurableEmbedding).mpr hΦ_int
    have hinner : ∀ x' : Fin n → E,
        ∫ u, Real.exp (lam * (F (e (u, x')) - g x')) ∂ν ≤ Real.exp (lam ^ 2 * c ^ 2 / 8) := fun x' => by
      let S : Set ℝ := Set.range (fun u => F (e (u, x')))
      have hSne : S.Nonempty := ⟨F (e (u₀, x')), u₀, rfl⟩
      have hSbddB : BddBelow S := ⟨-M, by rintro _ ⟨u, rfl⟩; exact (abs_le.mp (hF_bound _)).1⟩
      have hSbddA : BddAbove S := ⟨M, by rintro _ ⟨u, rfl⟩; exact (abs_le.mp (hF_bound _)).2⟩
      let L0 : ℝ := sInf S
      let U0 : ℝ := sSup S
      have hL_le : ∀ u, L0 ≤ F (e (u, x')) := fun u => csInf_le hSbddB ⟨u, rfl⟩
      have hU_le : ∀ u, F (e (u, x')) ≤ U0 := fun u => le_csSup hSbddA ⟨u, rfl⟩
      have hLU_le : L0 ≤ U0 := (hL_le u₀).trans (hU_le u₀)
      have hosc : U0 - L0 ≤ c := by
        have h1 : ∀ u₁ u₂ : E, F (e (u₁, x')) - F (e (u₂, x')) ≤ c := fun u₁ u₂ => by
          calc F (e (u₁, x')) - F (e (u₂, x')) ≤ |F (e (u₁, x')) - F (e (u₂, x'))| := le_abs_self _
            _ ≤ c := by rw [← he_upd0 u₁ u₂ x']; exact hF_diff _ _ _
        have hU_le2 : ∀ u₂, U0 ≤ F (e (u₂, x')) + c := fun u₂ =>
          csSup_le hSne (by rintro _ ⟨u₁, rfl⟩; linarith [h1 u₁ u₂])
        have h2 : U0 - c ≤ L0 := le_csInf hSne (by rintro _ ⟨u₂, rfl⟩; linarith [hU_le2 u₂])
        linarith
      have hslice_meas : Measurable (fun u => F (e (u, x')) - g x') :=
        (hF_meas.comp (e.measurable.comp (measurable_id.prodMk measurable_const))).sub measurable_const
      have hslice_int : Integrable (fun u => F (e (u, x'))) ν :=
        Integrable.of_bound (hF_meas.comp (e.measurable.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
          M (Filter.Eventually.of_forall fun u => hF_bound _)
      have hzero_slice : ∫ u, (F (e (u, x')) - g x') ∂ν = 0 := by
        rw [integral_sub hslice_int (integrable_const _), integral_const]
        simp [g]
      have hhoeff := hoeffding_interval ν (fun u => F (e (u, x')) - g x') hslice_meas
        (L0 - g x') (U0 - g x') lam (fun u => sub_le_sub_right (hL_le u) _)
        (fun u => sub_le_sub_right (hU_le u) _) (sub_le_sub_right hLU_le _) hzero_slice
      have hdiff_sq : (U0 - g x' - (L0 - g x')) ^ 2 ≤ c ^ 2 := by
        have : U0 - g x' - (L0 - g x') = U0 - L0 := by ring
        rw [this]
        exact pow_le_pow_left₀ (sub_nonneg.mpr hLU_le) hosc 2
      exact hhoeff.trans (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdiff_sq (sq_nonneg lam)) (by norm_num)))
    let Ψ : (Fin n → E) → ℝ := fun x' => Real.exp (lam * (g x' - ∫ z, g z ∂πn))
    have hΨ_meas : Measurable Ψ :=
      Real.continuous_exp.measurable.comp (measurable_const.mul (hg_meas.sub measurable_const))
    have hΨ_int : Integrable Ψ πn := by
      refine Integrable.of_bound hΨ_meas.aestronglyMeasurable (Real.exp (|lam| * (2 * M)))
        (Filter.Eventually.of_forall fun x' => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ?_
      have hm_le : |∫ z, g z ∂πn| ≤ M := by
        have hg_int : Integrable g πn :=
          Integrable.of_bound hg_meas.aestronglyMeasurable M (Filter.Eventually.of_forall hg_bound)
        calc |∫ z, g z ∂πn| ≤ ∫ z, |g z| ∂πn := abs_integral_le_integral_abs
          _ ≤ ∫ _ : Fin n → E, M ∂πn := integral_mono hg_int.abs (integrable_const M) hg_bound
          _ = M := by simp
      calc lam * (g x' - ∫ z, g z ∂πn) ≤ |lam * (g x' - ∫ z, g z ∂πn)| := le_abs_self _
        _ = |lam| * |g x' - ∫ z, g z ∂πn| := abs_mul _ _
        _ ≤ |lam| * (2 * M) := mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith [hg_bound x'])) (abs_nonneg _)
    have hih := ih c M lam hc hM g hg_meas hg_bound hg_diff
    calc ∫ x, Φ x ∂πn1
        = ∫ p, Φ (e p) ∂(ν.prod πn) := (hmp.integral_comp' Φ).symm
      _ = ∫ x', (∫ u, Φ (e (u, x')) ∂ν) ∂πn := integral_prod_symm _ hΦe_int
      _ = ∫ x', (∫ u, Real.exp (lam * (F (e (u, x')) - g x')) ∂ν) * Ψ x' ∂πn := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x' => ?_)
          dsimp only
          symm
          rw [← integral_mul_const]
          refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
          dsimp [Φ, Ψ]
          rw [hmean_eq, ← Real.exp_add]
          congr 1; ring
      _ ≤ ∫ x', Real.exp (lam ^ 2 * c ^ 2 / 8) * Ψ x' ∂πn := by
          refine integral_mono ?_ (hΨ_int.const_mul _) fun x' =>
            mul_le_mul_of_nonneg_right (hinner x') (Real.exp_pos _).le
          have hmeas_fun : Measurable (fun x' => ∫ u, Real.exp (lam * (F (e (u, x')) - g x')) ∂ν) := by
            have hjoint : Measurable (fun p : E × (Fin n → E) =>
                Real.exp (lam * (F (e p) - g p.2))) :=
              Real.continuous_exp.measurable.comp (measurable_const.mul
                ((hF_meas.comp e.measurable).sub (hg_meas.comp measurable_snd)))
            exact hjoint.stronglyMeasurable.integral_prod_left'.measurable
          refine Integrable.of_bound (hmeas_fun.mul hΨ_meas).aestronglyMeasurable
            (Real.exp (|lam| * (2 * M))) (Filter.Eventually.of_forall fun x' => ?_)
          have hnn : 0 ≤ (∫ u, Real.exp (lam * (F (e (u, x')) - g x')) ∂ν) * Ψ x' :=
            mul_nonneg (integral_nonneg fun _ => (Real.exp_pos _).le) (Real.exp_pos _).le
          rw [Real.norm_eq_abs, abs_of_nonneg hnn]
          have hrew : (∫ u, Real.exp (lam * (F (e (u, x')) - g x')) ∂ν) * Ψ x' =
              ∫ u, Φ (e (u, x')) ∂ν := by
            rw [← integral_mul_const]
            refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
            dsimp [Φ, Ψ]; rw [hmean_eq, ← Real.exp_add]; congr 1; ring
          rw [hrew]
          calc ∫ u, Φ (e (u, x')) ∂ν ≤ ∫ _ : E, Real.exp (|lam| * (2 * M)) ∂ν := by
                refine integral_mono ?_ (integrable_const _) fun u => ?_
                · exact Integrable.of_bound (hΦ_meas.comp (e.measurable.comp
                    (measurable_id.prodMk measurable_const))).aestronglyMeasurable
                    (Real.exp (|lam| * (2 * M))) (Filter.Eventually.of_forall fun u => hΦ_bound _)
                · calc Φ (e (u, x')) ≤ |Φ (e (u, x'))| := le_abs_self _
                    _ = ‖Φ (e (u, x'))‖ := (Real.norm_eq_abs _).symm
                    _ ≤ Real.exp (|lam| * (2 * M)) := hΦ_bound (e (u, x'))
            _ = Real.exp (|lam| * (2 * M)) := by simp
      _ = Real.exp (lam ^ 2 * c ^ 2 / 8) * ∫ x', Ψ x' ∂πn := integral_const_mul _ _
      _ ≤ Real.exp (lam ^ 2 * c ^ 2 / 8) * Real.exp ((n : ℝ) * lam ^ 2 * c ^ 2 / 8) :=
          mul_le_mul_of_nonneg_left hih (Real.exp_pos _).le
      _ = Real.exp (((n + 1 : ℕ) : ℝ) * lam ^ 2 * c ^ 2 / 8) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring

private lemma sample_sq_mean_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d K : ℕ} (hK : 1 ≤ K)
    (w : Fin K → Ω → EuclideanSpace ℝ (Fin d))
    (hmeas : ∀ k, Measurable (w k)) (hind : iIndepFun w μ)
    (hident : ∀ k k', IdentDistrib (w k) (w k') μ μ)
    {C : ℝ} (hC0 : 0 < C) (hbound : ∀ k ω, ‖w k ω‖ ≤ C) :
    let m : EuclideanSpace ℝ (Fin d) := ∫ ω', (1 / (K : ℝ)) • ∑ k, w k ω' ∂μ
    ∫ ω, ‖(1 / (K : ℝ)) • ∑ k, (w k ω - m)‖ ^ 2 ∂μ ≤ C ^ 2 / K := by
  intro m
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hw_int : ∀ k, Integrable (w k) μ := fun k =>
    Integrable.of_bound (hmeas k).aestronglyMeasurable C (Filter.Eventually.of_forall (hbound k))
  have hm_eq : ∀ k, ∫ ω', w k ω' ∂μ = m := fun k => by
    have hsame : ∀ k', ∫ ω', w k' ω' ∂μ = ∫ ω', w k ω' ∂μ := fun k' =>
      (hident k' k).integral_eq
    dsimp [m]
    rw [integral_smul, integral_finsetSum _ (fun k' _ => hw_int k')]
    simp_rw [hsame]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ K,
      smul_smul, one_div_mul_cancel hK_pos.ne', one_smul]
  have hcross0 : ∀ j k : Fin K, j ≠ k →
      ∫ ω, @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (w j ω - m) (w k ω - m) ∂μ = 0 := by
    intro j k hjk
    have hinner_eq : ∀ ω, @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (w j ω - m) (w k ω - m) =
        ∑ i : Fin d, (w j ω - m) i * (w k ω - m) i := fun ω => by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.inner_apply]
    simp_rw [hinner_eq]
    have hcoord_int : ∀ i : Fin d, Integrable (fun ω => (w j ω - m) i * (w k ω - m) i) μ := fun i => by
      have hi2 : Integrable (fun ω => (w k ω - m) i) μ := by
        have hcomp : Continuous (fun v : EuclideanSpace ℝ (Fin d) => v i) := PiLp.continuous_apply 2 _ i
        exact Integrable.of_bound (hcomp.measurable.comp ((hmeas k).sub measurable_const)).aestronglyMeasurable
          (C + ‖m‖) (Filter.Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs]
            exact (PiLp.norm_apply_le (w k ω - m) i).trans ((norm_sub_le _ _).trans (by gcongr; exact hbound k ω)))
      have hi1_bd : ∀ ω, ‖(w j ω - m) i‖ ≤ C + ‖m‖ := fun ω => by
        rw [Real.norm_eq_abs]
        exact (PiLp.norm_apply_le (w j ω - m) i).trans ((norm_sub_le _ _).trans (by gcongr; exact hbound j ω))
      exact hi2.bdd_mul ((PiLp.continuous_apply 2 _ i).measurable.comp ((hmeas j).sub measurable_const)).aestronglyMeasurable
        (Filter.Eventually.of_forall hi1_bd)
    rw [integral_finsetSum _ (fun i _ => hcoord_int i)]
    refine Finset.sum_eq_zero fun i _ => ?_
    let pr : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
    have hind_jk : IndepFun (fun ω => (w j ω - m) i) (fun ω => (w k ω - m) i) μ := by
      have hind0 : IndepFun (w j) (w k) μ := hind.indepFun hjk
      have hmp : Measurable (fun v : EuclideanSpace ℝ (Fin d) => (v - m) i) :=
        (PiLp.continuous_apply 2 _ i).measurable.comp (measurable_id.sub measurable_const)
      exact hind0.comp hmp hmp
    have hi_int : ∀ l, Integrable (fun ω => (w l ω - m) i) μ := fun l =>
      pr.integrable_comp ((hw_int l).sub (integrable_const m))
    have hmean0 : ∀ l, ∫ ω, (w l ω - m) i ∂μ = 0 := fun l => by
      have hcomm : ∫ ω, pr (w l ω - m) ∂μ = pr (∫ ω, (w l ω - m) ∂μ) :=
        pr.integral_comp_comm ((hw_int l).sub (integrable_const m))
      have hint_zero : ∫ ω, (w l ω - m) ∂μ = 0 := by
        rw [integral_sub (hw_int l) (integrable_const m), integral_const, hm_eq l]
        simp
      simpa [pr, hint_zero] using hcomm
    change ∫ a, ((fun ω => (w j ω - m) i) * (fun ω => (w k ω - m) i)) a ∂μ = 0
    rw [hind_jk.integral_mul_eq_mul_integral (hi_int j).aestronglyMeasurable (hi_int k).aestronglyMeasurable,
      hmean0 j, zero_mul]
  have hdiag_le : ∀ k : Fin K, ∫ ω, ‖w k ω - m‖ ^ 2 ∂μ ≤ C ^ 2 := fun k => by
    have hnorm2_int : Integrable (fun ω => ‖w k ω‖ ^ 2) μ :=
      Integrable.of_bound ((hmeas k).norm.pow_const 2).aestronglyMeasurable (C ^ 2)
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hbound k ω) 2)
    have hcross_int : Integrable (fun ω => 2 * @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (w k ω) m) μ := by
      let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ m
      have hL_eq : ∀ ω, 2 * @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (w k ω) m = 2 * L (w k ω) := fun ω => by
        dsimp [L]; simp [real_inner_comm]
      simp_rw [hL_eq]
      exact (L.integrable_comp (hw_int k)).const_mul 2
    have hcross_val : ∫ ω, 2 * @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (w k ω) m ∂μ = 2 * ‖m‖ ^ 2 := by
      let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ m
      have hL_eq : ∀ ω, 2 * @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (w k ω) m = 2 * L (w k ω) := fun ω => by
        simp [L, real_inner_comm]
      simp_rw [hL_eq]
      rw [integral_const_mul, L.integral_comp_comm (hw_int k), hm_eq k]
      simp [L]
    have hexpand : ∀ ω, ‖w k ω - m‖ ^ 2 =
        ‖w k ω‖ ^ 2 - 2 * @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (w k ω) m + ‖m‖ ^ 2 := fun ω => by
      rw [norm_sub_sq_real]
    simp_rw [hexpand]
    have h12 : Integrable (fun ω => ‖w k ω‖ ^ 2 - 2 * @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (w k ω) m) μ :=
      hnorm2_int.sub hcross_int
    rw [integral_add h12 (integrable_const _), integral_sub hnorm2_int hcross_int, hcross_val,
      integral_const]
    simp only [smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
    have hnorm2_le : ∫ ω, ‖w k ω‖ ^ 2 ∂μ ≤ C ^ 2 := by
      calc ∫ ω, ‖w k ω‖ ^ 2 ∂μ ≤ ∫ _ : Ω, C ^ 2 ∂μ :=
            integral_mono hnorm2_int (integrable_const _) fun ω =>
              pow_le_pow_left₀ (norm_nonneg _) (hbound k ω) 2
        _ = C ^ 2 := by simp
    linarith [sq_nonneg ‖m‖]
  have hnorm_sum : ∀ ω, ‖(1 / (K : ℝ)) • ∑ k, (w k ω - m)‖ ^ 2 =
      (1 / (K : ℝ)) ^ 2 * ∑ j : Fin K, ∑ k : Fin K,
        @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (w j ω - m) (w k ω - m) := fun ω => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hK_pos), mul_pow,
      ← real_inner_self_eq_norm_sq]
    congr 1
    rw [sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_sum]
  simp_rw [hnorm_sum, integral_const_mul]
  have hint_jk : ∀ j k : Fin K,
      Integrable (fun ω => @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (w j ω - m) (w k ω - m)) μ :=
    fun j k => by
      refine Integrable.of_bound
        ((((hmeas j).sub measurable_const).inner ((hmeas k).sub measurable_const)).aestronglyMeasurable)
        ((C + ‖m‖) ^ 2) (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs]
      calc |@inner ℝ (EuclideanSpace ℝ (Fin d)) _ (w j ω - m) (w k ω - m)|
          ≤ ‖w j ω - m‖ * ‖w k ω - m‖ := abs_real_inner_le_norm _ _
        _ ≤ (C + ‖m‖) * (C + ‖m‖) := mul_le_mul ((norm_sub_le _ _).trans (by gcongr; exact hbound j ω))
            ((norm_sub_le _ _).trans (by gcongr; exact hbound k ω)) (norm_nonneg _) (by positivity)
        _ = (C + ‖m‖) ^ 2 := (sq _).symm
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hint_jk j k]
  simp_rw [integral_finsetSum _ fun k _ => hint_jk _ k]
  have hsum_eq : ∑ j : Fin K, ∑ k : Fin K,
      ∫ ω, @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (w j ω - m) (w k ω - m) ∂μ =
      ∑ k : Fin K, ∫ ω, ‖w k ω - m‖ ^ 2 ∂μ := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · simp_rw [real_inner_self_eq_norm_sq]
    · intro k _ hkj; exact hcross0 j k hkj.symm
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hsum_eq]
  have hsum_le : ∑ k : Fin K, ∫ ω, ‖w k ω - m‖ ^ 2 ∂μ ≤ K * C ^ 2 := by
    calc ∑ k : Fin K, ∫ ω, ‖w k ω - m‖ ^ 2 ∂μ ≤ ∑ _ : Fin K, C ^ 2 :=
          Finset.sum_le_sum fun k _ => hdiag_le k
      _ = K * C ^ 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc (1 / (K : ℝ)) ^ 2 * ∑ k : Fin K, ∫ ω, ‖w k ω - m‖ ^ 2 ∂μ
      ≤ (1 / (K : ℝ)) ^ 2 * (K * C ^ 2) := mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
    _ = C ^ 2 / K := by field_simp [hK_pos.ne']

private lemma tail_bound_pi {E : Type*} [MeasurableSpace E] (ν : Measure E)
    [IsProbabilityMeasure ν] (K : ℕ) (hK : 1 ≤ K) (C M δ : ℝ) (hC0 : 0 < C) (hM : 0 ≤ M)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (f : (Fin K → E) → ℝ)
    (hf_meas : Measurable f) (hf_bound : ∀ x, |f x| ≤ M)
    (hf_diff : ∀ x i y, |f (Function.update x i y) - f x| ≤ 2 * C / K) :
    Measure.pi (fun _ : Fin K => ν)
        {x | C / Real.sqrt K * Real.sqrt (2 * Real.log (1 / δ)) ≤
          f x - ∫ z, f z ∂Measure.pi (fun _ : Fin K => ν)} ≤ ENNReal.ofReal δ := by
  let π := Measure.pi (fun _ : Fin K => ν)
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  let s : ℝ := C / Real.sqrt K * Real.sqrt (2 * Real.log (1 / δ))
  have hs_pos : 0 < s :=
    mul_pos (div_pos hC0 (Real.sqrt_pos.mpr hK_pos))
      (Real.sqrt_pos.mpr (mul_pos (by norm_num) (Real.log_pos (one_lt_one_div hδ0 hδ1))))
  let lam : ℝ := (K : ℝ) * s / C ^ 2
  have hlam_pos : 0 < lam := div_pos (mul_pos hK_pos hs_pos) (sq_pos_of_pos hC0)
  have hmgf := mcdiarmid_pi ν K (2 * C / K) M lam (by positivity) hM f hf_meas hf_bound hf_diff
  have hf_int : Integrable f π :=
    Integrable.of_bound hf_meas.aestronglyMeasurable M (Filter.Eventually.of_forall hf_bound)
  let μ_f : (Fin K → E) → ℝ := fun x => Real.exp (lam * (f x - ∫ z, f z ∂π))
  have hμf_int : Integrable μ_f π := by
    refine Integrable.of_bound
      (Real.continuous_exp.measurable.comp (measurable_const.mul (hf_meas.sub measurable_const))).aestronglyMeasurable
      (Real.exp (lam * (2 * M))) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hlam_pos.le)
    have hm_le : |∫ z, f z ∂π| ≤ M := by
      calc |∫ z, f z ∂π| ≤ ∫ z, |f z| ∂π := abs_integral_le_integral_abs
        _ ≤ ∫ _ : Fin K → E, M ∂π := integral_mono hf_int.abs (integrable_const _) hf_bound
        _ = M := by simp
    linarith [(abs_le.mp (hf_bound x)).2, (abs_le.mp hm_le).1]
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le) hμf_int (Real.exp (lam * s))
  have hpi_tail : π.real {x | s ≤ f x - ∫ z, f z ∂π} ≤ δ := by
    have hsub : {x | s ≤ f x - ∫ z, f z ∂π} ⊆ {x | Real.exp (lam * s) ≤ μ_f x} := fun x hx =>
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hlam_pos.le)
    have hm1 : Real.exp (lam * s) * π.real {x | s ≤ f x - ∫ z, f z ∂π} ≤
        Real.exp ((K : ℝ) * lam ^ 2 * (2 * C / K) ^ 2 / 8) :=
      calc Real.exp (lam * s) * π.real {x | s ≤ f x - ∫ z, f z ∂π}
          ≤ Real.exp (lam * s) * π.real {x | Real.exp (lam * s) ≤ μ_f x} :=
            mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le
        _ ≤ ∫ x, μ_f x ∂π := hmarkov
        _ ≤ Real.exp ((K : ℝ) * lam ^ 2 * (2 * C / K) ^ 2 / 8) := hmgf
    have hdiv : π.real {x | s ≤ f x - ∫ z, f z ∂π} ≤
        Real.exp ((K : ℝ) * lam ^ 2 * (2 * C / K) ^ 2 / 8 - lam * s) := by
      have h1 : π.real {x | s ≤ f x - ∫ z, f z ∂π} ≤
          Real.exp ((K : ℝ) * lam ^ 2 * (2 * C / K) ^ 2 / 8) / Real.exp (lam * s) :=
        (le_div_iff₀ (Real.exp_pos (lam * s))).mpr (by rwa [mul_comm])
      rwa [← Real.exp_sub] at h1
    have hid_d : (K : ℝ) * lam ^ 2 * (2 * C / K) ^ 2 / 8 - lam * s = -Real.log (1 / δ) := by
      have hs_sq : s ^ 2 = C ^ 2 / K * (2 * Real.log (1 / δ)) := by
        dsimp [s]
        rw [mul_pow, div_pow, Real.sq_sqrt hK_pos.le,
          Real.sq_sqrt (mul_pos (by norm_num) (Real.log_pos (one_lt_one_div hδ0 hδ1))).le]
      dsimp [lam]
      calc (K : ℝ) * ((K : ℝ) * s / C ^ 2) ^ 2 * (2 * C / K) ^ 2 / 8 - (K : ℝ) * s / C ^ 2 * s
          = -((K : ℝ) * s ^ 2 / (2 * C ^ 2)) := by field_simp [hK_pos.ne', hC0.ne']; ring
        _ = -((K : ℝ) * (C ^ 2 / K * (2 * Real.log (1 / δ))) / (2 * C ^ 2)) := by rw [hs_sq]
        _ = -Real.log (1 / δ) := by field_simp [hK_pos.ne', hC0.ne']
    rw [hid_d, one_div, Real.log_inv, neg_neg, Real.exp_log hδ0] at hdiv
    exact hdiv
  have hlt_top : π {x | s ≤ f x - ∫ z, f z ∂π} ≠ ⊤ := measure_ne_top π _
  rw [← ENNReal.ofReal_toReal hlt_top]
  exact ENNReal.ofReal_le_ofReal hpi_tail

private lemma sq_mean_to_mean {α : Type*} [MeasurableSpace α] (π : Measure α)
    [IsProbabilityMeasure π] (f : α → ℝ) (hf_int : Integrable f π)
    (hf2_int : Integrable (fun x => (f x) ^ 2) π) {C : ℝ} (hC0 : 0 ≤ C) {K : ℕ}
    (hf2_le : ∫ x, (f x) ^ 2 ∂π ≤ C ^ 2 / K) :
    ∫ x, f x ∂π ≤ C / Real.sqrt K := by
  have hvar_nonneg : 0 ≤ ∫ x, (f x - ∫ z, f z ∂π) ^ 2 ∂π :=
    integral_nonneg fun _ => sq_nonneg _
  have hvar_eq : ∫ x, (f x - ∫ z, f z ∂π) ^ 2 ∂π =
      (∫ x, (f x) ^ 2 ∂π) - (∫ z, f z ∂π) ^ 2 := by
    have hexp : ∀ x, (f x - ∫ z, f z ∂π) ^ 2 =
        (f x) ^ 2 - 2 * (∫ z, f z ∂π) * f x + (∫ z, f z ∂π) ^ 2 := fun x => by ring
    simp_rw [hexp]
    have h2f : Integrable (fun x => 2 * (∫ z, f z ∂π) * f x) π := by
      simpa [mul_assoc] using hf_int.const_mul (2 * ∫ z, f z ∂π)
    have h12 : Integrable (fun x => (f x) ^ 2 - 2 * (∫ z, f z ∂π) * f x) π :=
      hf2_int.sub h2f
    have hint_2f : ∫ x, 2 * (∫ z, f z ∂π) * f x ∂π = 2 * (∫ z, f z ∂π) * ∫ x, f x ∂π := by
      simpa [mul_assoc] using integral_const_mul (2 * ∫ z, f z ∂π) f
    rw [integral_add h12 (integrable_const _), integral_sub hf2_int h2f, hint_2f, integral_const,
      smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
    ring
  have hsq_le : (∫ z, f z ∂π) ^ 2 ≤ C ^ 2 / K := by linarith
  have hsqrt_le : ∫ z, f z ∂π ≤ Real.sqrt (C ^ 2 / K) :=
    Real.le_sqrt_of_sq_le hsq_le
  rwa [Real.sqrt_div (sq_nonneg C), Real.sqrt_sq hC0] at hsqrt_le

private noncomputable def sampleProj (d : ℕ) (C : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  if ‖v‖ ≤ C then v else 0

private noncomputable def sampleNorm (d K : ℕ) (C : ℝ) (m : EuclideanSpace ℝ (Fin d))
    (x : Fin K → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖(1 / (K : ℝ)) • ∑ k, sampleProj d C (x k) - m‖

private lemma sampleNorm_props {d K : ℕ} (hK : 1 ≤ K) {C : ℝ} (hC0 : 0 < C)
    (m : EuclideanSpace ℝ (Fin d)) :
    Measurable (sampleNorm d K C m) ∧
    (∀ x, |sampleNorm d K C m x| ≤ C + ‖m‖) ∧
    (∀ x i y, |sampleNorm d K C m (Function.update x i y) - sampleNorm d K C m x| ≤ 2 * C / K) := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hproj_meas : Measurable (sampleProj d C) :=
    Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_id measurable_const
  have hproj_bound : ∀ v, ‖sampleProj d C v‖ ≤ C := fun v => by
    dsimp [sampleProj]; split_ifs with hv; exact hv; rw [norm_zero]; exact hC0.le
  refine ⟨?_, ?_, ?_⟩
  · exact (((Finset.measurable_fun_sum Finset.univ fun k _ =>
      hproj_meas.comp (measurable_pi_apply k)).const_smul (1 / (K : ℝ))).sub_const m).norm
  · intro x
    dsimp [sampleNorm]
    rw [abs_of_nonneg (norm_nonneg _)]
    calc ‖(1 / (K : ℝ)) • ∑ k, sampleProj d C (x k) - m‖
        ≤ ‖(1 / (K : ℝ)) • ∑ k, sampleProj d C (x k)‖ + ‖m‖ := norm_sub_le _ _
      _ ≤ (1 / (K : ℝ)) * ∑ k, ‖sampleProj d C (x k)‖ + ‖m‖ := by
          gcongr
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hK_pos)]
          exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (one_div_pos.mpr hK_pos).le
      _ ≤ (1 / (K : ℝ)) * ∑ _ : Fin K, C + ‖m‖ := by gcongr; exact hproj_bound _
      _ = C + ‖m‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc, one_div_mul_cancel hK_pos.ne', one_mul]
  · intro x i y
    dsimp [sampleNorm]
    calc |‖(1 / (K : ℝ)) • ∑ k, sampleProj d C (Function.update x i y k) - m‖ -
            ‖(1 / (K : ℝ)) • ∑ k, sampleProj d C (x k) - m‖|
        ≤ ‖((1 / (K : ℝ)) • ∑ k, sampleProj d C (Function.update x i y k) - m) -
            ((1 / (K : ℝ)) • ∑ k, sampleProj d C (x k) - m)‖ := abs_norm_sub_norm_le _ _
      _ = ‖(1 / (K : ℝ)) • (sampleProj d C y - sampleProj d C (x i))‖ := by
          congr 1
          rw [sub_sub_sub_cancel_right, ← smul_sub, ← Finset.sum_sub_distrib,
            Finset.sum_eq_single i]
          · simp
          · intro k _ hk; simp [Function.update_of_ne hk]
          · intro hi; exact absurd (Finset.mem_univ i) hi
      _ = (1 / (K : ℝ)) * ‖sampleProj d C y - sampleProj d C (x i)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hK_pos)]
      _ ≤ (1 / (K : ℝ)) * (‖sampleProj d C y‖ + ‖sampleProj d C (x i)‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (one_div_pos.mpr hK_pos).le
      _ ≤ (1 / (K : ℝ)) * (C + C) := by
          gcongr; exact hproj_bound y; exact hproj_bound (x i)
      _ = 2 * C / K := by ring

theorem solution {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d K : ℕ} (hK : 1 ≤ K) (w : Fin K → Ω → EuclideanSpace ℝ (Fin d))
    (hmeas : ∀ k, Measurable (w k)) (hind : iIndepFun w μ)
    (hident : ∀ k k', IdentDistrib (w k) (w k') μ μ)
    (C : ℝ) (hbound : ∀ k ω, ‖w k ω‖ ≤ C) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ENNReal.ofReal (1 - δ) ≤
      μ {ω | ‖(1 / (K : ℝ)) • ∑ k, w k ω - ∫ ω', (1 / (K : ℝ)) • ∑ k, w k ω' ∂μ‖ ≤
        C / Real.sqrt K * (1 + Real.sqrt (2 * Real.log (1 / δ)))} := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  obtain ⟨ω₀, _⟩ : (Set.univ : Set Ω).Nonempty := Set.nonempty_iff_ne_empty.mpr (fun h => by
    have hμ := measure_univ (μ := μ)
    rw [h, measure_empty] at hμ
    exact zero_ne_one hμ)
  rcases le_or_gt C 0 with hC0 | hC0
  · have hw0 : ∀ k ω, w k ω = 0 := fun k ω => by
      have hnorm : ‖w k ω‖ ≤ 0 := (hbound k ω).trans hC0
      exact norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg _))
    have hzero_vec : ∀ ω, (1 / (K : ℝ)) • ∑ k, w k ω - ∫ ω', (1 / (K : ℝ)) • ∑ k, w k ω' ∂μ = 0 := fun ω => by
      simp only [hw0, Finset.sum_const_zero, smul_zero, integral_zero, sub_self]
    have hset : {ω | ‖(1 / (K : ℝ)) • ∑ k, w k ω - ∫ ω', (1 / (K : ℝ)) • ∑ k, w k ω' ∂μ‖ ≤
        C / Real.sqrt K * (1 + Real.sqrt (2 * Real.log (1 / δ)))} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, hzero_vec ω, norm_zero]
      have hC_ge0 : 0 ≤ C := (norm_nonneg (w ⟨0, hK⟩ ω₀)).trans (hbound ⟨0, hK⟩ ω₀)
      have hCeq0 : C = 0 := le_antisymm hC0 hC_ge0
      rw [hCeq0]; norm_num
    rw [hset, measure_univ]
    exact ENNReal.ofReal_le_one.mpr (by linarith)
  let k0 : Fin K := ⟨0, hK⟩
  let ν : Measure (EuclideanSpace ℝ (Fin d)) := μ.map (w k0)
  have hν_prob : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (hmeas k0).aemeasurable
  let π : Measure (Fin K → EuclideanSpace ℝ (Fin d)) := Measure.pi (fun _ => ν)
  have hmap_pi : μ.map (fun ω k => w k ω) = π := by
    rw [hind.map_fun_eq_pi_map (fun k => (hmeas k).aemeasurable)]
    congr 1
    funext k
    exact (hident k k0).map_eq
  let m : EuclideanSpace ℝ (Fin d) := ∫ ω', (1 / (K : ℝ)) • ∑ k, w k ω' ∂μ
  obtain ⟨hf_meas, hf_bound, hf_diff⟩ := sampleNorm_props hK hC0 m
  have hw_meas_pi : Measurable (fun ω k => w k ω) := measurable_pi_lambda _ hmeas
  have hproj_w : ∀ k ω, sampleProj d C (w k ω) = w k ω := fun k ω => by
    dsimp [sampleProj]; rw [if_pos (hbound k ω)]
  have hf_comp : ∀ ω, sampleNorm d K C m (fun k => w k ω) = ‖(1 / (K : ℝ)) • ∑ k, w k ω - m‖ := fun ω => by
    dsimp [sampleNorm]; simp_rw [hproj_w]
  have hf_int : Integrable (sampleNorm d K C m) π :=
    Integrable.of_bound hf_meas.aestronglyMeasurable (C + ‖m‖) (Filter.Eventually.of_forall hf_bound)
  have hf2_int : Integrable (fun x => (sampleNorm d K C m x) ^ 2) π :=
    Integrable.of_bound (hf_meas.pow_const 2).aestronglyMeasurable ((C + ‖m‖) ^ 2)
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (sampleNorm d K C m x)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hf_bound x) 2)
  have hf2_eq_mu : ∫ x, (sampleNorm d K C m x) ^ 2 ∂π =
      ∫ ω, ‖(1 / (K : ℝ)) • ∑ k, (w k ω - m)‖ ^ 2 ∂μ := by
    rw [← hmap_pi, integral_map hw_meas_pi.aemeasurable (hf_meas.pow_const 2).aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    dsimp only
    rw [hf_comp ω]
    congr 2
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ K, smul_sub, smul_smul, one_div_mul_cancel hK_pos.ne', one_smul]
  have hf2_le : ∫ x, (sampleNorm d K C m x) ^ 2 ∂π ≤ C ^ 2 / K :=
    hf2_eq_mu ▸ sample_sq_mean_le hK w hmeas hind hident hC0 hbound
  have hmean_f_le : ∫ x, sampleNorm d K C m x ∂π ≤ C / Real.sqrt K :=
    sq_mean_to_mean π (sampleNorm d K C m) hf_int hf2_int hC0.le hf2_le
  have hpi_enn : π {x | C / Real.sqrt K * Real.sqrt (2 * Real.log (1 / δ)) ≤
      sampleNorm d K C m x - ∫ z, sampleNorm d K C m z ∂π} ≤ ENNReal.ofReal δ :=
    tail_bound_pi ν K hK C (C + ‖m‖) δ hC0 (by positivity) hδ0 hδ1 (sampleNorm d K C m) hf_meas hf_bound hf_diff
  let s : ℝ := C / Real.sqrt K * Real.sqrt (2 * Real.log (1 / δ))
  let Good : Set Ω := {ω | ‖(1 / (K : ℝ)) • ∑ k, w k ω - m‖ ≤
      C / Real.sqrt K * (1 + Real.sqrt (2 * Real.log (1 / δ)))}
  have hGood_meas : MeasurableSet Good :=
    measurableSet_le
      (((Finset.measurable_fun_sum Finset.univ fun k _ => hmeas k).const_smul (1 / (K : ℝ))).sub_const m).norm
      measurable_const
  have hcompl_sub : Goodᶜ ⊆ (fun ω k => w k ω) ⁻¹' {x | s ≤ sampleNorm d K C m x - ∫ z, sampleNorm d K C m z ∂π} := by
    intro ω hω
    simp only [Good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [hf_comp ω]
    have hrhs_eq : C / Real.sqrt K * (1 + Real.sqrt (2 * Real.log (1 / δ))) = C / Real.sqrt K + s := by
      dsimp [s]; ring
    linarith
  have hcompl_le : μ Goodᶜ ≤ ENNReal.ofReal δ := by
    have hTail_meas : MeasurableSet
        {x | s ≤ sampleNorm d K C m x - ∫ z, sampleNorm d K C m z ∂π} :=
      measurableSet_le measurable_const (hf_meas.sub_const _)
    calc μ Goodᶜ ≤ μ ((fun ω k => w k ω) ⁻¹' {x | s ≤ sampleNorm d K C m x - ∫ z, sampleNorm d K C m z ∂π}) :=
          measure_mono hcompl_sub
      _ = π {x | s ≤ sampleNorm d K C m x - ∫ z, sampleNorm d K C m z ∂π} := by
          rw [← hmap_pi]
          exact (Measure.map_apply hw_meas_pi (by rwa [hmap_pi])).symm
      _ ≤ ENNReal.ofReal δ := hpi_enn
  rw [prob_compl_eq_one_sub hGood_meas] at hcompl_le
  have hμ_ge : 1 - ENNReal.ofReal δ ≤ μ Good := by
    rw [tsub_le_iff_right] at hcompl_le ⊢
    rwa [add_comm]
  calc ENNReal.ofReal (1 - δ) = ENNReal.ofReal 1 - ENNReal.ofReal δ := ENNReal.ofReal_sub 1 hδ0.le
    _ = 1 - ENNReal.ofReal δ := by simp
    _ ≤ μ Good := hμ_ge
