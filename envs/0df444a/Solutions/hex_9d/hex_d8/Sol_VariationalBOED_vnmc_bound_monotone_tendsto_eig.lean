-- Prove2me | solution 1 for VariationalBOED.vnmc_bound_monotone_tendsto_eig
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:08:35.922797+00:00
-- url     : https://prove2.me/submissions/66a2f2d2-1cee-464c-b477-ac49ca27ddc6

import Mathlib
import Definitions.hex_f2.hex_54.Def_VariationalBOED_Basic

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology
open scoped ENNReal

namespace VariationalBOED

theorem _root_.solution {Th Y : Type*} [MeasurableSpace Th] [MeasurableSpace Y]
    (nuT : Measure Th) (nuY : Measure Y) [SigmaFinite nuT] [SigmaFinite nuY]
    (p : Th → ℝ) (lik : Th → Y → ℝ) (hM : IsModel nuT nuY p lik)
    (qv : Y → Th → ℝ) (hq : IsValidVNMCProposal nuT p lik qv)
    (hEIG : Integrable (eigIntegrand nuT p lik) (jointLaw nuT nuY p lik))
    (hU1 : Integrable (vnmcIntegrand p lik qv 1) (vnmcLaw nuT nuY p lik qv 1)) :
    Tendsto (fun L : ℕ => vnmcBound nuT nuY p lik qv L) atTop (𝓝 (eig nuT nuY p lik)) ∧
    (∀ L : ℕ, 1 ≤ L → eig nuT nuY p lik ≤ vnmcBound nuT nuY p lik qv L) ∧
    (∀ L₁ L₂ : ℕ, 1 ≤ L₁ → L₁ ≤ L₂ →
      vnmcBound nuT nuY p lik qv L₂ ≤ vnmcBound nuT nuY p lik qv L₁) := by
  classical
  let j (z : Th × Y) := p z.1 * lik z.1 z.2
  let m := marginal nuT p lik
  let J := jointLaw nuT nuY p lik
  let M := densMeasure nuY m
  have hj : Measurable j := (hM.1.1.comp measurable_fst).mul hM.2.1
  have j0 (z) : 0 ≤ j z := mul_nonneg (hM.1.2.1 _) (hM.2.2.1 _ _)
  have hm : Measurable m := hj.stronglyMeasurable.integral_prod_left'.measurable
  have m0 (y) : 0 ≤ m y := integral_nonneg fun θ => j0 (θ,y)
  have jmass (θ) : (∫ y, j (θ,y) ∂nuY) = p θ := by
    simp [j, integral_const_mul, hM.2.2.2 θ]
  have ji : Integrable j (nuT.prod nuY) := by
    apply (integrable_prod_iff hj.aestronglyMeasurable).2
    constructor
    · exact ae_of_all _ fun θ => (Integrable.of_integral_ne_zero (by rw [hM.2.2.2 θ]; norm_num)).const_mul (p θ)
    · simp_rw [Real.norm_eq_abs, abs_of_nonneg (j0 _), jmass]
      exact Integrable.of_integral_ne_zero (by rw [hM.1.2.2]; norm_num)
  have mi : Integrable m nuY := ji.integral_prod_right
  have mone : (∫ y, m y ∂nuY) = 1 := by
    change (∫ y, ∫ θ, j (θ,y) ∂nuT ∂nuY) = 1
    rw [← integral_prod_symm _ ji, integral_prod _ ji]
    simpa only [jmass] using hM.1.2.2
  have proj : J.map Prod.snd = M := by
    apply Measure.ext_of_lintegral
    intro g hg
    change (∫⁻ y, g y ∂(jointLaw nuT nuY p lik).map Prod.snd) = _
    rw [lintegral_map hg measurable_snd]
    change (∫⁻ z, g z.2 ∂(nuT.prod nuY).withDensity (fun z => ENNReal.ofReal (j z))) =
      ∫⁻ y, g y ∂nuY.withDensity (fun y => ENNReal.ofReal (m y))
    have hg2 : Measurable (fun z : Th × Y => g z.2) := hg.comp measurable_snd
    rw [lintegral_withDensity_eq_lintegral_mul _ hj.ennreal_ofReal hg2,
      lintegral_withDensity_eq_lintegral_mul _ hm.ennreal_ofReal hg,
      lintegral_prod_symm _ ((hj.ennreal_ofReal.mul hg2).aemeasurable)]
    apply lintegral_congr_ae
    filter_upwards [ji.prod_left_ae] with y hy
    simp only [Pi.mul_apply]
    have hsect : Measurable (fun θ => ENNReal.ofReal (j (θ,y))) := hj.ennreal_ofReal.comp (measurable_id.prodMk measurable_const)
    rw [lintegral_mul_const _ hsect,
      ← ofReal_integral_eq_lintegral_ofReal hy (ae_of_all _ fun θ => j0 (θ,y))]
    rfl
  have mpos : ∀ᵐ y ∂M, 0 < m y := (ae_withDensity_iff hm.ennreal_ofReal).2
    (ae_of_all _ fun y hy => by simpa using (pos_iff_ne_zero.mpr hy))
  have both : ∀ᵐ z ∂J, 0 < lik z.1 z.2 ∧ 0 < m z.2 := by
    have hl : ∀ᵐ z ∂J, 0 < lik z.1 z.2 := by
      apply (ae_withDensity_iff hj.ennreal_ofReal).2
      exact ae_of_all _ fun z hz => lt_of_le_of_ne (hM.2.2.1 _ _) (fun e => hz (by simp [j, ← e]))
    exact hl.and (ae_of_ae_map measurable_snd.aemeasurable (proj.symm ▸ mpos))
  let loss (x : ℝ) := x - 1 - Real.log x
  have jensen (n : ℕ) (hn : 0 < n) (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
      loss ((1 / (n : ℝ)) * ∑ i, w i) ≤ (1 / (n : ℝ)) * ∑ i, loss (w i) := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hwts : ∑ _ : Fin n, (1 / (n : ℝ)) = 1 := by simp [nsmul_eq_mul,hn'.ne']
    have h := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := Finset.univ)
      (w := fun _ : Fin n => 1 / (n : ℝ)) (p := w) (fun _ _ => by positivity) hwts (fun i _ => hw i)
    simp only [smul_eq_mul, ← Finset.mul_sum] at h
    simp only [loss,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    rw [mul_sub,mul_sub,one_div_mul_cancel hn'.ne']
    linarith
  have leaveOne (n : ℕ) (hn : 0 < n) (w : Fin (n+1) → ℝ) (hw : ∀ i, 0 < w i) :
      loss ((1 / ((n+1 : ℕ) : ℝ)) * ∑ i, w i) ≤
        (1 / ((n+1 : ℕ) : ℝ)) * ∑ i, loss ((1 / (n : ℝ)) * ∑ k ∈ Finset.univ.erase i, w k) := by
    let u (i : Fin (n+1)) := (1 / (n : ℝ)) * ∑ k ∈ Finset.univ.erase i, w k
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have u0 (i) : 0 < u i := by
      apply mul_pos (by positivity)
      apply Finset.sum_pos (fun k _ => hw k)
      apply Finset.card_pos.mp
      simp [Finset.card_erase_of_mem,hn]
    have sum_id (i : Fin (n+1)) : ∑ k ∈ Finset.univ.erase i, w k = (∑ k, w k) - w i :=
      eq_sub_of_add_eq (Finset.sum_erase_add _ _ (Finset.mem_univ i))
    have us : (∑ i, u i) = ∑ i, w i := by
      simp only [u,sum_id,← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      field_simp
      <;> ring
    simpa only [us] using jensen (n+1) (by omega) u u0
  let Ω := ℕ → Th
  have movingBound (P : Measure Ω) [IsProbabilityMeasure P]
      (A U : ℕ → Ω → ℝ) (d : ℝ) (hd : 0 ≤ d)
      (ai : ∀ n, Integrable (A n) P) (ui : ∀ n, Integrable (U n) P)
      (dom : ∀ n, ∀ᵐ ω ∂P, 0 ≤ U n ω ∧ U n ω ≤ A n ω)
      (mass : ∀ᶠ n in atTop, ∫ ω, A n ω ∂P = d)
      (alim : ∀ᵐ ω ∂P, Tendsto (fun n => A n ω) atTop (𝓝 d))
      (ulim : ∀ᵐ ω ∂P, Tendsto (fun n => U n ω) atTop (𝓝 0)) :
      Tendsto (fun n => ∫ ω, U n ω ∂P) atTop (𝓝 0) := by
    let H n ω := min d (A n ω - U n ω)
    have Hi n : Integrable (H n) P  := by
      apply (integrable_const d).mono (show AEStronglyMeasurable (H n) P from (aemeasurable_const.min ((ai n).aemeasurable.sub (ui n).aemeasurable)).aestronglyMeasurable)
      filter_upwards [dom n] with ω hω
      have h0 : 0 ≤ H n ω := le_min hd (sub_nonneg.mpr hω.2)
      simpa only [Real.norm_eq_abs, abs_of_nonneg h0, abs_of_nonneg hd] using min_le_left d (A n ω - U n ω)
    have lim : Tendsto (fun n => ∫ ω, H n ω ∂P) atTop (𝓝 d) := by
      have h := tendsto_integral_of_dominated_convergence (μ := P) (F := H) (f := fun _ => d) (fun _ => d)
        (fun n => (Hi n).1) (integrable_const d) ?_ ?_
      · simpa using h
      · intro n
        filter_upwards [dom n] with ω hω
        rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ H n ω from le_min hd (sub_nonneg.mpr hω.2))]
        exact min_le_left _ _
      · filter_upwards [alim,ulim] with ω ha hu
        simpa only [sub_zero,min_self] using (tendsto_const_nhds (x := d)).min (ha.sub hu)
    apply squeeze_zero' (Eventually.of_forall fun n => integral_nonneg_of_ae ((dom n).mono fun _ h => h.1))
      (g := fun n => d - ∫ ω, H n ω ∂P)
    · filter_upwards [mass] with n hn
      have h := integral_mono (Hi n) ((ai n).sub (ui n)) (fun ω => min_le_right d (A n ω - U n ω))
      simp only [Pi.sub_apply] at h
      rw [integral_sub (ai n) (ui n),hn] at h
      linarith
    · simpa using (tendsto_const_nhds (x := d)).sub lim
  have iidLimit (Q : Measure Th) [IsProbabilityMeasure Q] (w : Th → ℝ) (wm : Measurable w)
      (wpos : ∀ᵐ θ ∂Q, 0 < w θ) (wi : Integrable w Q) (wone : (∫ θ, w θ ∂Q) = 1)
      (li : Integrable (fun θ => loss (w θ)) Q) :
      let P := Measure.infinitePi (fun _ : ℕ => Q)
      Tendsto (fun n : ℕ => ∫ ω : ℕ → Th, loss ((∑ i ∈ Finset.range (n+1), w (ω i)) / (n+1 : ℕ)) ∂P)
        atTop (𝓝 0) := by
    let P := Measure.infinitePi (fun _ : ℕ => Q)
    let l θ := loss (w θ)
    have lm : Measurable l := (wm.sub measurable_const).sub (Real.measurable_log.comp wm)
    let S (g : Th → ℝ) (n : ℕ) (ω : ℕ → Th) := (∑ i ∈ Finset.range (n+1), g (ω i)) / (n+1 : ℕ)
    have law (g : Th → ℝ) (hg : Measurable g) (i : ℕ) : IdentDistrib (fun ω : ℕ → Th => g (ω i)) g P Q := by
      have h := measurePreserving_eval_infinitePi (fun _ : ℕ => Q) i
      exact ⟨(hg.comp h.measurable).aemeasurable, hg.aemeasurable, (Measure.map_map hg h.measurable).symm.trans (congrArg (Measure.map g) h.map_eq)⟩
    have sm (g : Th → ℝ) (hg : Measurable g) (n : ℕ) : Measurable (S g n) :=
      (Finset.measurable_sum _ (fun i _ => hg.comp (measurable_pi_apply i))).div_const _
    have si (g : Th → ℝ) (hg : Measurable g) (hi : Integrable g Q) (n : ℕ) : Integrable (S g n) P :=
      (integrable_finsetSum _ fun i _ => (law g hg i).symm.integrable_snd hi).div_const _
    have ex (g : Th → ℝ) (hg : Measurable g) (hi : Integrable g Q) (n : ℕ) :
        (∫ ω, S g n ω ∂P) = ∫ θ, g θ ∂Q := by
      simp only [S, integral_div, integral_finsetSum _ fun i _ => (law g hg i).symm.integrable_snd hi,
        fun i => (law g hg i).integral_eq, Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      field_simp
    have sl (g : Th → ℝ) (hg : Measurable g) (hi : Integrable g Q) :
        ∀ᵐ ω ∂P, Tendsto (fun n => S g n ω) atTop (𝓝 (∫ θ, g θ ∂Q)) := by
      have ind := iIndepFun_infinitePi (P := fun _ : ℕ => Q) (X := fun _ => g) (fun _ => hg)
      have h := strong_law_ae_real (fun i (ω : ℕ → Th) => g (ω i)) ((law g hg 0).symm.integrable_snd hi)
        (fun i j hij => ind.indepFun hij) (fun i => (law g hg i).trans (law g hg 0).symm)
      rw [(law g hg 0).integral_eq] at h
      exact h.mono fun ω hω => hω.comp (tendsto_add_atTop_nat 1)
    have allpos : ∀ᵐ ω ∂P, ∀ i, 0 < w (ω i) := ae_all_iff.2 fun i =>
      (measurePreserving_eval_infinitePi (fun _ : ℕ => Q) i).quasiMeasurePreserving.ae wpos
    let U n ω := loss (S w n ω)
    have dom n : ∀ᵐ ω ∂P, 0 ≤ U n ω ∧ U n ω ≤ S l n ω := by
      filter_upwards [allpos] with ω hω
      have e (g : Th → ℝ) : S g n ω = (1 / ((n+1 : ℕ) : ℝ)) * ∑ i : Fin (n+1), g (ω i) := by
        rw [Fin.sum_univ_eq_sum_range (fun i => g (ω i))]; simp [S,div_eq_inv_mul]
      rw [show U n ω = loss (S w n ω) from rfl, e w, e l]
      have pos : 0 < (1 / ((n+1 : ℕ) : ℝ)) * ∑ i : Fin (n+1), w (ω i) :=
        mul_pos (by positivity) (Finset.sum_pos (fun i _ => hω i) Finset.univ_nonempty)
      exact ⟨sub_nonneg.mpr (Real.log_le_sub_one_of_pos pos), jensen _ (by omega) _ (fun i => hω i)⟩
    have ui n : Integrable (U n) P := by
      have h := sm w wm n
      apply (si l lm li n).mono ((h.sub measurable_const).sub (Real.measurable_log.comp h)).aestronglyMeasurable
      filter_upwards [dom n] with ω hω
      change ‖U n ω‖ ≤ ‖S l n ω‖
      simpa only [Real.norm_eq_abs,abs_of_nonneg hω.1,abs_of_nonneg (hω.1.trans hω.2)] using hω.2
    have lim : ∀ᵐ ω ∂P, Tendsto (fun n => U n ω) atTop (𝓝 0) := by
      have h := sl w wm wi
      rw [wone] at h
      filter_upwards [h] with ω hω
      simpa [U,loss] using (hω.sub (tendsto_const_nhds (x := (1:ℝ)))).sub (Real.continuousAt_log one_ne_zero |>.tendsto.comp hω)
    exact movingBound P (S l) U _ (integral_nonneg_of_ae (wpos.mono fun θ h => sub_nonneg.mpr (Real.log_le_sub_one_of_pos h)))
      (si l lm li) ui dom (Eventually.of_forall (ex l lm li)) (sl l lm li) lim
  let Q (y : Y) := densMeasure nuT (qv y)
  have prob (y) : IsProbabilityMeasure (Q y) := by
    have eq := hq.1.1.2.2 y
    constructor
    simp [Q, densMeasure, withDensity_apply, ← ofReal_integral_eq_lintegral_ofReal
      (Integrable.of_integral_ne_zero (eq.trans_ne one_ne_zero)) (ae_of_all _ (hq.1.1.2.1 y)),eq]
  have prodLaw (y) (n : ℕ) : Measure.pi (fun _ : Fin n => Q y) = vnmcProposalProd nuT qv n y := by
    letI := prob y
    apply Measure.pi_eq
    intro s hs
    let q := qv y
    have qi : Integrable q nuT := Integrable.of_integral_ne_zero ((hq.1.1.2.2 y).trans_ne one_ne_zero)
    have q0 (x) : 0 ≤ q x := hq.1.1.2.1 y x
    have prod0 (v : Fin n → Th) : 0 ≤ ∏ i, q (v i) := Finset.prod_nonneg fun i _ => q0 _
    change ((Measure.pi fun _ : Fin n => nuT).withDensity (fun v => ENNReal.ofReal (∏ i, q (v i)))) _ =
      ∏ i, (nuT.withDensity (fun θ => ENNReal.ofReal (q θ))) (s i)
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs),Measure.restrict_pi_pi]
    rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod_dep (fun i => qi.restrict (s := s i))) (ae_of_all _ prod0)]
    rw [integral_fintype_prod_eq_prod (fun _ : Fin n => q)]
    simp_rw [withDensity_apply _ (hs _), ← ofReal_integral_eq_lintegral_ofReal qi.restrict (ae_of_all _ q0)]
    exact ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg q0)
  have select (y) (n : ℕ) (idx : Fin n → ℕ) (hi : Function.Injective idx) :
      (Measure.infinitePi fun _ : ℕ => Q y).map (fun ω i => ω (idx i)) = vnmcProposalProd nuT qv n y := by
    letI := prob y
    have ind := iIndepFun_infinitePi (P := fun _ : ℕ => Q y) (X := fun _ θ => θ) (fun _ => measurable_id)
    have h := (ind.precomp hi).map_fun_eq_pi_map (fun i => (measurable_pi_apply (idx i)).aemeasurable)
    simpa only [Measure.infinitePi_map_eval, prodLaw] using h
  let w y θ := posterior nuT p lik y θ / qv y θ
  have wmeas (y) : Measurable (w y) :=
    (((hj.comp (show Measurable (fun θ : Th => (θ,y)) from measurable_id.prodMk measurable_const)).div_const (m y)).div
      (hq.1.1.1.of_uncurry_left (x := y)))
  have wpos (y) (hy : 0 < m y) : ∀ᵐ θ ∂Q y, 0 < w y θ := by
    apply (ae_withDensity_iff (hq.1.1.1.of_uncurry_left (x := y)).ennreal_ofReal).2
    apply ae_of_all
    intro θ hn
    have hqθ : 0 < qv y θ := by simpa using (pos_iff_ne_zero.mpr hn)
    exact div_pos ((hq.1.2 y hy θ).1 hqθ) hqθ
  have wme (y) (hy : 0 < m y) : (∫ θ, w y θ ∂Q y) = 1 := by
    unfold Q densMeasure
    rw [integral_withDensity_eq_integral_toReal_smul (hq.1.1.1.of_uncurry_left (x := y)).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have eq θ : (ENNReal.ofReal (qv y θ)).toReal • w y θ = posterior nuT p lik y θ := by
      rw [ENNReal.toReal_ofReal (hq.1.1.2.1 _ _), smul_eq_mul]
      by_cases h : qv y θ = 0
      · have h0 : 0 ≤ posterior nuT p lik y θ := div_nonneg (j0 (θ,y)) hy.le
        have := (hq.1.2 y hy θ).2
        simp only [h,zero_mul]
        exact le_antisymm h0 (le_of_not_gt fun a => (this a).ne' h)
      · dsimp [w]; field_simp
    simp only [eq, posterior, integral_div]
    exact div_self hy.ne'
  let R (n : ℕ) (y : Y) (v : Fin n → Th) := (1 / (n : ℝ)) * ∑ i, w y (v i)
  let d (n : ℕ) (y : Y) := ∫ v, loss (R n y v) ∂vnmcProposalProd nuT qv n y
  have mLoss n y : Measurable (fun v => loss (R n y v)) := by
    have h : Measurable (R n y) := measurable_const.mul (Finset.measurable_sum _ fun i _ =>
      (wmeas y).comp (measurable_pi_apply i))
    exact (h.sub measurable_const).sub (Real.measurable_log.comp h)
  have secLim (y) (hy : 0 < m y) (hlog : Integrable (fun θ => loss (w y θ)) (Q y)) :
      Tendsto (fun n => d (n+1) y) atTop (𝓝 0) := by
    letI := prob y
    have h := iidLimit (Q y) (w y) (wmeas y) (wpos y hy)
      (Integrable.of_integral_ne_zero ((wme y hy).trans_ne one_ne_zero)) (wme y hy) hlog
    apply h.congr
    intro n
    unfold d
    rw [← select y (n+1) Fin.val Fin.val_injective,integral_map (measurable_pi_lambda _ fun i => measurable_pi_apply i.val).aemeasurable (mLoss _ _).aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards with ω
    unfold R
    rw [Fin.sum_univ_eq_sum_range (fun i => w y (ω i))]
    simp [div_eq_inv_mul]
  have sections (y) (hy : 0 < m y) (hli : Integrable (fun θ => loss (w y θ)) (Q y)) :
      ∀ n : ℕ, 0 < n → Integrable (fun v => loss (R n y v)) (vnmcProposalProd nuT qv n y) ∧
        0 ≤ d n y ∧ d (n+1) y ≤ d n y := by
    letI := prob y
    let P := Measure.infinitePi (fun _ : ℕ => Q y)
    have allpos : ∀ᵐ ω ∂P, ∀ i, 0 < w y (ω i) := ae_all_iff.2 fun i =>
      (measurePreserving_eval_infinitePi (fun _ : ℕ => Q y) i).quasiMeasurePreserving.ae (wpos y hy)
    let X (n : ℕ) (idx : Fin n → ℕ) (ω : ℕ → Th) := loss (R n y (fun k => ω (idx k)))
    have Xme n idx : Measurable (X n idx) := (mLoss n y).comp (measurable_pi_lambda _ fun i => measurable_pi_apply (idx i))
    have pos n (hn : 0 < n) (idx : Fin n → ℕ) : ∀ᵐ ω ∂P, 0 ≤ X n idx ω := by
      letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
      filter_upwards [allpos] with ω ho
      have h : 0 < R n y (fun k => ω (idx k)) := mul_pos (by positivity) (Finset.sum_pos (fun i _ => ho _) Finset.univ_nonempty)
      exact sub_nonneg.mpr (Real.log_le_sub_one_of_pos h)
    have xi n (hn : 0 < n) (idx : Fin n → ℕ) : Integrable (X n idx) P := by
      let F (i : Fin n) (ω : ℕ → Th) := loss (w y (ω (idx i)))
      have Fi (i) : Integrable (F i) P := (measurePreserving_eval_infinitePi (fun _ : ℕ => Q y) (idx i)).integrable_comp_of_integrable hli
      apply ((integrable_finsetSum Finset.univ fun i _ => Fi i).const_mul (1 / (n : ℝ))).mono (Xme n idx).aestronglyMeasurable
      filter_upwards [allpos,pos n hn idx] with ω hω hx
      have H := jensen n hn (fun i => w y (ω (idx i))) (fun i => hω _)
      change X n idx ω ≤ (1 / (n : ℝ)) * ∑ i, F i ω at H
      simpa only [Real.norm_eq_abs, abs_of_nonneg hx, abs_of_nonneg (hx.trans H)] using H
    have push n idx (hidx : Function.Injective idx) : (∫ ω, X n idx ω ∂P) = d n y := by
      unfold d
      rw [← select y n idx hidx]
      exact (integral_map (μ := P) (φ := fun (ω : ℕ → Th) (i : Fin n) => ω (idx i)) (f := fun v => loss (R n y v)) (measurable_pi_lambda _ fun i => measurable_pi_apply (idx i)).aemeasurable (mLoss n y).aestronglyMeasurable).symm
    intro n hn
    refine ⟨?_, ?_, ?_⟩
    · rw [← select y n Fin.val Fin.val_injective, integrable_map_measure (mLoss n y).aestronglyMeasurable
        (measurable_pi_lambda _ fun i => measurable_pi_apply i.val).aemeasurable]
      exact xi n hn Fin.val
    · rw [← push n Fin.val Fin.val_injective]; exact integral_nonneg_of_ae (pos n hn _)
    · let idx (i : Fin (n+1)) (k : Fin n) : ℕ := (i.succAbove k).val
      have eq (i : Fin (n+1)) := push n (idx i) (Fin.val_injective.comp (Fin.succAbove_right_injective (p := i)))
      have H : ∀ᵐ ω ∂P, X (n+1) Fin.val ω ≤
          1 / ((n+1 : ℕ) : ℝ) * ∑ i : Fin (n+1), X n (idx i) ω := by
        filter_upwards [allpos] with ω hω
        have h := leaveOne n hn (fun i => w y (ω i.val)) (fun i => hω _)
        have erase (i : Fin (n+1)) : ∑ k ∈ Finset.univ.erase i, w y (ω k.val) = ∑ k : Fin n, w y (ω (idx i k)) := by
          have H1 := Fin.sum_univ_succAbove (fun k : Fin (n+1) => w y (ω k.val)) i
          have H2 := Finset.sum_erase_add Finset.univ (fun k : Fin (n+1) => w y (ω k.val)) (Finset.mem_univ i)
          change _ = ∑ k : Fin n, w y (ω (i.succAbove k).val)
          linarith
        simpa only [X,R,erase] using h
      have main := integral_mono_ae (xi _ (by omega) Fin.val) ((integrable_finsetSum _ fun i _ => xi n hn (idx i)).const_mul _) H
      rw [push _ _ Fin.val_injective, integral_const_mul, integral_finsetSum _ (fun i _ => xi n hn (idx i))] at main
      simp only [eq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at main
      simpa [← mul_assoc, show (n : ℝ) + 1 ≠ 0 by positivity] using main
  let Dval (n : ℕ) (y : Y) := ∫⁻ v, ENNReal.ofReal (loss (R n y v)) ∂vnmcProposalProd nuT qv n y
  let Mass (n : ℕ) := ∫⁻ y, Dval n y ∂M
  have aggregate (L : ℕ) (hL : 1 ≤ L) :
      (Integrable (vnmcIntegrand p lik qv L) (vnmcLaw nuT nuY p lik qv L) ↔ Mass L ≠ ⊤) ∧
      (Integrable (vnmcIntegrand p lik qv L) (vnmcLaw nuT nuY p lik qv L) →
        vnmcBound nuT nuY p lik qv L - eig nuT nuY p lik = (Mass L).toReal) := by
    let D (x : (Th × Y) × (Fin L → Th)) := ∏ i, qv x.1.2 (x.2 i)
    have hD : Measurable D := by
      apply Finset.measurable_prod
      intro i _
      exact hq.1.1.1.comp ((measurable_snd.comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd))
    have D0 x : 0 ≤ D x := Finset.prod_nonneg fun i _ => hq.1.1.2.1 _ _
    have Done (z : Th × Y) : (∫ v, D (z,v) ∂Measure.pi (fun _ : Fin L => nuT)) = 1 := by
      change (∫ v : Fin L → Th, ∏ i, qv z.2 (v i) ∂Measure.pi (fun _ : Fin L => nuT)) = 1
      rw [integral_fintype_prod_eq_pow (qv z.2), hq.1.1.2.2, one_pow]
    let V := vnmcLaw nuT nuY p lik qv L
    have hfull : Measurable (fun x : (Th × Y) × (Fin L → Th) => j x.1 * D x) :=
      (hj.comp measurable_fst).mul hD
    have dis (g : (Th × Y) × (Fin L → Th) → ℝ≥0∞) (hg : Measurable g) :
        (∫⁻ x, g x ∂V) = ∫⁻ z, ∫⁻ v, ENNReal.ofReal (D (z,v)) * g (z,v)
          ∂Measure.pi (fun _ : Fin L => nuT) ∂J := by
      let H x := ENNReal.ofReal (D x) * g x
      have hH : Measurable H := hD.ennreal_ofReal.mul hg
      change (∫⁻ x, g x ∂((nuT.prod nuY).prod _).withDensity (fun x => ENNReal.ofReal (j x.1 * D x))) =
        ∫⁻ z, (∫⁻ v, H (z,v) ∂Measure.pi fun _ : Fin L => nuT) ∂(nuT.prod nuY).withDensity (fun z => ENNReal.ofReal (j z))
      rw [lintegral_withDensity_eq_lintegral_mul _ hfull.ennreal_ofReal hg,
        lintegral_withDensity_eq_lintegral_mul _ hj.ennreal_ofReal hH.lintegral_prod_right',
        lintegral_prod _ (hfull.ennreal_ofReal.mul hg).aemeasurable]
      apply lintegral_congr
      intro z
      simp only [Pi.mul_apply, ENNReal.ofReal_mul (j0 _),mul_assoc]
      exact lintegral_const_mul _ (hH.comp (show Measurable (fun v : Fin L → Th => (z,v)) from measurable_const.prodMk measurable_id))
    have hp : V.map Prod.fst = J := by
      apply Measure.ext_of_lintegral
      intro g hg
      rw [lintegral_map hg measurable_fst, dis (fun x => g x.1) (hg.comp measurable_fst)]
      apply lintegral_congr
      intro z
      have hd : Measurable (fun v => ENNReal.ofReal (D (z,v))) :=
        hD.ennreal_ofReal.comp (show Measurable (fun v : Fin L → Th => (z,v)) from measurable_const.prodMk measurable_id)
      change (∫⁻ v, ENNReal.ofReal (D (z,v)) * g z ∂Measure.pi (fun _ : Fin L => nuT)) = g z
      rw [lintegral_mul_const _ hd, ← ofReal_integral_eq_lintegral_ofReal (Integrable.of_integral_ne_zero ((Done z).trans_ne one_ne_zero))
        (ae_of_all _ fun v => D0 (z,v)), Done]; simp
    have supp : ∀ᵐ x ∂V, D x ≠ 0 := by
      apply (ae_withDensity_iff hfull.ennreal_ofReal).2
      exact ae_of_all _ fun x hx he => hx (by simp [he])
    let T := Fin L → Th
    let μ := Measure.pi (fun _ : Fin L => nuT)
    let a (y : Y) (v : T) := ∏ i, qv y (v i)
    let b (y : Y) (v : T) := (1 / (L : ℝ)) * ∑ i, posterior nuT p lik y (v i) * ∏ k ∈ Finset.univ.erase i, qv y (v k)
    let r (y : Y) (v : T) := (1 / (L : ℝ)) * ∑ i, posterior nuT p lik y (v i) / qv y (v i)
    have hn : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    have a0 y (v : T) : 0 ≤ a y v := Finset.prod_nonneg fun _ _ => hq.1.1.2.1 _ _
    have post0 y θ : 0 ≤ posterior nuT p lik y θ := div_nonneg (j0 (θ,y)) (m0 _)
    have r0 y (v : T) : 0 ≤ r y v := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => div_nonneg (post0 _ _) (hq.1.1.2.1 _ _))
    have hrpos y (hy : 0 < m y) (v : T) (ha : a y v ≠ 0) : 0 < r y v := by
      letI : Nonempty (Fin L) := ⟨⟨0, by omega⟩⟩
      apply mul_pos (by positivity)
      apply Finset.sum_pos
      · intro i _
        have hqi := lt_of_le_of_ne (hq.1.1.2.1 y (v i)) (fun he => ha (Finset.prod_eq_zero (Finset.mem_univ i) he.symm))
        exact div_pos ((hq.1.2 y hy _).1 hqi) hqi
      · exact Finset.univ_nonempty
    have delta : ∀ᵐ x ∂V, vnmcIntegrand p lik qv L x - eigIntegrand nuT p lik x.1 = -Real.log (r x.1.2 x.2) := by
      as_aux_lemma =>
        filter_upwards [supp, ae_of_ae_map measurable_fst.aemeasurable (hp.symm ▸ both)] with x hx h
        have pos := hrpos _ h.2 x.2 hx
        have id : (1 / (L : ℝ)) * ∑ i, p (x.2 i) * lik (x.2 i) x.1.2 / qv x.1.2 (x.2 i) = m x.1.2 * r x.1.2 x.2 := by
          unfold r
          rw [mul_left_comm]
          congr 1
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          change _ = m x.1.2 * ( (_ / m x.1.2) / _)
          field_simp [h.2.ne']
        change (Real.log _ - Real.log _) - Real.log (_ / m x.1.2) = _
        rw [id, Real.log_mul h.2.ne' pos.ne', Real.log_div h.1.ne' h.2.ne']; ring
    have ma : Measurable (Function.uncurry a) := by
      apply Finset.measurable_prod
      intro i _
      exact hq.1.1.1.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
    have mr : Measurable (Function.uncurry r) := by
      apply measurable_const.mul
      apply Finset.measurable_sum
      intro i _
      have e : Measurable (fun z : Y × T => z.2 i) := (measurable_pi_apply i).comp measurable_snd
      exact (((hM.1.1.comp e).mul (hM.2.1.comp (e.prodMk measurable_fst))).div (hm.comp measurable_fst)).div
        (hq.1.1.1.comp (measurable_fst.prodMk e))
    let Qprod := vnmcProposalProd nuT qv L
    let c (y : Y) (v : T) := r y v - 1 - Real.log (r y v)
    have mc : Measurable (Function.uncurry c) := (mr.sub measurable_const).sub (Real.measurable_log.comp mr)
    have lift (g : Y × T → ℝ≥0∞) (hg : Measurable g) :
        (∫⁻ x, g (x.1.2,x.2) ∂V) = ∫⁻ y, ∫⁻ v, g (y,v) ∂Qprod y ∂M := by
      as_aux_lemma =>
        let H (u : Y × T) := ENNReal.ofReal (a u.1 u.2) * g u
        have hH : Measurable H := ma.ennreal_ofReal.mul hg
        let t (y : Y) := ∫⁻ v, H (y,v) ∂μ
        have ht : Measurable t := hH.lintegral_prod_right'
        have hmap : (∫⁻ z, t z.2 ∂J) = ∫⁻ y, t y ∂M := by rw [← proj,lintegral_map ht measurable_snd]
        have cond (y) : (∫⁻ v, g (y,v) ∂Qprod y) = t y := by
          have hma : Measurable (a y) := ma.of_uncurry_left
          have hg' : Measurable (fun v => g (y,v)) := hg.comp (show Measurable (fun v : T => (y,v)) from measurable_const.prodMk measurable_id)
          exact lintegral_withDensity_eq_lintegral_mul μ hma.ennreal_ofReal hg'
        simp_rw [cond]
        rw [← hmap]
        exact dis (fun x => g (x.1.2,x.2)) (hg.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    let pr (x : (Th × Y) × T) : Y × T := (x.1.2,x.2)
    have hpr : Measurable pr := (measurable_snd.comp measurable_fst).prodMk measurable_snd
    let R := Function.uncurry r ∘ pr
    let C := Function.uncurry c ∘ pr
    have mR : Measurable R := mr.comp hpr
    have mC : Measurable C := mc.comp hpr
    have Rpos : ∀ᵐ x ∂V, 0 < R x := by
      filter_upwards [supp, ae_of_ae_map measurable_fst.aemeasurable (hp.symm ▸ both)] with x hx h using hrpos _ h.2 _ hx
    have cpos : 0 ≤ᵐ[V] C := Rpos.mono fun x h => sub_nonneg.mpr (Real.log_le_sub_one_of_pos h)
    have Mprob : IsProbabilityMeasure M := by
      constructor
      simp [M,densMeasure,withDensity_apply, ← ofReal_integral_eq_lintegral_ofReal mi (ae_of_all _ m0),mone]
    letI : IsProbabilityMeasure J := ⟨by
      have h := congrArg (fun ν : Measure Y => ν Set.univ) proj
      simpa only [Measure.map_apply measurable_snd MeasurableSet.univ,Set.preimage_univ,Mprob.measure_univ] using h⟩
    letI : IsProbabilityMeasure V := ⟨by
      have h := congrArg (fun ν : Measure (Th × Y) => ν Set.univ) hp
      simpa only [Measure.map_apply measurable_fst MeasurableSet.univ,Set.preimage_univ,measure_univ] using h⟩
    have rone : (∫⁻ x, ENNReal.ofReal (R x) ∂V) = 1 := by
      rw [show (∫⁻ x, ENNReal.ofReal (R x) ∂V) = _ from lift (fun z => ENNReal.ofReal (r z.1 z.2)) mr.ennreal_ofReal]
      have e : ∀ᵐ y ∂M, (∫⁻ v, ENNReal.ofReal (r y v) ∂Qprod y) = 1 := by
        filter_upwards [mpos] with y hy
        change (∫⁻ v, ENNReal.ofReal (r y v) ∂vnmcProposalProd nuT qv L y) = 1
        rw [← prodLaw]
        letI := prob y
        have I (i : Fin L) : Integrable (fun v : T => w y (v i)) (Measure.pi (fun _ : Fin L => Q y)) :=
          integrable_comp_eval (μ := fun _ : Fin L => Q y) (f := w y) (i := i) (Integrable.of_integral_ne_zero ((wme y hy).trans_ne one_ne_zero))
        have intR : Integrable (r y) (Measure.pi (fun _ : Fin L => Q y)) :=
          (integrable_finsetSum Finset.univ (fun i _ => I i)).const_mul _
        rw [← ofReal_integral_eq_lintegral_ofReal intR (ae_of_all _ (r0 y))]
        have e (i : Fin L) := integral_comp_eval (μ := fun _ : Fin L => Q y) (i := i) (wmeas y).aestronglyMeasurable
        change ENNReal.ofReal (∫ v, (1 / (L : ℝ)) * ∑ i, w y (v i) ∂Measure.pi (fun _ : Fin L => Q y)) = 1
        rw [integral_const_mul, integral_finsetSum Finset.univ (fun i _ => I i)]
        have eval (i : Fin L) : (∫ v : T, w y (v i) ∂Measure.pi (fun _ : Fin L => Q y)) = 1 := (e i).trans (wme y hy)
        simp only [eval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, one_div, inv_mul_cancel₀ hn.ne', ENNReal.ofReal_one]
      rw [lintegral_congr_ae e]; simp
    have ri : Integrable R V := (lintegral_ofReal_ne_top_iff_integrable mR.aestronglyMeasurable (Rpos.mono fun _ h => h.le)).1 (rone.trans_ne ENNReal.one_ne_top)
    have ri1 : (∫ x, R x ∂V) = 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal ri (Rpos.mono fun _ h => h.le)] at rone
      simpa [ENNReal.toReal_ofReal (integral_nonneg_of_ae (Rpos.mono fun _ h => h.le))] using congrArg ENNReal.toReal rone
    have val : Mass L = ∫⁻ x, ENNReal.ofReal (C x) ∂V := by
      exact (lift (fun z => ENNReal.ofReal (c z.1 z.2)) mc.ennreal_ofReal).symm
    let E (x : (Th × Y) × T) := eigIntegrand nuT p lik x.1
    let U := vnmcIntegrand p lik qv L
    have ei : Integrable E V := by
      apply (integrable_map_measure (μ := V) (f := Prod.fst) (g := eigIntegrand nuT p lik) (by rw [hp]; exact hEIG.1) measurable_fst.aemeasurable).1
      rwa [hp]
    have es : (∫ x, E x ∂V) = eig nuT nuY p lik := by
      change (∫ x, eigIntegrand nuT p lik x.1 ∂V) = _
      rw [← integral_map (μ := V) (φ := Prod.fst) measurable_fst.aemeasurable (show AEStronglyMeasurable (eigIntegrand nuT p lik) (V.map Prod.fst) by rw [hp]; exact hEIG.1), hp]; rfl
    have eqc : C =ᵐ[V] (R - (fun _ => 1)) + (U - E) := by
      filter_upwards [delta] with x hx
      change R x - 1 - Real.log (R x) = R x - 1 + (U x - E x)
      change U x - E x = -Real.log (R x) at hx
      rw [hx]; ring
    have base : Integrable (R - fun _ => 1) V := ri.sub (integrable_const _)
    have iffC : Integrable U V ↔ Integrable C V := by
      constructor
      · intro hi
        exact (base.add (hi.sub ei)).congr eqc.symm
      · intro hi
        apply (((hi.sub base).add ei).congr _)
        filter_upwards [eqc] with x hx
        change (C x - (R x - 1)) + E x = U x
        change C x = R x - 1 + (U x - E x) at hx
        linarith
    change (Integrable U V ↔ Mass L ≠ ⊤) ∧ (Integrable U V → _ = (Mass L).toReal)
    rw [val]
    refine ⟨iffC.trans (lintegral_ofReal_ne_top_iff_integrable mC.aestronglyMeasurable cpos).symm, ?_⟩
    intro hi
    rw [← ofReal_integral_eq_lintegral_ofReal (iffC.1 hi) cpos, ENNReal.toReal_ofReal (integral_nonneg_of_ae cpos),
      integral_congr_ae eqc]
    simp only [Pi.add_apply,Pi.sub_apply]
    rw [integral_add (f := fun x => R x - 1) (g := fun x => U x - E x) base (hi.sub ei), integral_sub ri (integrable_const _),
      integral_sub hi ei, es, ri1]
    simp [vnmcBound,U,V]
  have mD (n) : Measurable (Dval n) := by
    let a (z : Y × (Fin n → Th)) := ∏ i, qv z.1 (z.2 i)
    have ma : Measurable a := by
      apply Finset.measurable_prod
      intro i _
      exact hq.1.1.1.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
    have mr : Measurable (Function.uncurry (R n)) := by
      apply measurable_const.mul
      apply Finset.measurable_sum
      intro i _
      have e : Measurable (fun z : Y × (Fin n → Th) => z.2 i) := (measurable_pi_apply i).comp measurable_snd
      exact (((hM.1.1.comp e).mul (hM.2.1.comp (e.prodMk measurable_fst))).div (hm.comp measurable_fst)).div
        (hq.1.1.1.comp (measurable_fst.prodMk e))
    have ml : Measurable (fun z : Y × (Fin n → Th) => ENNReal.ofReal (loss (R n z.1 z.2))) :=
      ((mr.sub measurable_const).sub (Real.measurable_log.comp mr)).ennreal_ofReal
    have eq y : Dval n y = ∫⁻ v, ENNReal.ofReal (a (y,v)) * ENNReal.ofReal (loss (R n y v)) ∂Measure.pi (fun _ : Fin n => nuT) :=
      lintegral_withDensity_eq_lintegral_mul _ (ma.ennreal_ofReal.comp (show Measurable (fun v : Fin n → Th => (y,v)) from measurable_const.prodMk measurable_id)) (mLoss n y).ennreal_ofReal
    simp_rw [funext eq]
    exact (ma.ennreal_ofReal.mul ml).lintegral_prod_right'
  have fin1 := (aggregate 1 le_rfl).1.mp hU1
  have single : ∀ᵐ y ∂M, Integrable (fun θ => loss (w y θ)) (Q y) := by
    filter_upwards [ae_lt_top (mD 1) fin1,mpos] with y hy hm'
    letI := prob y
    have ml : Measurable (fun θ => loss (w y θ)) := ((wmeas y).sub measurable_const).sub (Real.measurable_log.comp (wmeas y))
    apply (lintegral_ofReal_ne_top_iff_integrable ml.aestronglyMeasurable ((wpos y hm').mono fun θ hh => sub_nonneg.mpr (Real.log_le_sub_one_of_pos hh))).1
    have hmap := (measurePreserving_eval (fun _ : Fin 1 => Q y) (0 : Fin 1)).map_eq
    rw [← hmap, lintegral_map ml.ennreal_ofReal (measurable_pi_apply (0 : Fin 1))]
    change (∫⁻ v, ENNReal.ofReal (loss (R 1 y v)) ∂vnmcProposalProd nuT qv 1 y) < ⊤ at hy
    simpa [← prodLaw,R] using hy.ne
  have sec : ∀ᵐ y ∂M, (∀ n, 0 < n → Dval n y = ENNReal.ofReal (d n y)) ∧
      Antitone (fun n => d (n+1) y) ∧ Tendsto (fun n => d (n+1) y) atTop (𝓝 0) := by
    filter_upwards [mpos,single] with y hy hl
    have S := sections y hy hl
    refine ⟨?_,antitone_nat_of_succ_le (fun n => (S (n+1) (by omega)).2.2),secLim y hy hl⟩
    intro n hn
    letI := prob y
    apply Eq.symm
    apply ofReal_integral_eq_lintegral_ofReal (S n hn).1
    have hp : ∀ᵐ v ∂vnmcProposalProd nuT qv n y, ∀ i, 0 < w y (v i) := by
      rw [← prodLaw]
      exact ae_all_iff.2 fun i => (measurePreserving_eval (fun _ : Fin n => Q y) i).quasiMeasurePreserving.ae (wpos y hy)
    letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    filter_upwards [hp] with v hv
    exact sub_nonneg.mpr (Real.log_le_sub_one_of_pos (mul_pos (by positivity : 0 < 1 / (n : ℝ)) (Finset.sum_pos (fun i _ => hv i) Finset.univ_nonempty)))
  have mono n k (h : n ≤ k) : Dval (k+1) ≤ᵐ[M] Dval (n+1) := by
    filter_upwards [sec] with y hy
    rw [hy.1 _ (by omega),hy.1 _ (by omega)]
    exact ENNReal.ofReal_le_ofReal (hy.2.1 h)
  have fin n : Mass (n+1) ≠ ⊤ := ne_top_of_le_ne_top fin1 (lintegral_mono_ae (mono 0 n (Nat.zero_le n)))
  have eq n : vnmcBound nuT nuY p lik qv (n+1) = eig nuT nuY p lik + (Mass (n+1)).toReal := by
    have h := aggregate (n+1) (by omega)
    linarith [h.2 (h.1.mpr (fin n))]
  have lim : Tendsto (fun n => Mass (n+1)) atTop (𝓝 0) := by
    have hlim : ∀ᵐ y ∂M, Tendsto (fun n => Dval (n+1) y) atTop (𝓝 0) := by
      filter_upwards [sec] with y hy
      simp_rw [fun n => hy.1 (n+1) (by omega)]
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hy.2.2
    simpa only [lintegral_zero] using tendsto_lintegral_of_dominated_convergence (μ := M) (f := fun _ => 0)
      (Dval 1) (fun n => mD (n+1)) (fun n => mono 0 n (Nat.zero_le n)) fin1 hlim
  constructor
  · rw [← tendsto_add_atTop_iff_nat 1]
    simp_rw [eq]
    simpa using (tendsto_const_nhds (x := eig nuT nuY p lik)).add ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim)
  constructor
  · rintro (_ | n) h
    · omega
    · rw [eq]; exact le_add_of_nonneg_right ENNReal.toReal_nonneg
  · rintro (_ | n) (_ | k) h hk
    · omega
    · omega
    · omega
    · rw [eq,eq]
      exact add_le_add_right (ENNReal.toReal_mono (fin n) (lintegral_mono_ae (mono n k (by omega)))) _

end VariationalBOED
