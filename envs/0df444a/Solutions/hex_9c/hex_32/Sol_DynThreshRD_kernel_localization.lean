-- Prove2me | solution 1 for DynThreshRD.kernel_localization
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:46:04.180275+00:00
-- url     : https://prove2.me/submissions/d77e7f4b-7b9e-4673-857d-db239db7a4e9

import Definitions.hex_11.hex_ac.Def_DynThreshRD_Conditions

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Finset Preorder DynThreshRD
open scoped ENNReal Topology

noncomputable section

private abbrev PathRD := ℕ → Obs
private abbrev DensityRD := (t : ℕ) → PHist t → ℝ → ℝ

private lemma st_meas (t : ℕ) : Measurable (fun ω => St ω t) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

private lemma ret_meas (T : ℕ∞) (γ : ℝ) (R : Resp) (t : ℕ) : Measurable (retFrom T γ R t) := by
  unfold retFrom
  apply Measurable.tsum
  intro j
  by_cases h : ((t+j : ℕ) : ℕ∞) ≤ T
  · simp only [if_pos h]
    apply Measurable.const_mul
    cases R with
    | Y => unfold Resp.at Yt; fun_prop
    | A =>
      unfold Resp.at At
      exact Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const)
        measurable_const measurable_const
  · simp only [if_neg h]; exact measurable_const

variable {t : ℕ}

private def appendObs (s : PHist t) (o : Obs) : PHist (t + 1) := Fin.snoc s o

@[fun_prop] private lemma append_meas {X : Type*} [MeasurableSpace X]
    {s : X → PHist t} {o : X → Obs} (hs : Measurable s) (ho : Measurable o) :
    Measurable (fun x => appendObs (s x) (o x)) := by
  apply measurable_pi_lambda
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [appendObs, Fin.snoc_last] using ho
  · simp only [appendObs, Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp hs

private lemma st_succ (ω : ℕ → Obs) (t : ℕ) :
    St ω (t + 1) = appendObs (St ω t) (ω (t + 1)) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [appendObs, Fin.snoc_last]; rfl
  · rw [appendObs, Fin.snoc_castSucc]; rfl

private lemma traj_ind {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : (n : ℕ) → Kernel (Iic n → X) X) [∀ n, IsMarkovKernel (κ n)] (t : ℕ)
    {f : (Iic t → X) × X → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω, f (frestrictLe t ω, ω (t+1)) ∂Kernel.trajMeasure (X := fun _ => X) μ κ) =
    ∫⁻ ω, ∫⁻ o, f (frestrictLe t ω, o) ∂κ t (frestrictLe t ω)
      ∂Kernel.trajMeasure (X := fun _ => X) μ κ := by
  have he := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ => X) (κ := κ) (μ₀ := μ) (a := t)
  have h := congrArg (fun m => ∫⁻ p, f p ∂m) he
  rw [Measure.lintegral_compProd hf, lintegral_map (hf.lintegral_kernel_prod_right' (κ := κ t))
    (measurable_frestrictLe t), lintegral_map hf (by fun_prop)] at h
  exact h.symm

private lemma lift_meas (t : ℕ) : Measurable (liftHist t) := by
  apply measurable_pi_lambda
  intro i
  by_cases h : i.1 = 0
  · simp only [liftHist, dif_pos h]; exact measurable_const
  · simp only [liftHist, dif_neg h]; exact measurable_pi_apply _

private def continuation (M : Model) (c : ℝ) (t : ℕ) : Kernel (PHist t) PathRD :=
  (Kernel.traj (X := fun _ => Obs) (trajKernel M c) t).comap _ (lift_meas t)

private instance cont_markov (M : Model) (c : ℝ) (t : ℕ) : IsMarkovKernel (continuation M c t) := by
  unfold continuation; infer_instance

private def appendInput (p : (PHist t × EReal × Bool) × ℝ) : PHist (t+1) :=
  appendObs p.1.1 (p.1.2.1, p.1.2.2, p.2)

private lemma appendInput_meas : Measurable (appendInput (t := t)) := by unfold appendInput; fun_prop

private def forcedK (M : Model) (c : ℝ) (t : ℕ) : Kernel (PHist t × EReal × Bool) PathRD :=
  ⟨fun p => forcedLaw M c t p.1 p.2.1 p.2.2, by
    refine Measure.measurable_of_measurable_coe _ (fun B hB => ?_)
    have hm := ((continuation M c (t+1)).measurable_coe hB).comp appendInput_meas
    have he (p : PHist t × EReal × Bool) : forcedLaw M c t p.1 p.2.1 p.2.2 B =
        ∫⁻ y, continuation M c (t+1) (appendInput (p, y)) B ∂M.kY t p :=
      Measure.bind_apply hB (((continuation M c (t+1)).measurable.comp appendInput_meas).comp
        (measurable_const.prodMk measurable_id)).aemeasurable
    simp_rw [he]
    exact hm.lintegral_kernel_prod_right' (κ := M.kY t)⟩

private instance forced_markov (M : Model) (c : ℝ) (t : ℕ) : IsMarkovKernel (forcedK M c t) := by
  constructor
  intro p
  change IsProbabilityMeasure (forcedLaw M c t p.1 p.2.1 p.2.2)
  unfold forcedLaw
  apply isProbabilityMeasure_bind
  · exact (((continuation M c (t+1)).measurable.comp appendInput_meas).comp
      (measurable_const.prodMk measurable_id)).aemeasurable
  · exact ae_of_all _ fun _ => by unfold contLaw; infer_instance

private def zK (M : Model) (t : ℕ) : Kernel PathRD EReal :=
  (M.kZ t).comap _ (st_meas t)

private instance z_markov (M : Model) (t : ℕ) : IsMarkovKernel (zK M t) := by unfold zK; infer_instance

private def futureK (M : Model) (c : ℝ) (t : ℕ) : Kernel (PathRD × EReal) PathRD :=
  (forcedK M c t).comap (fun p => (St p.1 t, p.2, thr c p.2))
    (((st_meas t).comp measurable_fst).prodMk (measurable_snd.prodMk ((measurable_thr c).comp measurable_snd)))

private instance future_markov (M : Model) (c : ℝ) (t : ℕ) : IsMarkovKernel (futureK M c t) := by
  unfold futureK; infer_instance

private lemma path_law (M : Model) (c : ℝ) : law M c =
    Kernel.traj (X := fun _ => Obs) (trajKernel M c) 0 default := by
  rw [law, Kernel.trajMeasure, Measure.map_dirac, Measure.dirac_bind]
  · rfl
  · exact Kernel.measurable _

private lemma dummy (M : Model) (c : ℝ) : ∀ᵐ ω ∂law M c, ω 0 = default := by
  rw [path_law]
  let p := fun s : Iic 0 → Obs => s default = default
  have hp : MeasurableSet {s | p s} := measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  change ∀ᵐ ω ∂Kernel.traj (X := fun _ => Obs) (trajKernel M c) 0 default, p (frestrictLe 0 ω)
  rw [← ae_map_iff (measurable_frestrictLe 0).aemeasurable hp, Kernel.traj_map_frestrictLe_apply,
    Kernel.partialTraj_self, Kernel.id_apply]
  simp [p]

private lemma lift_st (n : ℕ) (ω : PathRD) (h : ω 0 = default) :
    liftHist n (St ω n) = frestrictLe (π := fun _ : ℕ => Obs) n ω := by
  funext i
  by_cases hi : i.1 = 0
  · simp [liftHist, hi, frestrictLe, h]
  · simp only [liftHist, dif_neg hi, St, Nat.sub_add_cancel (show 1 ≤ i.1 by omega)]; rfl

private lemma continue_path (M : Model) (c : ℝ) (t : ℕ) {F : EReal × PathRD → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ ω, F (Zt ω t, ω) ∂law M c) =
    ∫⁻ ω, ∫⁻ p, F (Zt ω t, p) ∂continuation M c (t+1) (St ω (t+1)) ∂law M c := by
  let K := Kernel.traj (X := fun _ => Obs) (trajKernel M c)
  let i : Iic (t+1) := ⟨t+1, mem_Iic.mpr le_rfl⟩
  let G := fun p : (Iic (t+1) → Obs) × PathRD => F ((p.1 i).1, p.2)
  have hG : Measurable G := by unfold G; fun_prop
  have hm : Measurable (fun p : Iic (t+1) → Obs => ∫⁻ z, G (p,z) ∂K (t+1) p) :=
    hG.lintegral_kernel_prod_right' (κ := Kernel.traj (X := fun _ => Obs) (trajKernel M c) (t+1))
  have he : (law M c).map (frestrictLe (t+1)) ⊗ₘ K (t+1) =
      (law M c).map (fun ω => (frestrictLe (t+1) ω, ω)) := by
    rw [path_law, Kernel.traj_map_frestrictLe_apply]
    exact Kernel.partialTraj_compProd_traj (Nat.zero_le _) _
  have hh := congrArg (fun m => ∫⁻ p, G p ∂m) he
  rw [Measure.lintegral_compProd hG, lintegral_map hm (measurable_frestrictLe _),
    lintegral_map hG (by fun_prop)] at hh
  refine hh.symm.trans (lintegral_congr_ae ?_)
  filter_upwards [dummy M c] with ω hω
  unfold continuation
  rw [Kernel.comap_apply, lift_st _ _ hω]
  rfl

private lemma split_path (M : Model) (c : ℝ) (t : ℕ) :
    (law M c).map (fun ω => (Zt ω t, ω)) =
      (((law M c) ⊗ₘ zK M t) ⊗ₘ futureK M c t).map (fun p => (p.1.2, p.2)) := by
  apply Measure.ext_of_lintegral
  intro F hF
  let H := fun p : (Iic t → Obs) × Obs =>
    ∫⁻ w, F (p.2.1, w) ∂continuation M c (t+1) (appendObs (dropDummy t p.1) p.2)
  have hH : Measurable H := by
    let k := (continuation M c (t+1)).comap (fun p : (Iic t → Obs) × Obs =>
      appendObs (dropDummy t p.1) p.2) (append_meas ((measurable_dropDummy t).comp measurable_fst) measurable_snd)
    have hi : IsMarkovKernel k := by unfold k; infer_instance
    have hh : Measurable (fun p : ((Iic t → Obs) × Obs) × PathRD => F (p.1.2.1, p.2)) := by fun_prop
    exact hh.lintegral_kernel_prod_right' (κ := k)
  have hG : Measurable (fun p : (PathRD × EReal) × PathRD => F (p.1.2, p.2)) := by fun_prop
  rw [lintegral_map hF (by unfold Zt; fun_prop), lintegral_map hF (by fun_prop),
    Measure.lintegral_compProd hG,
    Measure.lintegral_compProd (hG.lintegral_kernel_prod_right' (κ := futureK M c t)),
    continue_path M c t hF]
  simp only [st_succ]
  refine (traj_ind (Measure.dirac default) (trajKernel M c) t hH).trans ?_
  apply lintegral_congr
  intro ω
  let r := frestrictLe (π := fun _ : ℕ => Obs) t ω
  have hm : Measurable (fun o => H (r,o)) := hH.comp (measurable_const.prodMk measurable_id)
  rw [trajKernel, Kernel.comap_apply, stepKernel, Kernel.lintegral_map _ (measurable_obsOf c) _ hm]
  have hcomp := hm.comp (measurable_obsOf c)
  simp only [Function.comp_def] at hcomp
  rw [Kernel.lintegral_compProd _ _ _ hcomp]
  change (∫⁻ z, ∫⁻ y, H (r, z, thr c z, y) ∂M.kY t (St ω t, z, thr c z) ∂M.kZ t (St ω t)) =
    ∫⁻ z, ∫⁻ p, F (z,p) ∂forcedLaw M c t (St ω t) z (thr c z) ∂M.kZ t (St ω t)
  apply lintegral_congr
  intro z
  symm
  exact Measure.lintegral_bind (((continuation M c (t+1)).measurable.comp appendInput_meas).comp
    ((measurable_const (a := (St ω t, z, thr c z))).prodMk measurable_id)).aemeasurable
    (hF.comp (measurable_const.prodMk measurable_id)).aemeasurable

private def W (K : ℝ → ℝ) (c h : ℝ) (j : ℕ) (a : Bool) (z : EReal) : ℝ :=
  if z ≠ ⊥ ∧ thr c z = a then K (|z.toReal-c|/h) / h * (|z.toReal-c|/h)^j else 0

private lemma w_meas {K : ℝ → ℝ} (hK : KernelOK K) (c h : ℝ) (j : ℕ) (a : Bool) :
    Measurable (W K c h j a) := by
  unfold W
  apply Measurable.ite
  · exact (measurableSet_singleton (⊥ : EReal)).compl.inter
      (measurableSet_eq_fun (measurable_thr c) measurable_const)
  · have := hK.1.measurable
    fun_prop
  · exact measurable_const

private lemma w_positive {K : ℝ → ℝ} (hK : KernelOK K) {h : ℝ} (hh : 0 < h)
    (c : ℝ) (j : ℕ) (a : Bool) (z : EReal) : 0 ≤ W K c h j a z := by
  unfold W
  split
  · exact mul_nonneg (div_nonneg (hK.2.1 _) hh.le) (by positivity)
  · exact le_rfl

private lemma w_support {K : ℝ → ℝ} (hK : KernelOK K) {h : ℝ} (hh : 0 < h)
    {c : ℝ} {j : ℕ} {a : Bool} {z : EReal} (hz : W K c h j a z ≠ 0) :
    z ≠ ⊥ ∧ thr c z = a ∧ |z.toReal-c| ≤ h := by
  unfold W at hz
  split at hz
  · rename_i he
    refine ⟨he.1, he.2, ?_⟩
    by_contra! hn
    have h1 := hK.2.2.1 (|z.toReal-c|/h) (by rw [abs_of_nonneg (by positivity)]; exact (lt_div_iff₀ hh).mpr (by simpa))
    simp [h1] at hz
  · exact (hz rfl).elim

private lemma w_bound {K : ℝ → ℝ} (hK : KernelOK K) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ c h, 0 < h → ∀ j a z, |W K c h j a z| ≤ D/h := by
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hK.1.continuousOn
  have hp := (norm_nonneg _).trans (hD 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨D, hp, fun c h hh j a z => ?_⟩
  by_cases hz : W K c h j a z = 0
  · rw [hz, abs_zero]; positivity
  have hs := w_support hK hh hz
  have hu : |z.toReal-c|/h ≤ 1 := (div_le_one hh).mpr hs.2.2
  rw [abs_of_nonneg (w_positive hK hh _ _ _ _), W, if_pos ⟨hs.1, hs.2.1⟩]
  exact (mul_le_of_le_one_right (div_nonneg (hK.2.1 _) hh.le) (pow_le_one₀ (by positivity) hu)).trans
    (div_le_div_of_nonneg_right ((le_abs_self _).trans (hD _ ⟨by positivity, hu⟩)) hh.le)

private lemma w_int {K : ℝ → ℝ} (hK : KernelOK K) {h : ℝ} (hh : 0 < h) (c : ℝ) (j : ℕ)
    (a : Bool) (μ : Measure EReal) [IsFiniteMeasure μ] : Integrable (W K c h j a) μ := by
  obtain ⟨D, _, hD⟩ := w_bound hK
  exact Integrable.of_bound (w_meas hK _ _ _ _).aestronglyMeasurable (D/h)
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hD c h hh j a z)

private def sideSet (c h : ℝ) (a : Bool) : Set ℝ :=
  if a then Set.Icc c (c+h) else Set.Ico (c-h) c

private lemma sideSet_meas (c h : ℝ) (a : Bool) : MeasurableSet (sideSet c h a) := by
  cases a <;> simp [sideSet, measurableSet_Icc, measurableSet_Ico]

private lemma sideSet_band {c h x : ℝ} {a : Bool} (hx : x ∈ sideSet c h a) : |x-c| ≤ h := by
  cases a <;> simp [sideSet] at hx <;> rw [abs_le] <;> constructor <;> linarith

private lemma sideSet_weight {K : ℝ → ℝ} (hK : KernelOK K) {h : ℝ} (hh : 0 < h)
    (c : ℝ) (j : ℕ) (a : Bool) :
    (fun x : ℝ => W K c h j a x) = (sideSet c h a).indicator
      (fun x => K (|x-c|/h) / h * (|x-c|/h)^j) := by
  funext x
  by_cases hx : x ∈ sideSet c h a
  · rw [Set.indicator_of_mem hx]
    have he : thr c x = a := by
      cases a <;> simp [sideSet] at hx <;> simp [thr, hx.1, hx.2]
    simp [W, he]
  · rw [Set.indicator_of_notMem hx]
    by_contra hn
    have hs := w_support hK hh hn
    have hb := hs.2.2
    rw [EReal.toReal_coe, abs_le] at hb
    apply hx
    rw [← hs.2.1]
    by_cases hxc : c ≤ x
    · simp [sideSet, thr, hxc]; linarith
    · have hxc' := lt_of_not_ge hxc
      simp [sideSet, thr, hxc, hxc']; linarith

private lemma plain_mass (K : ℝ → ℝ) (c : ℝ) {h : ℝ} (hh : 0 < h) (j : ℕ) (a : Bool) :
    (∫ x in sideSet c h a, K (|x-c|/h) / h * (|x-c|/h)^j) = kappa K j := by
  let f := fun x => K (|x-c|/h) / h * (|x-c|/h)^j
  have step (u : ℝ) (hu : u ∈ Set.uIcc (0:ℝ) 1) :
      f (c+h*u) = (u^j * K u)/h ∧ f (c-h*u) = (u^j * K u)/h := by
    rw [Set.uIcc_of_le zero_le_one] at hu
    have he : |h*u|/h = u := by rw [abs_of_nonneg (mul_nonneg hh.le hu.1), mul_div_cancel_left₀ _ hh.ne']
    unfold f
    simp only [add_sub_cancel_left, sub_sub_cancel_left, abs_neg, he]
    constructor <;> ring
  have he : (∫ x in sideSet c h a, f x) = h * (∫ u in (0:ℝ)..1, (u^j*K u)/h) := by
    cases a with
    | true =>
      simp only [sideSet, if_true, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (show c ≤ c+h by linarith)]
      rw [← intervalIntegral.integral_congr (f := fun u => f (c+h*u)) (fun u hu => (step u hu).1),
        intervalIntegral.integral_comp_add_mul f hh.ne', smul_eq_mul, mul_zero, add_zero, mul_one,
        mul_inv_cancel_left₀ hh.ne']
    | false =>
      simp only [sideSet, Bool.false_eq_true, if_false, integral_Ico_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (show c-h ≤ c by linarith)]
      rw [← intervalIntegral.integral_congr (f := fun u => f (c-h*u)) (fun u hu => (step u hu).2),
        intervalIntegral.integral_comp_sub_mul f hh.ne', smul_eq_mul, mul_zero, sub_zero, mul_one,
        mul_inv_cancel_left₀ hh.ne']
  rw [intervalIntegral.integral_div, mul_div_cancel₀ _ hh.ne'] at he
  exact he

private lemma mass_bounds {M : Model} {T : ℕ∞} {f : DensityRD} (hf : IsRunningDensity M T f)
    {K : ℝ → ℝ} (hK : KernelOK K) {t : ℕ} (ht : (t : ℕ∞) ≤ T) (s : PHist t)
    {h c l r : ℝ} (hh : 0 < h) (hr : 0 ≤ r) (j : ℕ) (a : Bool)
    (hb : ∀ x, |x-c| ≤ h → l ≤ f t s x ∧ f t s x ≤ r) :
    l * kappa K j ≤ (∫ z, W K c h j a z ∂M.kZ t s) ∧
    (∫ z, W K c h j a z ∂M.kZ t s) ≤ r * kappa K j := by
  let μ := M.kZ t s
  let F := fun x => ENNReal.ofReal (f t s x)
  let b := fun x : ℝ => K (|x-c|/h) / h * (|x-c|/h)^j
  let ν := volume.restrict (sideSet c h a)
  have hm : μ.comap Real.toEReal = volume.withDensity F := by
    ext B hB
    rw [EReal.measurableEmbedding_coe.comap_apply, withDensity_apply _ hB]
    exact (hf t ht s).2 B hB
  have he : (∫ z, W K c h j a z ∂μ) = ∫ x, b x ∂ν.withDensity F := by
    have he' : (∫ z, W K c h j a z ∂μ) =
        ∫ z in Set.range Real.toEReal, W K c h j a z ∂μ := by
      rw [← integral_indicator EReal.measurableEmbedding_coe.measurableSet_range]
      apply integral_congr_ae
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp (M.noTop t s)] with z hz
      by_cases hzb : z = ⊥
      · simp [Set.indicator, hzb, W]
      · exact (Set.indicator_of_mem (show z ∈ Set.range Real.toEReal from
          ⟨z.toReal, EReal.coe_toReal hz hzb⟩) _).symm
    rw [he', ← EReal.measurableEmbedding_coe.map_comap, EReal.measurableEmbedding_coe.integral_map,
      hm, sideSet_weight hK hh, integral_indicator (sideSet_meas c h a),
      restrict_withDensity (sideSet_meas c h a)]
  have hbo : 0 ≤ᵐ[ν.withDensity F] b := ae_of_all _ fun x =>
    mul_nonneg (div_nonneg (hK.2.1 _) hh.le) (by positivity)
  have h1 : ENNReal.ofReal l • ν ≤ ν.withDensity F := by
    rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem (sideSet_meas c h a)] with x hx
    exact ENNReal.ofReal_le_ofReal (hb x (sideSet_band hx)).1
  have h2 : ν.withDensity F ≤ ENNReal.ofReal r • ν := by
    rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem (sideSet_meas c h a)] with x hx
    exact ENNReal.ofReal_le_ofReal (hb x (sideSet_band hx)).2
  have hi : Integrable b ν := by
    have hc : Continuous b := by have := hK.1; unfold b; fun_prop
    apply (hc.integrableOn_Icc (a := c-h) (b := c+h)).mono_set
    intro x hx
    have h := abs_le.mp (sideSet_band hx)
    exact ⟨by linarith, by linarith⟩
  have hir := hi.smul_measure (ENNReal.ofReal_ne_top (r := r))
  have hp : 0 ≤ kappa K j := intervalIntegral.integral_nonneg zero_le_one fun _ h =>
    mul_nonneg (pow_nonneg h.1 _) (hK.2.1 _)
  have heq : (∫ x, b x ∂ν) = kappa K j := plain_mass K c hh j a
  have hl' := integral_mono_measure h1 hbo (hir.mono_measure h2)
  have hr' := integral_mono_measure h2 (ae_of_all _ fun x =>
    show 0 ≤ b x from mul_nonneg (div_nonneg (hK.2.1 _) hh.le) (by positivity)) hir
  rw [integral_smul_measure, heq, smul_eq_mul] at hl' hr'
  rw [ENNReal.toReal_ofReal hr] at hr'
  rw [he]
  have hl0 : l ≤ (ENNReal.ofReal l).toReal := le_max_left _ _
  exact ⟨(mul_le_mul_of_nonneg_right hl0 hp).trans hl', hr'⟩

private lemma nonneg_kappa {K : ℝ → ℝ} (hK : KernelOK K) (j : ℕ) : 0 ≤ kappa K j :=
  intervalIntegral.integral_nonneg zero_le_one fun _ h => mul_nonneg (pow_nonneg h.1 _) (hK.2.1 _)

private lemma small_radius {g : ℝ → ℝ} {c : ℝ} (hc : ContinuousAt g c) {h : ℕ → ℝ}
    (ht : Tendsto h atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x, |x-c| ≤ h n → |g x - g c| ≤ ε := by
  obtain ⟨δ, hδ, he⟩ := Metric.continuousAt_iff.mp hc ε hε
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with n hn
  intro x hx
  simpa only [Real.dist_eq] using (he (x := x) (by rw [Real.dist_eq]; exact hx.trans_lt hn)).le

private lemma mass_limit {M : Model} {T : ℕ∞} {f : DensityRD} (hf : IsRunningDensity M T f)
    {K : ℝ → ℝ} (hK : KernelOK K) {t : ℕ} (ht : (t : ℕ∞) ≤ T) (s : PHist t)
    {h : ℕ → ℝ} {c : ℝ} (hh : ∀ n, 0 < h n) (h0 : Tendsto h atTop (𝓝 0)) (j : ℕ) (a : Bool)
    (hc : ContinuousAt (f t s) c) :
    Tendsto (fun n => ∫ z, W K c (h n) j a z ∂M.kZ t s) atTop (𝓝 (f t s c * kappa K j)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / (kappa K j + 1)
  have hk := nonneg_kappa hK j
  have hδ : 0 < δ := by unfold δ; positivity
  have hδk : δ * kappa K j < ε := by
    have he : δ * (kappa K j + 1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  filter_upwards [small_radius hc h0 hδ] with n hn
  have hp : 0 ≤ f t s c + δ := add_nonneg ((hf t ht s).1 c) hδ.le
  have hb := mass_bounds hf hK ht s (c := c) (l := f t s c - δ) (hh n) hp j a
    (fun x hx => by have he := abs_le.mp (hn x hx); constructor <;> linarith)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hb.1, hb.2]

private lemma localized_bound {M : Model} {t : ℕ} {s : PHist t}
    {K : ℝ → ℝ} (hK : KernelOK K) {h : ℝ} (hh : 0 < h) {c : ℝ} (j : ℕ) (a : Bool)
    {q : EReal → ℝ} {B : ℝ} (hq : ∀ x : ℝ, |x-c| ≤ h → |q x| ≤ B) :
    ∀ᵐ z ∂M.kZ t s, ‖W K c h j a z * q z‖ ≤ W K c h j a z * B := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (M.noTop t s)] with z hz
  by_cases he : W K c h j a z = 0
  · simp [he]
  have hs := w_support hK hh he
  have hq' := hq z.toReal hs.2.2
  rw [EReal.coe_toReal hz hs.1] at hq'
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (w_positive hK hh _ _ _ _)]
  exact mul_le_mul_of_nonneg_left hq' (w_positive hK hh _ _ _ _)

private lemma localized_limit {M : Model} {T : ℕ∞} {f : DensityRD} (hf : IsRunningDensity M T f)
    {K : ℝ → ℝ} (hK : KernelOK K) {t : ℕ} (ht : (t : ℕ∞) ≤ T) (s : PHist t)
    {h : ℕ → ℝ} {c : ℝ} (hh : ∀ n, 0 < h n) (h0 : Tendsto h atTop (𝓝 0)) (j : ℕ) (a : Bool)
    (hc : ContinuousAt (f t s) c) {q : EReal → ℝ} (hm : Measurable q)
    (hq : ContinuousAt (fun x : ℝ => q x) c) :
    Tendsto (fun n => ∫ z, W K c (h n) j a z * q z ∂M.kZ t s) atTop
      (𝓝 (kappa K j * (q c * f t s c))) := by
  let m := fun n => ∫ z, W K c (h n) j a z ∂M.kZ t s
  have hm' := mass_limit hf hK ht s hh h0 j a hc
  have he : Tendsto (fun n => (∫ z, W K c (h n) j a z * q z ∂M.kZ t s) - m n * q c)
      atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let D := f t s c * kappa K j + 1
    have hD : 0 < D := by
      have := (hf t ht s).1 c
      have := nonneg_kappa hK j
      unfold D; positivity
    let δ := ε / D
    have hδ : 0 < δ := div_pos hε hD
    filter_upwards [small_radius hq h0 hδ, hm'.eventually
      (gt_mem_nhds (show f t s c * kappa K j < D by unfold D; linarith))] with n hn hmn
    let w := W K c (h n) j a
    have hi : Integrable w (M.kZ t s) := w_int hK (hh n) c j a _
    have hb := localized_bound (M := M) (s := s) hK (hh n) (c := c) j a
      (q := fun z => q z - q c) hn
    have he := norm_integral_le_of_norm_le (hi.mul_const δ) hb
    rw [integral_mul_const] at he
    have hi' : Integrable (fun z => w z * (q z - q c)) (M.kZ t s) :=
      (hi.mul_const δ).mono' (((w_meas hK _ _ _ _).mul (hm.sub measurable_const)).aestronglyMeasurable) hb
    have heq : (∫ z, w z * q z ∂M.kZ t s) =
        (∫ z, w z * (q z - q c) ∂M.kZ t s) + m n * q c := by
      unfold m
      rw [← integral_mul_const, ← integral_add hi' (hi.mul_const (q c))]
      apply integral_congr_ae
      filter_upwards with z
      change w z * q z = w z * (q z - q c) + w z * q c
      ring
    rw [dist_zero_right, heq, add_sub_cancel_right]
    exact he.trans_lt ((mul_lt_mul_of_pos_right hmn hδ).trans_eq (mul_div_cancel₀ _ hD.ne'))
  have hl := he.add (hm'.mul_const (q c))
  rw [zero_add, show f t s c * kappa K j * q c = kappa K j * (q c * f t s c) by ring] at hl
  exact hl.congr (fun n => sub_add_cancel _ _)

private lemma z_meas (t : ℕ) : Measurable (fun ω => Zt ω t) :=
  measurable_fst.comp (measurable_pi_apply _)

private lemma score_finite (M : Model) (c : ℝ) (t : ℕ) : ∀ᵐ ω ∂law M c, Zt ω t ≠ ⊤ := by
  let F : EReal × PathRD → ℝ≥0∞ := (Prod.fst ⁻¹' {(⊤ : EReal)}).indicator 1
  have hf : Measurable F := measurable_const.indicator (measurable_fst (measurableSet_singleton _))
  have he := congrArg (fun μ => ∫⁻ p, F p ∂μ) (split_path M c t)
  have hm : Measurable (fun p : (PathRD × EReal) × PathRD => F (p.1.2, p.2)) := by fun_prop
  rw [lintegral_map hf (show Measurable (fun ω => (Zt ω t,ω)) from (z_meas t).prodMk measurable_id),
    lintegral_map hf (by fun_prop),
    Measure.lintegral_compProd hm,
    Measure.lintegral_compProd (hm.lintegral_kernel_prod_right' (κ := futureK M c t))] at he
  have h0 (ω : PathRD) : (∫⁻ z, ∫⁻ p, F (z,p) ∂futureK M c t (ω,z) ∂zK M t ω) = 0 := by
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (M.noTop t (St ω t))] with z hz
    simp [F, Set.indicator, show z ≠ ⊤ from hz]
  simp_rw [h0, lintegral_zero] at he
  rw [ae_iff]
  simp only [ne_eq, not_not]
  exact (lintegral_indicator_one ((z_meas t) (measurableSet_singleton ⊤))).symm.trans he

private def qVal (M : Model) (c : ℝ) (t : ℕ) (a : Bool) (F : PathRD → ℝ) (s : PHist t)
    (z : EReal) := ∫ p, F p ∂forcedK M c t (s,z,a)

private lemma qval_meas (M : Model) (c : ℝ) (t : ℕ) (a : Bool) {F : PathRD → ℝ} (hF : Measurable F) :
    Measurable (fun p : PHist t × EReal => qVal M c t a F p.1 p.2) :=
  (hF.stronglyMeasurable.integral_kernel (κ := forcedK M c t)).measurable.comp
    (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))

private lemma weight_product_int (M : Model) (c : ℝ) (t : ℕ) {K : ℝ → ℝ} (hK : KernelOK K)
    {h : ℝ} (hh : 0 < h) (j : ℕ) (a : Bool) {F : PathRD → ℝ} (hi : Integrable F (law M c)) :
    Integrable (fun ω => W K c h j a (Zt ω t) * F ω) (law M c) := by
  obtain ⟨D, _, hD⟩ := w_bound hK
  exact hi.bdd_mul ((w_meas hK c h j a).comp (z_meas t)).aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hD c h hh j a (Zt ω t))

private lemma weight_conditional (M : Model) (c : ℝ) (t : ℕ) {K : ℝ → ℝ} (hK : KernelOK K)
    {h : ℝ} (hh : 0 < h) (j : ℕ) (a : Bool) {F : PathRD → ℝ} (hf : Measurable F)
    (hi : Integrable F (law M c)) :
    (∫ ω, W K c h j a (Zt ω t) * F ω ∂law M c) =
      ∫ ω, ∫ z, W K c h j a z * qVal M c t a F (St ω t) z ∂M.kZ t (St ω t) ∂law M c := by
  let g := fun p : EReal × PathRD => W K c h j a p.1 * F p.2
  let G := fun p : (PathRD × EReal) × PathRD => g (p.1.2,p.2)
  let ρ := (law M c ⊗ₘ zK M t) ⊗ₘ futureK M c t
  have hg : Measurable g := ((w_meas hK _ _ _ _).comp measurable_fst).mul (hf.comp measurable_snd)
  have hg' : Measurable G := hg.comp (by fun_prop)
  have hm : Measurable (fun p : (PathRD × EReal) × PathRD => (p.1.2,p.2)) := by fun_prop
  have hw : Integrable g ((law M c).map (fun ω => (Zt ω t,ω))) :=
    (integrable_map_measure hg.aestronglyMeasurable ((z_meas t).prodMk measurable_id).aemeasurable).mpr
      (weight_product_int M c t hK hh j a hi)
  rw [split_path] at hw
  have hG : Integrable G ρ := hw.comp_measurable hm
  let A := fun r => ∫ p, G (r,p) ∂futureK M c t r
  have hA : Integrable A (law M c ⊗ₘ zK M t) := by
    apply ((Measure.integrable_compProd_iff hG.1).mp hG).2.mono'
      (hg'.stronglyMeasurable.integral_kernel_prod_right' (κ := futureK M c t)).aestronglyMeasurable
    exact ae_of_all _ fun _ => norm_integral_le_integral_norm _
  have eq := integral_map (μ := law M c) (φ := fun ω => (Zt ω t,ω))
    ((z_meas t).prodMk measurable_id).aemeasurable hg.aestronglyMeasurable
  rw [split_path, integral_map hm.aemeasurable hg.aestronglyMeasurable] at eq
  refine eq.symm.trans ((Measure.integral_compProd hG).trans ((Measure.integral_compProd hA).trans ?_))
  apply integral_congr_ae
  filter_upwards with ω
  apply integral_congr_ae
  filter_upwards with z
  dsimp only [A, G, g]
  rw [integral_const_mul]
  by_cases hz : W K c h j a z = 0
  · simp [hz]
  · unfold futureK qVal
    rw [Kernel.comap_apply]
    simp only [(w_support hK hh hz).2.1]

private lemma period_dom {M : Model} {T : ℕ∞} {γ c : ℝ} {f : DensityRD} {K : ℝ → ℝ}
    {η : ℝ} {Bf Bm : (t : ℕ) → PHist t → ℝ} (hγ : DiscountOK T γ)
    (h5 : Assumption5Env M T γ c f K η Bf Bm) :
    (∀ t : ℕ, (t : ℕ∞) ≤ T → Integrable (fun ω => Bm t (St ω t) * Bf t (St ω t)) (law M c)) ∧
    Summable (fun t : ℕ => if (t : ℕ∞) ≤ T then γ ^ t *
      (∫ ω, Bm t (St ω t) * Bf t (St ω t) ∂law M c) else 0) := by
  let μ := law M c
  let W := fun t ω => Bm t (St ω t) * Bf t (St ω t)
  let e := fun (t : ℕ) ω => if (t : ℕ∞) ≤ T then ENNReal.ofReal (γ ^ t * W t ω) else 0
  have hm (t : ℕ) (ht : (t : ℕ∞) ≤ T) : Measurable (W t) := by
    obtain ⟨a, b, _⟩ := h5.2.2.2.1 t ht
    exact (b.comp (st_meas t)).mul (a.comp (st_meas t))
  have he (t) : Measurable (e t) := by
    by_cases ht : (t : ℕ∞) ≤ T
    · simp only [e, if_pos ht]; exact ((hm t ht).const_mul _).ennreal_ofReal
    · simp only [e, if_neg ht]; exact measurable_const
  have hs : (∑' t, ∫⁻ ω, e t ω ∂μ) < ∞ := by
    rw [← lintegral_tsum (fun t => (he t).aemeasurable)]
    simpa only [e, W, μ, mul_assoc] using h5.2.2.2.2.1
  have hp (t : ℕ) (ht : (t : ℕ∞) ≤ T) :
      (∫⁻ ω, e t ω ∂μ) = ENNReal.ofReal (γ ^ t) * ∫⁻ ω, ENNReal.ofReal (W t ω) ∂μ := by
    simp only [e, if_pos ht, ENNReal.ofReal_mul (pow_nonneg hγ.1.le t)]
    exact lintegral_const_mul _ (hm t ht).ennreal_ofReal
  have hw0 (t : ℕ) (ht : (t : ℕ∞) ≤ T) : ∀ᵐ ω ∂μ, 0 ≤ W t ω := by
    filter_upwards [(h5.2.2.2.1 t ht).2.2] with ω h
    exact mul_nonneg (zero_le_one.trans h.1) ((zero_le_one.trans (le_max_right _ _)).trans
      (h.2 c (by simpa using h5.2.2.1.le)).1)
  have hi (t : ℕ) (ht : (t : ℕ∞) ≤ T) : Integrable (W t) μ := by
    have h : (∫⁻ ω, e t ω ∂μ) < ∞ := (ENNReal.le_tsum t).trans_lt hs
    rw [hp t ht] at h
    have hn : (∫⁻ ω, ENNReal.ofReal (W t ω) ∂μ) < ∞ := by
      by_contra! htop
      rw [top_le_iff.mp htop, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (pow_pos hγ.1 _))] at h
      exact lt_irrefl _ h
    refine ⟨(hm t ht).aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
    exact lt_of_eq_of_lt (lintegral_congr_ae ((hw0 t ht).mono fun _ h => Real.enorm_of_nonneg h)) hn
  refine ⟨hi, (ENNReal.summable_toReal hs.ne).congr ?_⟩
  intro t
  by_cases ht : (t : ℕ∞) ≤ T
  · rw [if_pos ht, hp t ht, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hγ.1.le _),
      ← integral_eq_lintegral_of_nonneg_ae (hw0 t ht) (hi t ht).1]
  · simp only [e, if_neg ht, lintegral_zero, ENNReal.toReal_zero]

private def localAvg (M : Model) (c : ℝ) (K : ℝ → ℝ) (h : ℝ) (j : ℕ) (a : Bool)
    (t : ℕ) (F : PathRD → ℝ) (ω : PathRD) : ℝ :=
  ∫ z, W K c h j a z * qVal M c t a F (St ω t) z ∂M.kZ t (St ω t)

private lemma avg_meas (M : Model) (c : ℝ) {K : ℝ → ℝ} (hK : KernelOK K) (h : ℝ) (j : ℕ)
    (a : Bool) (t : ℕ) {F : PathRD → ℝ} (hm : Measurable F) :
    Measurable (localAvg M c K h j a t F) := by
  have hq := qval_meas M c t a hm
  have hg : Measurable (fun p : PHist t × EReal => W K c h j a p.2 * qVal M c t a F p.1 p.2) :=
    ((w_meas hK _ _ _ _).comp measurable_snd).mul hq
  exact (hg.stronglyMeasurable.integral_kernel_prod_right' (κ := M.kZ t)).measurable.comp (st_meas t)

private lemma avg_bound {M : Model} {T : ℕ∞} {γ c : ℝ} {f : DensityRD} {K : ℝ → ℝ}
    {η : ℝ} {Bf Bm : (t : ℕ) → PHist t → ℝ} (hf : IsRunningDensity M T f)
    (h5 : Assumption5Env M T γ c f K η Bf Bm) {h : ℝ} (hh : 0 < h) (hh' : h ≤ η)
    (j : ℕ) (a : Bool) {t : ℕ} (ht : (t : ℕ∞) ≤ T) (F : PathRD → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ᵐ ω ∂law M c, ∀ x : ℝ, |x-c| ≤ η → |qVal M c t a F (St ω t) x| ≤ D*Bm t (St ω t)) :
    ∀ᵐ ω ∂law M c, ‖localAvg M c K h j a t F ω‖ ≤
      (D * kappa K j) * (Bm t (St ω t) * Bf t (St ω t)) := by
  filter_upwards [hb, (h5.2.2.2.1 t ht).2.2] with ω hω he
  have hh0 : 0 ≤ Bf t (St ω t) := (zero_le_one.trans (le_max_right _ _)).trans
    (he.2 c (by simpa using h5.2.2.1.le)).1
  have hm := (mass_bounds hf h5.1 ht (St ω t) (c := c) (l := 0) hh hh0 j a
    (fun x hx => ⟨(hf t ht _).1 x, (le_max_left _ _).trans (he.2 x (hx.trans hh')).1⟩)).2
  have hi := w_int h5.1 hh c j a (M.kZ t (St ω t))
  have hz := localized_bound (M := M) (s := St ω t) h5.1 hh (c := c) j a
    (q := qVal M c t a F (St ω t)) (fun x hx => hω x (hx.trans hh'))
  refine (norm_integral_le_of_norm_le (hi.mul_const _) hz).trans ?_
  rw [integral_mul_const]
  exact (mul_le_mul_of_nonneg_right hm (mul_nonneg hD (zero_le_one.trans he.1))).trans_eq (by ring)

private lemma qval_fixed (M : Model) (c : ℝ) (t : ℕ) (a : Bool) {F : PathRD → ℝ}
    (hm : Measurable F) (s : PHist t) : Measurable (qVal M c t a F s) := by
  have hk := (hm.stronglyMeasurable.integral_kernel (κ := forcedK M c t)).measurable
  have hp : Measurable (fun z : EReal => (s,z,a)) := by fun_prop
  exact hk.comp hp

private lemma avg_limit {M : Model} {T : ℕ∞} {γ c : ℝ} {f : DensityRD} {K : ℝ → ℝ}
    {η : ℝ} {Bf Bm : (t : ℕ) → PHist t → ℝ} (hγ : DiscountOK T γ)
    (hf : Assumption3 M T γ c f) (h5 : Assumption5Env M T γ c f K η Bf Bm)
    {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (h0 : Tendsto h atTop (𝓝 0)) (j : ℕ) (a : Bool)
    {t : ℕ} (ht : (t : ℕ∞) ≤ T) {F : PathRD → ℝ} (hm : Measurable F)
    (hi : Integrable F (law M c)) {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ᵐ ω ∂law M c, ∀ x : ℝ, |x-c| ≤ η → |qVal M c t a F (St ω t) x| ≤ D*Bm t (St ω t))
    (hc : ∀ᵐ ω ∂law M c, ContinuousAt (fun x : ℝ => qVal M c t a F (St ω t) x) c) :
    Tendsto (fun n => ∫ ω, W K c (h n) j a (Zt ω t) * F ω ∂law M c) atTop
      (𝓝 (kappa K j * ∫ ω, qVal M c t a F (St ω t) c * f t (St ω t) c ∂law M c)) := by
  let H := fun n => localAvg M c K (h n) j a t F
  let G := fun ω => kappa K j * (qVal M c t a F (St ω t) c * f t (St ω t) c)
  let B := fun ω => (D * kappa K j) * (Bm t (St ω t) * Bf t (St ω t))
  have hl : Tendsto (fun n => ∫ ω, H n ω ∂law M c) atTop (𝓝 (∫ ω, G ω ∂law M c)) := by
    refine tendsto_integral_filter_of_dominated_convergence B
      (Eventually.of_forall (fun n => (avg_meas M c h5.1 (h n) j a t hm).aestronglyMeasurable)) ?_
      (((period_dom hγ h5).1 t ht).const_mul _) ?_
    · filter_upwards [h0.eventually (ge_mem_nhds h5.2.2.1)] with n hn
      exact avg_bound hf.1 h5 (hh n) hn j a ht F hD hb
    · filter_upwards [hf.2.1 t ht, hc] with ω hd hq
      exact localized_limit hf.1 h5.1 ht (St ω t) hh h0 j a hd
        (qval_fixed M c t a hm (St ω t)) hq
  unfold G at hl
  rw [integral_const_mul] at hl
  exact hl.congr (fun n => (weight_conditional M c t h5.1 (hh n) j a hm hi).symm)

private lemma horizon_le {T : ℕ∞} {Tn : ℕ → ℕ} (ho : ObservedHorizon T Tn) (n : ℕ) :
    (Tn n : ℕ∞) ≤ T := by
  by_cases h : T = ⊤
  · rw [h]; exact le_top
  · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp h
    rw [ho.1 m hm.symm n, hm]

private lemma horizon_eventually {T : ℕ∞} {Tn : ℕ → ℕ} (ho : ObservedHorizon T Tn) {t : ℕ}
    (ht : (t : ℕ∞) ≤ T) : ∀ᶠ n in atTop, t ≤ Tn n := by
  by_cases h : T = ⊤
  · exact (ho.2 h).eventually (eventually_ge_atTop t)
  · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp h
    refine Eventually.of_forall fun n => ?_
    rw [ho.1 m hm.symm n]
    exact ENat.natCast_le_natCast.mp (ht.trans_eq hm.symm)

private lemma full_limit {M : Model} {T : ℕ∞} {γ c : ℝ} {f : DensityRD} {K : ℝ → ℝ}
    {η : ℝ} {Bf Bm : (t : ℕ) → PHist t → ℝ} (hγ : DiscountOK T γ)
    (hf : Assumption3 M T γ c f) (h5 : Assumption5Env M T γ c f K η Bf Bm)
    {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (h0 : Tendsto h atTop (𝓝 0)) (j : ℕ) (a : Bool)
    {Tn : ℕ → ℕ} (ho : ObservedHorizon T Tn) (F : ℕ → PathRD → ℝ) (hm : ∀ t, Measurable (F t))
    (hi : ∀ t : ℕ, (t : ℕ∞) ≤ T → Integrable (F t) (law M c)) {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ t : ℕ, (t : ℕ∞) ≤ T → ∀ᵐ ω ∂law M c, ∀ x : ℝ, |x-c| ≤ η →
      |qVal M c t a (F t) (St ω t) x| ≤ D*Bm t (St ω t))
    (hc : ∀ t : ℕ, (t : ℕ∞) ≤ T → ∀ᵐ ω ∂law M c,
      ContinuousAt (fun x : ℝ => qVal M c t a (F t) (St ω t) x) c) :
    Tendsto (fun n => ∫ ω, ∑ t ∈ range (Tn n+1), γ^t * W K c (h n) j a (Zt ω t) * F t ω ∂law M c)
      atTop (𝓝 (kappa K j * dsum T γ (fun t =>
        ∫ ω, qVal M c t a (F t) (St ω t) c * f t (St ω t) c ∂law M c))) := by
  let g := fun n t => if t ≤ Tn n then γ^t *
    (∫ ω, W K c (h n) j a (Zt ω t) * F t ω ∂law M c) else 0
  let G := fun t : ℕ => kappa K j * (if (t : ℕ∞) ≤ T then γ^t *
    (∫ ω, qVal M c t a (F t) (St ω t) c * f t (St ω t) c ∂law M c) else 0)
  have hg (t) : Tendsto (fun n => g n t) atTop (𝓝 (G t)) := by
    by_cases ht : (t : ℕ∞) ≤ T
    · unfold G
      rw [if_pos ht, mul_left_comm]
      refine ((avg_limit hγ hf h5 hh h0 j a ht (hm t) (hi t ht) hD (hb t ht) (hc t ht)).const_mul
        (γ^t)).congr' ?_
      filter_upwards [horizon_eventually ho ht] with n hn
      exact (if_pos hn).symm
    · have hnt (n) : ¬ t ≤ Tn n := fun hle => ht ((ENat.natCast_le_natCast.mpr hle).trans (horizon_le ho n))
      simp only [g, G, if_neg ht, if_neg (hnt _), mul_zero]; exact tendsto_const_nhds
  have hi' := period_dom hγ h5
  have hs : Tendsto (fun n => ∑' t, g n t) atTop (𝓝 (∑' t, G t)) := by
    refine tendsto_tsum_of_dominated_convergence (hi'.2.mul_left (D * kappa K j)) hg ?_
    filter_upwards [h0.eventually (ge_mem_nhds h5.2.2.1)] with n hn
    intro t
    by_cases ht : (t : ℕ∞) ≤ T
    · have he := avg_bound hf.1 h5 (hh n) hn j a ht (F t) hD (hb t ht)
      have hl := norm_integral_le_of_norm_le ((hi'.1 t ht).const_mul (D*kappa K j)) he
      rw [integral_const_mul] at hl
      rw [if_pos ht, mul_left_comm]
      unfold g
      split
      · rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hγ.1.le _),
          weight_conditional M c t h5.1 (hh n) j a (hm t) (hi t ht)]
        exact mul_le_mul_of_nonneg_left hl (pow_nonneg hγ.1.le _)
      · rw [norm_zero]; exact mul_nonneg (pow_nonneg hγ.1.le _) ((norm_nonneg _).trans hl)
    · have hnt : ¬ t ≤ Tn n := fun hle => ht ((ENat.natCast_le_natCast.mpr hle).trans (horizon_le ho n))
      simp only [g, if_neg hnt, if_neg ht, norm_zero, mul_zero, le_refl]
  unfold G at hs
  rw [tsum_mul_left] at hs
  refine hs.congr fun n => ?_
  have hi'' (t) (ht : t ∈ range (Tn n + 1)) : Integrable (fun ω =>
      γ^t * W K c (h n) j a (Zt ω t) * F t ω) (law M c) := by
    simp_rw [mul_assoc]
    exact (weight_product_int M c t h5.1 (hh n) j a (hi t
      ((ENat.natCast_le_natCast.mpr (Nat.le_of_lt_succ (mem_range.mp ht))).trans (horizon_le ho n)))).const_mul _
  rw [integral_finsetSum _ hi'', tsum_eq_sum (s := range (Tn n+1))]
  · apply sum_congr rfl
    intro t ht
    unfold g
    rw [if_pos (Nat.le_of_lt_succ (mem_range.mp ht))]
    simp_rw [mul_assoc, integral_const_mul]
  · intro t ht
    exact if_neg (fun hle => ht (mem_range.mpr (Nat.lt_succ_of_le hle)))

private lemma action_limit {T : ℕ∞} {γ : ℝ} (hγ : DiscountOK T γ) :
    ∃ D : ℝ, ∀ t ω, |retFrom T γ .A t ω| ≤ D := by
  let b : ℕ → ℝ := fun j => if (j : ℕ∞) ≤ T then γ ^ j else 0
  have hb : Summable b := by
    by_cases h : T = ⊤
    · simpa only [b, h, if_pos le_top] using summable_geometric_of_lt_one hγ.1.le (hγ.2.2 h)
    · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp h
      apply summable_of_ne_finset_zero (s := range (m+1))
      intro j hj
      have h' : ¬j ≤ m := by simp only [mem_range] at hj; omega
      simp [b, ← hm, h']
  refine ⟨∑' j, b j, fun t ω => ?_⟩
  let g := fun j : ℕ => if ((t+j : ℕ) : ℕ∞) ≤ T then γ ^ j * At ω (t+j) else 0
  have hg (j : ℕ) : ‖g j‖ ≤ b j := by
    by_cases h : ((t+j : ℕ) : ℕ∞) ≤ T
    · have hj : (j : ℕ∞) ≤ T := (ENat.natCast_le_natCast.mpr (Nat.le_add_left _ _)).trans h
      simp only [g, b, if_pos h, if_pos hj, norm_mul, Real.norm_of_nonneg (pow_nonneg hγ.1.le _)]
      apply mul_le_of_le_one_right (pow_nonneg hγ.1.le _)
      unfold At; split <;> simp
    · simp only [g, if_neg h, norm_zero, b]
      split <;> [exact pow_nonneg hγ.1.le _; exact le_rfl]
  have hs := (hb.of_norm_bounded hg).norm
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hg hb)

private def wt (T : ℕ∞) (γ : ℝ) (j : ℕ) : ℝ := if (j : ℕ∞) ≤ T then γ ^ j else 0

private lemma summable_wt {T : ℕ∞} {γ : ℝ} (h : DiscountOK T γ) : Summable (wt T γ) := by
  by_cases ht : T = ⊤
  · unfold wt
    simpa only [ht, if_pos le_top] using summable_geometric_of_lt_one h.1.le (h.2.2 ht)
  · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp ht
    apply summable_of_ne_finset_zero (s := range (m+1))
    intro j hj
    have h' : ¬j ≤ m := by simp only [mem_range] at hj; omega
    simp [wt, ← hm, h']

private lemma wt_bounds {T : ℕ∞} {γ : ℝ} (h : DiscountOK T γ) (j : ℕ) :
    0 ≤ wt T γ j ∧ wt T γ j ≤ 1 := by
  unfold wt
  split
  · exact ⟨pow_nonneg h.1.le _, pow_le_one₀ h.1.le h.2.1⟩
  · simp

private lemma response_meas (R : Resp) (i : ℕ) : Measurable (fun ω => R.at ω i) := by
  cases R with
  | Y => unfold Resp.at Yt; fun_prop
  | A =>
    unfold Resp.at At
    exact Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const)
      measurable_const measurable_const

private lemma l1_of_second {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {Y : X → ℝ} (hm : Measurable Y) {B : ℝ} (hb : 0 ≤ B)
    (h : (∫⁻ x, ENNReal.ofReal (Y x ^ 2) ∂μ) ≤ ENNReal.ofReal B) :
    Integrable Y μ ∧ (∫ x, ‖Y x‖ ∂μ) ≤ 1 + B := by
  have hi : Integrable (fun x => Y x ^ 2) μ := by
    refine ⟨(hm.pow_const 2).aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
    simp_rw [fun x => Real.enorm_of_nonneg (sq_nonneg (Y x))]
    exact h.trans_lt ENNReal.ofReal_lt_top
  have hp : (∫ x, Y x ^ 2 ∂μ) ≤ B := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg (Y x)) hi.1]
    exact ENNReal.toReal_le_of_le_ofReal hb h
  have ha : Integrable (fun x => 1 + Y x ^ 2) μ := (integrable_const (1:ℝ)).add hi
  have he (x) : ‖Y x‖ ≤ 1 + Y x ^ 2 := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (Y x + 1), sq_nonneg (Y x - 1), sq_nonneg (Y x)]
  have hs := ha.mono' hm.aestronglyMeasurable (ae_of_all _ he)
  refine ⟨hs, (integral_mono hs.norm ha he).trans ?_⟩
  rw [integral_add (integrable_const _) hi, integral_const, probReal_univ, one_smul]
  exact add_le_add_right hp 1

private lemma path_response {M : Model} {T : ℕ∞} {γ c : ℝ} {f : DensityRD} {K : ℝ → ℝ}
    {η : ℝ} {Bf Bm : (t : ℕ) → PHist t → ℝ} (h5 : Assumption5Env M T γ c f K η Bf Bm)
    (R : Resp) : ∃ C : ℝ, 0 ≤ C ∧ ∀ i : ℕ, (i : ℕ∞) ≤ T →
      Integrable (fun ω => R.at ω i) (law M c) ∧ (∫ ω, ‖R.at ω i‖ ∂law M c) ≤ C := by
  obtain ⟨B,hB⟩ := h5.2.2.2.2.2
  refine ⟨1+(1+|B|), by positivity, fun i hi => ?_⟩
  apply l1_of_second (response_meas R i) (show 0 ≤ 1+|B| by positivity)
  cases R with
  | Y =>
    apply le_trans _ ((hB i hi).trans (ENNReal.ofReal_le_ofReal (by linarith [le_abs_self B])))
    apply lintegral_mono
    intro ω
    change ENNReal.ofReal (Yt ω i ^ 2) ≤ ‖Yt ω i‖ₑ ^ 2
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  | A =>
    apply le_trans (b := (∫⁻ _ : PathRD, (1 : ℝ≥0∞) ∂law M c))
    · apply lintegral_mono
      intro ω
      change ENNReal.ofReal (At ω i ^ 2) ≤ 1
      unfold At; split <;> simp
    · simp

private lemma ret_control {M : Model} {T : ℕ∞} {γ c : ℝ} (hγ : DiscountOK T γ) (R : Resp)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ i : ℕ, (i : ℕ∞) ≤ T →
      Integrable (fun ω => R.at ω i) (law M c) ∧ (∫ ω, ‖R.at ω i‖ ∂law M c) ≤ C) (t : ℕ) :
    Integrable (retFrom T γ R t) (law M c) ∧
    (∫ ω, ‖retFrom T γ R t ω‖ ∂law M c) ≤ (∑' i, wt T γ i) * C ∧
    ∀ᵐ ω ∂law M c, Summable (fun i : ℕ => if ((t+i : ℕ) : ℕ∞) ≤ T then
      γ^i * R.at ω (t+i) else 0) := by
  let g := fun (i : ℕ) (ω : PathRD) => if ((t+i : ℕ) : ℕ∞) ≤ T then γ^i * R.at ω (t+i) else 0
  have hi (i : ℕ) : Integrable (g i) (law M c) := by
    by_cases h : ((t+i : ℕ) : ℕ∞) ≤ T
    · simp only [g, if_pos h]; exact (hb _ h).1.const_mul _
    · simp only [g, if_neg h]; exact integrable_zero _ _ _
  have hs : (∑' i, ∫⁻ ω, ‖g i ω‖ₑ ∂law M c) ≤ ENNReal.ofReal ((∑' i, wt T γ i)*C) := by
    rw [ENNReal.ofReal_mul (tsum_nonneg (fun i => (wt_bounds hγ i).1)),
      ENNReal.ofReal_tsum_of_nonneg (fun i => (wt_bounds hγ i).1) (summable_wt hγ),
      ← ENNReal.tsum_mul_right]
    apply ENNReal.tsum_le_tsum
    intro i
    rw [← ofReal_integral_norm_eq_lintegral_enorm (hi i), ← ENNReal.ofReal_mul (wt_bounds hγ i).1]
    apply ENNReal.ofReal_le_ofReal
    by_cases h : ((t+i : ℕ) : ℕ∞) ≤ T
    · have h' : (i : ℕ∞) ≤ T := (ENat.natCast_le_natCast.mpr (Nat.le_add_left _ _)).trans h
      simp only [g, if_pos h, wt, if_pos h', norm_mul, Real.norm_of_nonneg (pow_nonneg hγ.1.le _),
        integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hb _ h).2 (pow_nonneg hγ.1.le _)
    · simp only [g, if_neg h, norm_zero, integral_zero]
      exact mul_nonneg (wt_bounds hγ i).1 hC
  have he : (∫⁻ ω, ‖retFrom T γ R t ω‖ₑ ∂law M c) ≤ ENNReal.ofReal ((∑' i, wt T γ i)*C) := by
    refine le_trans ?_ hs
    rw [← lintegral_tsum (fun i => (hi i).1.enorm)]
    exact lintegral_mono fun ω => enorm_tsum_le_tsum_enorm
  refine ⟨⟨(ret_meas _ _ _ _).aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr
    (he.trans_lt ENNReal.ofReal_lt_top)⟩, ?_, ?_⟩
  · rw [integral_norm_eq_lintegral_enorm (ret_meas T γ R t).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (tsum_nonneg (fun i => (wt_bounds hγ i).1)) hC) he
  · have ht : (∑' i, eLpNorm (g i) 1 (law M c)) ≠ ∞ := by
      simp_rw [eLpNorm_one_eq_lintegral_enorm]
      exact (hs.trans_lt ENNReal.ofReal_lt_top).ne
    exact (summable_norm_of_tsum_eLpNorm_ne_top le_rfl (fun i => (hi i).1) ht).mono fun _ h => h.of_norm

private lemma q_bound {M : Model} {T : ℕ∞} {γ c : ℝ} {f : DensityRD} {K : ℝ → ℝ}
    {η : ℝ} {Bf Bm : (t : ℕ) → PHist t → ℝ} (hγ : DiscountOK T γ)
    (h5 : Assumption5Env M T γ c f K η Bf Bm) (R : Resp) (a : Bool) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t : ℕ, (t : ℕ∞) ≤ T → ∀ᵐ ω ∂law M c, ∀ x : ℝ, |x-c| ≤ η →
      |qVal M c t a (retFrom T γ R t) (St ω t) x| ≤ D * Bm t (St ω t) := by
  obtain ⟨D,hD⟩ := action_limit hγ
  refine ⟨2 + |D|, by positivity, fun t ht => ?_⟩
  filter_upwards [(h5.2.2.2.1 t ht).2.2] with ω hω
  intro x hx
  let μ := forcedK M c t (St ω t, (x : EReal), a)
  have hi : IsProbabilityMeasure μ := by unfold μ; infer_instance
  change |∫ p, retFrom T γ R t p ∂μ| ≤ _
  cases R with
  | Y =>
    have he := l1_of_second (μ := μ) (ret_meas T γ .Y t) (zero_le_one.trans hω.1) ((hω.2 x hx).2 a)
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans (he.2.trans (by
      nlinarith [hω.1, mul_nonneg (abs_nonneg D) (zero_le_one.trans hω.1)]))
  | A =>
    have hh : |∫ p, retFrom T γ .A t p ∂μ| ≤ D := by
      simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
        norm_integral_le_of_norm_le_const (μ := μ) (f := retFrom T γ .A t) (C := D)
          (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hD t p)
    exact hh.trans ((show D ≤ 2+|D| by linarith [le_abs_self D]).trans (le_mul_of_one_le_right
      (by positivity) hω.1))

private lemma tail_rate {γ : ℝ} (hγ : DiscountOK ⊤ γ) {h : ℕ → ℝ} {Tn : ℕ → ℕ}
    (hh : ∀ n, 0 < h n) (hT : Tendsto Tn atTop atTop)
    (hcut : ∃ ε > 0, ∀ᶠ n in atTop, γ ^ Tn n ≤ h n ^ (1 + ε)) :
    Tendsto (fun n => ((Tn n : ℝ)+1) * γ^(Tn n+1) / h n) atTop (𝓝 0) := by
  obtain ⟨k, hk, hc⟩ := hcut
  let ε : ℝ := k
  have hε : 0 < ε := Nat.cast_pos.mpr hk
  have hc : ∀ᶠ n in atTop, γ ^ Tn n ≤ h n ^ (1 + ε) := by
    filter_upwards [hc] with n hn
    simpa only [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one, ε] using hn
  let a := 1 / (1 + ε)
  let b := 1 - a
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := sub_pos.mpr ((div_lt_one (by positivity : 0 < 1+ε)).mpr (by linarith))
  let r := γ ^ b
  have hr : 0 < r := Real.rpow_pos_of_pos hγ.1 _
  have hr' : r < 1 := Real.rpow_lt_one hγ.1.le (hγ.2.2 rfl) hb
  have hl := ((tendsto_pow_const_mul_const_pow_of_lt_one 1 hr.le hr').add
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr')).mul_const γ
  rw [zero_add, zero_mul] at hl
  refine tendsto_const_nhds.squeeze' (hl.comp hT) ?_ ?_
  · exact Eventually.of_forall fun n => div_nonneg (mul_nonneg (by positivity)
      (pow_nonneg hγ.1.le _)) (hh n).le
  filter_upwards [hc] with n hn
  have hc' := Real.rpow_le_rpow (pow_nonneg hγ.1.le (Tn n)) hn ha.le
  rw [← Real.rpow_mul (hh n).le, show (1 + ε)*a = 1 from mul_one_div_cancel (by positivity),
    Real.rpow_one] at hc'
  have he : γ^(Tn n) = (γ^(Tn n))^a * r^(Tn n) := by
    unfold r
    rw [← Real.rpow_mul_natCast hγ.1.le, mul_comm b, Real.rpow_natCast_mul hγ.1.le,
      ← Real.rpow_add (pow_pos hγ.1 _), show a+b = 1 by unfold b; ring, Real.rpow_one]
  simp only [Function.comp_apply, pow_one]
  rw [div_le_iff₀ (hh n), pow_succ]
  calc
    _ = ((Tn n : ℝ) * r^(Tn n) + r^(Tn n)) * γ * (γ^(Tn n))^a := by
      linear_combination (((Tn n : ℝ)+1)*γ) * he
    _ ≤ _ := mul_le_mul_of_nonneg_left hc' (mul_nonneg (by positivity) hγ.1.le)

private lemma ret_shift {M : Model} {γ c : ℝ} (hγ : DiscountOK ⊤ γ) (R : Resp)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ i : ℕ, (i : ℕ∞) ≤ ⊤ →
      Integrable (fun ω => R.at ω i) (law M c) ∧ (∫ ω, ‖R.at ω i‖ ∂law M c) ≤ C) (N : ℕ) :
    ∀ᵐ ω ∂law M c, ∀ t ≤ N, retFrom ⊤ γ R t ω =
      Gam γ N R ω t + γ^(N-t+1) * retFrom ⊤ γ R (N+1) ω := by
  rw [ae_all_iff]
  intro t
  filter_upwards [(ret_control hγ R hC hb t).2.2] with ω hw
  intro ht
  simp only [if_pos le_top] at hw
  simp only [retFrom, if_pos le_top, Gam]
  rw [← hw.sum_add_tsum_nat_add (N-t+1), ← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro i
  rw [show t + (i+(N-t+1)) = N+1+i by omega, show i+(N-t+1) = N-t+1+i by omega,
    pow_add, mul_assoc]

private lemma trunc_error {M : Model} {γ c : ℝ} {K : ℝ → ℝ} (hγ : DiscountOK ⊤ γ) (hK : KernelOK K)
    (R : Resp) {C D : ℝ} (hC : 0 ≤ C) (hb : ∀ i : ℕ, (i : ℕ∞) ≤ ⊤ →
      Integrable (fun ω => R.at ω i) (law M c) ∧ (∫ ω, ‖R.at ω i‖ ∂law M c) ≤ C)
    {h : ℝ} (hh : 0 < h) (j : ℕ) (a : Bool) (N : ℕ)
    (hD : ∀ z, |W K c h j a z| ≤ D/h) :
    |(∫ ω, ∑ t ∈ range (N+1), γ^t*W K c h j a (Zt ω t)*Gam γ N R ω t ∂law M c) -
      (∫ ω, ∑ t ∈ range (N+1), γ^t*W K c h j a (Zt ω t)*retFrom ⊤ γ R t ω ∂law M c)| ≤
      ((N : ℝ)+1)*γ^(N+1)/h * (D*((∑' i, wt ⊤ γ i)*C)) := by
  let w := fun t ω => W K c h j a (Zt ω t)
  let S := fun ω => ∑ t ∈ range (N+1), γ^t * w t ω * retFrom ⊤ γ R t ω
  let b := fun ω => γ^(N+1) * ∑ t ∈ range (N+1), w t ω
  let Y := retFrom ⊤ γ R (N+1)
  have hi := ret_control hγ R hC hb
  have hm (t) : Measurable (w t) := (w_meas hK c h j a).comp (z_meas t)
  have hS : Integrable S (law M c) := by
    apply integrable_finsetSum
    intro t _
    simp_rw [mul_assoc]
    exact (weight_product_int M c t hK hh j a (hi t).1).const_mul _
  have hm' : Measurable b := (Finset.measurable_sum _ (fun t _ => hm t)).const_mul _
  let E := ((N:ℝ)+1)*γ^(N+1)/h * D
  have hb' (ω) : ‖b ω‖ ≤ E := by
    unfold b E
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ.1.le _)]
    have hsum := (abs_sum_le_sum_abs (fun t => w t ω) (range (N+1))).trans
      (sum_le_sum fun i _ => hD (Zt ω i))
    simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hsum
    exact (mul_le_mul_of_nonneg_left hsum (pow_nonneg hγ.1.le _)).trans_eq (by ring)
  have he : Integrable (fun ω => b ω * Y ω) (law M c) :=
    (hi (N+1)).1.bdd_mul hm'.aestronglyMeasurable (ae_of_all _ hb')
  have heq : (∫ ω, ∑ t ∈ range (N+1), γ^t*w t ω*Gam γ N R ω t ∂law M c) =
      (∫ ω, S ω ∂law M c) - ∫ ω, b ω * Y ω ∂law M c := by
    rw [← integral_sub hS he]
    apply integral_congr_ae
    filter_upwards [ret_shift hγ R hC hb N] with ω hw
    unfold S b Y
    rw [mul_sum, sum_mul, ← sum_sub_distrib]
    apply sum_congr rfl
    intro t ht
    have hle := Nat.le_of_lt_succ (mem_range.mp ht)
    rw [hw t hle]
    have hp : γ^t * γ^(N-t+1) = γ^(N+1) := by rw [← pow_add, show t+(N-t+1) = N+1 by omega]
    rw [← hp]
    ring
  change |(∫ ω, ∑ t ∈ range (N+1), γ^t*w t ω*Gam γ N R ω t ∂law M c) - (∫ ω, S ω ∂law M c)| ≤ _
  rw [heq, sub_right_comm, sub_self, zero_sub, abs_neg, ← Real.norm_eq_abs]
  have hE : 0 ≤ E := (norm_nonneg _).trans (hb' default)
  refine (norm_integral_le_of_norm_le ((hi (N+1)).1.norm.const_mul E) ?_).trans ?_
  · filter_upwards with ω
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hb' ω) (norm_nonneg _)
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hi (N+1)).2.1 hE).trans_eq (by unfold E; ring)

private lemma trunc_limit {M : Model} {T : ℕ∞} {γ c : ℝ} {K : ℝ → ℝ} (hγ : DiscountOK T γ)
    (hK : KernelOK K) (R : Resp) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ i : ℕ, (i : ℕ∞) ≤ T →
      Integrable (fun ω => R.at ω i) (law M c) ∧ (∫ ω, ‖R.at ω i‖ ∂law M c) ≤ C)
    {h : ℕ → ℝ} {Tn : ℕ → ℕ} (hh : ∀ n, 0 < h n) (ho : ObservedHorizon T Tn)
    (hcut : T = ⊤ → ∃ ε > 0, ∀ᶠ n in atTop, γ ^ Tn n ≤ h n ^ (1 + ε)) (j : ℕ) (a : Bool) :
    Tendsto (fun n => (∫ ω, ∑ t ∈ range (Tn n+1), γ^t*W K c (h n) j a (Zt ω t)*Gam γ (Tn n) R ω t ∂law M c) -
      (∫ ω, ∑ t ∈ range (Tn n+1), γ^t*W K c (h n) j a (Zt ω t)*retFrom T γ R t ω ∂law M c))
      atTop (𝓝 0) := by
  by_cases ht : T = ⊤
  · subst T
    obtain ⟨D, _, hD⟩ := w_bound hK
    have he := (tail_rate hγ hh (ho.2 rfl) (hcut rfl)).mul_const (D*((∑' i, wt ⊤ γ i)*C))
    rw [zero_mul] at he
    refine squeeze_zero_norm ?_ he
    intro n
    rw [Real.norm_eq_abs]
    exact trunc_error hγ hK R hC hb (hh n) j a (Tn n) (hD c _ (hh n) j a)
  · obtain ⟨m,hm⟩ := ENat.ne_top_iff_exists.mp ht
    have e (t : ℕ) (ht : t ≤ m) (ω) : retFrom T γ R t ω = Gam γ m R ω t := by
      unfold retFrom Gam
      rw [tsum_eq_sum (s := range (m-t+1))]
      · apply sum_congr rfl
        intro i hi
        apply if_pos
        rw [← hm, ENat.natCast_le_natCast]
        have := mem_range.mp hi; omega
      · intro i hi
        apply if_neg
        rw [← hm, ENat.natCast_le_natCast]
        simp only [mem_range] at hi; omega
    refine tendsto_const_nhds.congr (fun n => ?_)
    rw [ho.1 m hm.symm n]
    symm
    apply sub_eq_zero.mpr
    apply integral_congr_ae
    filter_upwards with ω
    apply sum_congr rfl
    intro t ht
    rw [e t (Nat.le_of_lt_succ (mem_range.mp ht))]

private def mark (a : Bool) (c : ℝ) (z : EReal) : ℝ :=
  if a then indGe c z else 1 - indGe c z

private def orientation (a : Bool) (j : ℕ) : ℝ := if a then 1 else (-1)^j

private lemma signed_weight {z : EReal} (hz : z ≠ ⊤) (K : ℝ → ℝ) (c h : ℝ) (j : ℕ) (a : Bool) :
    Kh K h c z * mark a c z * ((z.toReal-c)/h)^j = orientation a j * W K c h j a z := by
  by_cases hb : z = ⊥
  · simp [Kh, kw, W, hb]
  obtain ⟨x,rfl⟩ : ∃ x : ℝ, (x : EReal) = z := ⟨z.toReal, EReal.coe_toReal hz hb⟩
  by_cases hx : c ≤ x
  · cases a <;> simp [Kh, kw, W, mark, indGe, orientation, thr, hx, abs_of_nonneg (sub_nonneg.mpr hx)]
  · have he : |x-c| = -(x-c) := abs_of_neg (sub_neg.mpr (lt_of_not_ge hx))
    cases a <;> simp [Kh, kw, W, mark, indGe, orientation, thr, hx, he]
    rw [show (x-c)/h = (-1) * ((c-x)/h) by ring, mul_pow]
    ring

private lemma signed_sum (M : Model) (c : ℝ) (K : ℝ → ℝ) (h : ℝ) (j : ℕ) (a : Bool) (N : ℕ)
    (γ : ℝ) (F : PathRD → ℕ → ℝ) :
    (∫ ω, ∑ t ∈ range (N+1), γ^t * Kh K h c (Zt ω t) * mark a c (Zt ω t) * Ut h c ω t ^ j * F ω t ∂law M c) =
    orientation a j * ∫ ω, ∑ t ∈ range (N+1), γ^t * W K c h j a (Zt ω t) * F ω t ∂law M c := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  have hf : ∀ᵐ ω ∂law M c, ∀ t, Zt ω t ≠ ⊤ := ae_all_iff.mpr (score_finite M c)
  filter_upwards [hf] with ω hw
  rw [mul_sum]
  apply sum_congr rfl
  intro t _
  unfold Ut zc
  linear_combination γ^t * F ω t * signed_weight (hw t) K c h j a

private lemma localized_response {M : Model} {T : ℕ∞} {γ c : ℝ} {f : DensityRD} {K : ℝ → ℝ}
    {h : ℕ → ℝ} {Tn : ℕ → ℕ} (hcond : Thm4Conditions M T γ c f K h Tn) (j : ℕ) (a : Bool) (R : Resp) :
    Tendsto (fun n => ∫ ω, ∑ t ∈ range (Tn n + 1), γ ^ t * Kh K (h n) c (Zt ω t) *
        mark a c (Zt ω t) * Ut (h n) c ω t ^ j * Gam γ (Tn n) R ω t ∂(law M c)) atTop
      (𝓝 (orientation a j * (kappa K j * dsum T γ (fun t =>
        ∫ ω, Q M T γ c R t (St ω t) (c : EReal) a * f t (St ω t) c ∂(law M c))))) := by
  obtain ⟨hγ,hf,hq,⟨η,Bf,Bm,h5⟩,ho,hh,h0,_,hcut⟩ := hcond
  obtain ⟨D,hD,hb⟩ := q_bound hγ h5 R a
  obtain ⟨C,hC,hr⟩ := path_response h5 R
  have hi (t : ℕ) (_ : (t : ℕ∞) ≤ T) := (ret_control hγ R hC hr t).1
  have hc (t : ℕ) (ht : (t : ℕ∞) ≤ T) : ∀ᵐ ω ∂law M c,
      ContinuousAt (fun x : ℝ => qVal M c t a (retFrom T γ R t) (St ω t) x) c :=
    (hq.1 t ht).mono fun _ hω => hω R a
  have hf' := full_limit hγ hf h5 hh h0 j a ho (retFrom T γ R) (ret_meas T γ R) hi hD hb hc
  have he := (trunc_limit hγ h5.1 R hC hr hh ho hcut j a).add hf'
  rw [zero_add] at he
  refine (he.const_mul (orientation a j)).congr fun n => ?_
  rw [sub_add_cancel]
  exact (signed_sum M c K (h n) j a (Tn n) γ (Gam γ (Tn n) R)).symm

private lemma localized_unit {M : Model} {T : ℕ∞} {γ c : ℝ} {f : DensityRD} {K : ℝ → ℝ}
    {h : ℕ → ℝ} {Tn : ℕ → ℕ} (hcond : Thm4Conditions M T γ c f K h Tn) (j : ℕ) (a : Bool) :
    Tendsto (fun n => ∫ ω, ∑ t ∈ range (Tn n + 1), γ ^ t * Kh K (h n) c (Zt ω t) *
        mark a c (Zt ω t) * Ut (h n) c ω t ^ j ∂(law M c)) atTop
      (𝓝 (orientation a j * (kappa K j * dsum T γ (fun t => ∫ ω, f t (St ω t) c ∂(law M c))))) := by
  obtain ⟨hγ,hf,_,⟨η,Bf,Bm,h5⟩,ho,hh,h0,_,_⟩ := hcond
  let F := fun (_ : ℕ) (_ : PathRD) => (1:ℝ)
  have he (t) (s : PHist t) (z : EReal) : qVal M c t a (F t) s z = 1 := by simp [qVal, F]
  have hc (t : ℕ) (_ : (t : ℕ∞) ≤ T) : ∀ᵐ ω ∂law M c,
      ContinuousAt (fun x : ℝ => qVal M c t a (F t) (St ω t) x) c := by
    simp only [he]; exact ae_of_all _ fun _ => continuousAt_const
  have hb (t : ℕ) (ht : (t : ℕ∞) ≤ T) : ∀ᵐ ω ∂law M c, ∀ x : ℝ, |x-c| ≤ η →
      |qVal M c t a (F t) (St ω t) x| ≤ 1 * Bm t (St ω t) := by
    filter_upwards [(h5.2.2.2.1 t ht).2.2] with ω hw
    intro x _; rw [he, abs_one, one_mul]; exact hw.1
  have hl := full_limit hγ hf h5 hh h0 j a ho F (fun _ => measurable_const)
    (fun _ _ => integrable_const _) zero_le_one hb hc
  simp only [he, one_mul, F, mul_one] at hl
  refine (hl.const_mul (orientation a j)).congr fun n => ?_
  simpa only [mul_one] using (signed_sum M c K (h n) j a (Tn n) γ (fun _ _ => 1)).symm

theorem solution (M : Model) (T : ℕ∞) (γ c : ℝ) (f : (t : ℕ) → PHist t → ℝ → ℝ)
    (K : ℝ → ℝ) (h : ℕ → ℝ) (Tn : ℕ → ℕ)
    (hcond : Thm4Conditions M T γ c f K h Tn) (j : ℕ) (R : Resp) :
    Tendsto (fun n => ∫ ω, ∑ t ∈ range (Tn n + 1), γ ^ t * Kh K (h n) c (Zt ω t) *
        indGe c (Zt ω t) * Ut (h n) c ω t ^ j * Gam γ (Tn n) R ω t ∂(law M c)) atTop
      (𝓝 (kappa K j * dsum T γ (fun t =>
        ∫ ω, Q M T γ c R t (St ω t) (c : EReal) true * f t (St ω t) c ∂(law M c)))) ∧
    Tendsto (fun n => ∫ ω, ∑ t ∈ range (Tn n + 1), γ ^ t * Kh K (h n) c (Zt ω t) *
        (1 - indGe c (Zt ω t)) * Ut (h n) c ω t ^ j * Gam γ (Tn n) R ω t ∂(law M c)) atTop
      (𝓝 ((-1) ^ j * kappa K j * dsum T γ (fun t =>
        ∫ ω, Q M T γ c R t (St ω t) (c : EReal) false * f t (St ω t) c ∂(law M c)))) ∧
    Tendsto (fun n => ∫ ω, ∑ t ∈ range (Tn n + 1), γ ^ t * Kh K (h n) c (Zt ω t) *
        indGe c (Zt ω t) * Ut (h n) c ω t ^ j ∂(law M c)) atTop
      (𝓝 (kappa K j * dsum T γ (fun t => ∫ ω, f t (St ω t) c ∂(law M c)))) ∧
    Tendsto (fun n => ∫ ω, ∑ t ∈ range (Tn n + 1), γ ^ t * Kh K (h n) c (Zt ω t) *
        (1 - indGe c (Zt ω t)) * Ut (h n) c ω t ^ j ∂(law M c)) atTop
      (𝓝 ((-1) ^ j * kappa K j * dsum T γ (fun t => ∫ ω, f t (St ω t) c ∂(law M c)))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [orientation, mark, if_true, one_mul] using localized_response hcond j true R
  · simpa only [orientation, mark, Bool.false_eq_true, if_false, mul_assoc] using localized_response hcond j false R
  · simpa only [orientation, mark, if_true, one_mul] using localized_unit hcond j true
  · simpa only [orientation, mark, Bool.false_eq_true, if_false, mul_assoc] using localized_unit hcond j false
