-- Prove2me | solution 1 for DynThreshRD.influence_lindeberg
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T03:05:14.352827+00:00
-- url     : https://prove2.me/submissions/bff41822-603e-4ba0-a3a3-11c4c7befdf2

import Definitions.hex_04.hex_0a.Def_DynThreshRD_Conditions_v2
import Definitions.hex_80.hex_6b.Def_DynThreshRD_DiscountConstants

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
    simp [F, show z ≠ ⊤ from hz]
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

private lemma ret_shift {M : Model} {γ c : ℝ} (hγ : DiscountOK ⊤ γ) (R : Resp)
    {C : ℝ} (_hC : 0 ≤ C) (hb : ∀ i : ℕ, (i : ℕ∞) ≤ ⊤ →
      Integrable (fun ω => R.at ω i) (law M c) ∧ (∫ ω, ‖R.at ω i‖ ∂law M c) ≤ C) (N : ℕ) :
    ∀ᵐ ω ∂law M c, ∀ t ≤ N, retFrom ⊤ γ R t ω =
      Gam γ N R ω t + γ^(N-t+1) * retFrom ⊤ γ R (N+1) ω := by
  rw [ae_all_iff]
  intro t
  let g := fun (i : ℕ) (ω : PathRD) => γ^i * R.at ω (t+i)
  have hg (i : ℕ) : Integrable (g i) (law M c) := (hb _ le_top).1.const_mul _
  have hs : (∑' i, eLpNorm (g i) 1 (law M c)) ≠ ∞ := by
    apply ne_of_lt
    apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r := (∑' i : ℕ, γ^i)*C))
    have hs := summable_geometric_of_lt_one hγ.1.le (hγ.2.2 rfl)
    rw [ENNReal.ofReal_mul (tsum_nonneg fun i => pow_nonneg hγ.1.le i),
      ENNReal.ofReal_tsum_of_nonneg (fun i => pow_nonneg hγ.1.le i) hs,
      ← ENNReal.tsum_mul_right]
    apply ENNReal.tsum_le_tsum
    intro i
    rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm (hg i),
      ← ENNReal.ofReal_mul (pow_nonneg hγ.1.le i)]
    simp only [g, norm_mul, Real.norm_of_nonneg (pow_nonneg hγ.1.le _), integral_const_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hb _ le_top).2 (pow_nonneg hγ.1.le _))
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top le_rfl (fun i => (hg i).1) hs] with ω he
  have hw := he.of_norm
  unfold g at hw
  intro ht
  simp only [retFrom, if_pos le_top, Gam]
  rw [← hw.sum_add_tsum_nat_add (N-t+1), ← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro i
  rw [show t + (i+(N-t+1)) = N+1+i by omega, show i+(N-t+1) = N-t+1+i by omega,
    pow_add, mul_assoc]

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

private lemma density_meas {M : Model} {T : ℕ∞} {γ c : ℝ} {f : DensityRD}
    {Bf Bm : (t : ℕ) → PHist t → ℝ} (hf : IsRunningDensity M T f)
    (h6 : Assumption6 M T γ c f Bf Bm) (t : ℕ) (ht : (t : ℕ∞) ≤ T) :
    Measurable (fun s => f t s c) := by
  obtain ⟨η, hη, _, _, he, _⟩ := h6
  let D := fun x : ℝ => fun s => ((M.kZ t s) (Set.Ioc (c : EReal) (x : EReal))).toReal / (x - c)
  refine measurable_of_tendsto_metrizable' (f := D) (𝓝[>] c) (fun x => ?_) (tendsto_pi_nhds.mpr ?_)
  · exact ((M.kZ t).measurable_coe measurableSet_Ioc).ennreal_toReal.div_const _
  intro s
  have hc := ((he t ht).2.2 s).1.1.continuousOn
  have hn : Set.Icc (c - η) (c + η) ∈ 𝓝 c := Icc_mem_nhds (by linarith) (by linarith)
  have hm : StronglyMeasurableAtFilter (f t s) (𝓝 c) :=
    ⟨_, hn, hc.aestronglyMeasurable measurableSet_Icc⟩
  have hd := intervalIntegral.integral_hasDerivAt_right (a := c) IntervalIntegrable.refl hm
    (hc.continuousAt hn)
  refine (hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE c)).congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hn] with x hx hx'
  have hcx : c < x := hx
  have hsub : Set.Ioc c x ⊆ Set.Icc (c-η) (c+η) := fun z hz =>
    ⟨le_trans (by linarith) hz.1.le, hz.2.trans hx'.2⟩
  have hm' : AEStronglyMeasurable (f t s) (volume.restrict (Set.Ioc c x)) :=
    (hc.mono hsub).aestronglyMeasurable measurableSet_Ioc
  have heq := (hf t ht s).2 (Set.Ioc c x) measurableSet_Ioc
  rw [EReal.image_coe_Ioc] at heq
  unfold D
  rw [slope_def_field, intervalIntegral.integral_same, sub_zero, intervalIntegral.integral_of_le hcx.le,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (hf t ht s).1) hm', heq]

private lemma cpos {T : ℕ∞} {γ : ℝ} (h : DiscountOK T γ) : 0 < C1 γ T := by
  have hs := (summable_wt h).sum_le_tsum {0} (fun i _ => (wt_bounds h i).1)
  change 0 < ∑' i, wt T γ i
  apply lt_of_lt_of_le _ hs
  simp [wt]

private lemma L2_square {X : Type*} [MeasurableSpace X] (μ : Measure X) (Y : X → ℝ) :
    eLpNorm Y 2 μ ^ 2 = ∫⁻ x, ‖Y x‖ₑ ^ 2 ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  norm_num only [ENNReal.toReal_ofNat, ENNReal.rpow_two, one_div]
  simpa using ENNReal.rpow_inv_natCast_pow (n := 2) (by decide) (∫⁻ x, ‖Y x‖ₑ ^ 2 ∂μ)

private lemma response_meas (R : Resp) (i : ℕ) : Measurable (fun ω => R.at ω i) := by
  cases R with
  | Y => unfold Resp.at Yt; fun_prop
  | A =>
    unfold Resp.at At
    exact Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const)
      measurable_const measurable_const

private lemma future_bound {T : ℕ∞} {γ M : ℝ} (h : DiscountOK T γ) (hM : 0 < M)
    (μ : Measure PathRD) [IsProbabilityMeasure μ] (R : Resp) (t : ℕ)
    (hy : ∀ j : ℕ, ((t+j : ℕ) : ℕ∞) ≤ T → ∫⁻ z, ‖Yt z (t+j)‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal M) :
    MemLp (retFrom T γ R t) 2 μ ∧
      (∫ z, retFrom T γ R t z ^ 2 ∂μ) ≤ (C1 γ T * (M+1)) ^ 2 := by
  let g := fun (j : ℕ) (z : PathRD) => if ((t+j : ℕ) : ℕ∞) ≤ T then γ^j * R.at z (t+j) else 0
  have hm (j) : Measurable (g j) := by
    by_cases hj : ((t+j : ℕ) : ℕ∞) ≤ T
    · simp only [g, if_pos hj]; exact (response_meas R _).const_mul _
    · simp only [g, if_neg hj]; exact measurable_const
  have hb (j : ℕ) : eLpNorm (g j) 2 μ ≤ ENNReal.ofReal (wt T γ j) * ENNReal.ofReal (M+1) := by
    by_cases hj : ((t+j : ℕ) : ℕ∞) ≤ T
    · have hj' : (j : ℕ∞) ≤ T := (ENat.natCast_le_natCast.mpr (Nat.le_add_left _ _)).trans hj
      have he : g j = γ^j • (fun z => R.at z (t+j)) := by
        funext; simp only [g, if_pos hj, Pi.smul_apply, smul_eq_mul]
      rw [he, eLpNorm_const_smul, Real.enorm_of_nonneg (pow_nonneg h.1.le _), wt, if_pos hj']
      apply mul_le_mul_right
      apply (ENNReal.pow_le_pow_left_iff (n := 2) (by decide)).mp
      rw [L2_square, ← ENNReal.ofReal_pow (by positivity)]
      cases R with
      | Y => exact (hy j hj).trans (ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg M]))
      | A =>
        apply le_trans (b := (∫⁻ _ : PathRD, (1 : ℝ≥0∞) ∂μ))
        · apply lintegral_mono
          intro z
          change ‖At z (t+j)‖ₑ ^ 2 ≤ 1
          unfold At; split <;> simp
        · simpa using ENNReal.ofReal_le_ofReal (show (1:ℝ) ≤ (M+1)^2 by nlinarith [sq_nonneg M])
    · have he : g j = 0 := by funext; simp only [g, if_neg hj, Pi.zero_apply]
      rw [he, eLpNorm_zero]; exact bot_le
  have ht : (∑' j, eLpNorm (g j) 2 μ) ≤ ENNReal.ofReal (C1 γ T * (M+1)) := by
    refine (ENNReal.tsum_le_tsum hb).trans_eq ?_
    rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun j => (wt_bounds h j).1)
      (summable_wt h), ENNReal.ofReal_mul (cpos h).le]
    rfl
  have ha := summable_norm_of_tsum_eLpNorm_ne_top (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (fun j => (hm j).aestronglyMeasurable (μ := μ)) (ht.trans_lt ENNReal.ofReal_lt_top).ne
  have hh : eLpNorm (retFrom T γ R t) 2 μ ≤ ENNReal.ofReal (C1 γ T * (M+1)) := by
    refine Lp.eLpNorm_le_of_ae_tendsto (u := atTop) (f := fun n => ∑ j ∈ range n, g j) ?_ ?_ ?_
    · refine Eventually.of_forall (fun n => ?_)
      exact (eLpNorm_sum_le (fun j _ => (hm j).aestronglyMeasurable) (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans
        ((ENNReal.sum_le_tsum (range n)).trans ht)
    · intro n
      have he : (∑ j ∈ range n, g j) = fun z => ∑ j ∈ range n, g j z := by funext; rw [Finset.sum_apply]
      rw [he]; exact (Finset.measurable_sum _ (fun j _ => hm j)).aestronglyMeasurable
    · filter_upwards [ha] with z hz
      simp only [Finset.sum_apply]
      exact hz.of_norm.tendsto_sum_tsum_nat
  refine ⟨⟨(ret_meas T γ R t).aestronglyMeasurable, hh.trans_lt ENNReal.ofReal_lt_top⟩, ?_⟩
  have hs := ENNReal.pow_le_pow_left (n := 2) hh
  rw [L2_square, ← ENNReal.ofReal_pow (mul_nonneg (cpos h).le (by positivity))] at hs
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => sq_nonneg (retFrom T γ R t z))
    ((ret_meas T γ R t).pow_const 2).aestronglyMeasurable]
  apply ENNReal.toReal_le_of_le_ofReal (sq_nonneg _)
  apply le_trans _ hs
  apply lintegral_mono
  intro z
  change ENNReal.ofReal (retFrom T γ R t z ^ 2) ≤ ‖retFrom T γ R t z‖ₑ ^ 2
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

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

private structure Design where
  M : Model
  T : ℕ∞
  γ : ℝ
  c : ℝ
  f : DensityRD
  K : ℝ → ℝ
  h : ℕ → ℝ
  N : ℕ → ℕ
  η : ℝ
  Bf : (t : ℕ) → PHist t → ℝ
  Bm : (t : ℕ) → PHist t → ℝ
  disc : DiscountOK T γ
  den : Assumption3 M T γ c f
  env : Assumption5Env M T γ c f K η Bf Bm
  smooth : Assumption6 M T γ c f Bf Bm
  obs : ObservedHorizon T N
  pos : ∀ n, 0 < h n
  small : Tendsto h atTop (𝓝 0)
  nh : Tendsto (fun n : ℕ => (n:ℝ)*h n) atTop atTop
  rate : T = ⊤ → Tendsto (fun n => ((N n:ℝ)+1)*γ^(N n+1)/h n) atTop (𝓝 0)
  ui : LocalTailUI M T γ c

namespace Design
variable (d : Design)

private abbrev μ := law d.M d.c
private abbrev w (n t : ℕ) (ω : PathRD) := Kh d.K (d.h n) d.c (Zt ω t)
private abbrev x (n t : ℕ) (i : Fin 3) (ω : PathRD) := Xreg (d.h n) d.c ω t i
private abbrev m (n t : ℕ) (i : Fin 3) := muT d.M d.c d.K (d.h n) t i
private abbrev p (n t : ℕ) := ∫ ω, d.w n t ω ∂d.μ
private abbrev mass (t : ℕ) := ∫ ω, d.f t (St ω t) d.c ∂d.μ
private abbrev envMass (t : ℕ) := ∫ ω, d.Bm t (St ω t) * d.Bf t (St ω t) ∂d.μ
private abbrev g (n t : ℕ) (R : Resp) (ω : PathRD) := Gam d.γ (d.N n) R ω t
private abbrev k (j : ℕ) := kappa d.K j
private abbrev row (n t : ℕ) (i j : Fin 3) :=
  ∫ ω, d.w n t ω * (d.x n t i ω - d.m n t i) * (d.x n t j ω - d.m n t j) ∂d.μ

private lemma γpos : 0 < d.γ := d.disc.1
private lemma hk : KernelOK d.K := d.env.1
private lemma wsplit (n t : ℕ) (ω : PathRD) : d.w n t ω =
    W d.K d.c (d.h n) 0 true (Zt ω t) + W d.K d.c (d.h n) 0 false (Zt ω t) := by
  cases e : thr d.c (Zt ω t) <;> by_cases hb : Zt ω t = ⊥ <;> simp [w, W, Kh, kw, e, hb]

private lemma w0 (n t : ℕ) (ω : PathRD) : 0 ≤ d.w n t ω := by
  rw [d.wsplit]
  exact add_nonneg (w_positive d.hk (d.pos n) _ _ _ _) (w_positive d.hk (d.pos n) _ _ _ _)

private lemma wi (n t : ℕ) : Integrable (d.w n t) d.μ := by
  obtain ⟨D, _, hD⟩ := w_bound d.hk
  have hi (a : Bool) : Integrable (fun ω => W d.K d.c (d.h n) 0 a (Zt ω t)) d.μ :=
    Integrable.of_bound ((w_meas d.hk _ _ _ _).comp (z_meas t)).aestronglyMeasurable (D/d.h n)
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hD _ _ (d.pos n) _ _ _)
  exact ((hi true).add (hi false)).congr (ae_of_all _ fun ω => (d.wsplit n t ω).symm)

private lemma wp (n t : ℕ) : 0 ≤ d.p n t := integral_nonneg (d.w0 n t)

private lemma xm (n t : ℕ) (i : Fin 3) : Measurable (d.x n t i) := by
  have ha : Measurable (fun ω => At ω t) := response_meas .A t
  have hu : Measurable (fun ω => Ut (d.h n) d.c ω t) :=
    (((z_meas t).ereal_toReal).sub measurable_const).div_const _
  fin_cases i
  · exact ha
  · exact hu
  · exact ha.mul hu

private lemma xb (n t : ℕ) (i : Fin 3) (ω : PathRD) (hw : d.w n t ω ≠ 0) : |d.x n t i ω| ≤ 1 := by
  have ha : |At ω t| ≤ 1 := by unfold At; split <;> simp
  have hu : |Ut (d.h n) d.c ω t| ≤ 1 := by
    unfold Ut zc
    rw [abs_div, abs_of_pos (d.pos n), div_le_one (d.pos n)]
    by_contra! hn
    have he := d.hk.2.2.1 (|(Zt ω t).toReal - d.c| / d.h n)
      (by rw [abs_of_nonneg (div_nonneg (abs_nonneg _) (d.pos _).le), lt_div_iff₀ (d.pos n)]; simpa)
    exact hw (by simp [w, Kh, kw, he])
  fin_cases i
  · exact ha
  · exact hu
  · change |At ω t * Ut (d.h n) d.c ω t| ≤ 1
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans ha

private lemma wxb (n t : ℕ) (i : Fin 3) (ω : PathRD) : ‖d.w n t ω * d.x n t i ω‖ ≤ d.w n t ω := by
  by_cases he : d.w n t ω = 0
  · simp [he]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (d.w0 _ _ _)]
  exact mul_le_of_le_one_right (d.w0 _ _ _) (d.xb _ _ _ _ he)

private lemma wxi (n t : ℕ) (i : Fin 3) : Integrable (fun ω => d.w n t ω * d.x n t i ω) d.μ :=
  (d.wi n t).mono' ((d.wi n t).1.mul (d.xm n t i).aestronglyMeasurable) (ae_of_all _ (d.wxb n t i))

private lemma wxjb (n t : ℕ) (i j : Fin 3) (ω : PathRD) :
    ‖d.w n t ω * d.x n t i ω * d.x n t j ω‖ ≤ d.w n t ω := by
  by_cases he : d.w n t ω = 0
  · simp [he]
  rw [norm_mul, Real.norm_eq_abs (d.x n t j ω)]
  exact (mul_le_of_le_one_right (norm_nonneg _) (d.xb _ _ _ _ he)).trans (d.wxb _ _ _ _)

private lemma mb (n t : ℕ) (i : Fin 3) : |d.m n t i| ≤ 1 := by
  change |(∫ ω, d.w n t ω * d.x n t i ω ∂d.μ) / d.p n t| ≤ 1
  by_cases he : d.p n t = 0
  · rw [he, div_zero, abs_zero]; exact zero_le_one
  have hp := (d.wp _ _).lt_of_ne (Ne.symm he)
  rw [abs_div, abs_of_pos hp, div_le_one hp, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (d.wi _ _) (ae_of_all _ (d.wxb n t i))

private lemma wxmc (n t : ℕ) (i : Fin 3) :
    d.m n t i * d.p n t = ∫ ω, d.w n t ω * d.x n t i ω ∂d.μ := by
  by_cases he : d.p n t = 0
  · have hn := norm_integral_le_of_norm_le (d.wi n t) (ae_of_all _ (d.wxb n t i))
    rw [he, mul_zero]
    exact (norm_le_zero_iff.mp (hn.trans_eq he)).symm
  exact div_mul_cancel₀ _ he

private lemma row_eq (n t : ℕ) (i j : Fin 3) : d.row n t i j =
    (∫ ω, d.w n t ω * d.x n t i ω * d.x n t j ω ∂d.μ) -
      d.m n t i * (∫ ω, d.w n t ω * d.x n t j ω ∂d.μ) := by
  have h1 : Integrable (fun ω => d.w n t ω * d.x n t i ω * d.x n t j ω) d.μ :=
    (d.wi n t).mono' ((d.wxi n t i).1.mul (d.xm n t j).aestronglyMeasurable)
      (ae_of_all _ (d.wxjb n t i j))
  have h2 := (d.wxi n t j).const_mul (d.m n t i)
  have h3 := (d.wxi n t i).const_mul (d.m n t j)
  have h4 := (d.wi n t).const_mul (d.m n t j * d.m n t i)
  have he : d.row n t i j = ∫ ω, (d.w n t ω*d.x n t i ω*d.x n t j ω -
      d.m n t i * (d.w n t ω*d.x n t j ω)) - (d.m n t j * (d.w n t ω*d.x n t i ω) -
        d.m n t j * d.m n t i * d.w n t ω) ∂d.μ := by
    apply integral_congr_ae; filter_upwards with ω; ring
  rw [he]
  erw [integral_sub (h1.sub h2) (h3.sub h4)]
  simp only [Pi.sub_apply, integral_sub h1 h2, integral_sub h3 h4, integral_const_mul]
  rw [← d.wxmc n t i, ← d.wxmc n t j]
  unfold p; ring

private lemma row_bound (n t : ℕ) (i j : Fin 3) : ‖d.row n t i j‖ ≤ 2*d.p n t := by
  rw [d.row_eq, two_mul]
  refine (norm_sub_le _ _).trans (add_le_add (norm_integral_le_of_norm_le (d.wi _ _)
    (ae_of_all _ (d.wxjb n t i j))) ?_)
  rw [norm_mul, Real.norm_eq_abs (d.m n t i)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (d.mb _ _ _)).trans
    (norm_integral_le_of_norm_le (d.wi _ _) (ae_of_all _ (d.wxb n t j)))

private lemma action (t : ℕ) : ∀ᵐ ω ∂d.μ, (ω (t+1)).2.1 = thr d.c (Zt ω t) := by
  let B : Set Obs := {o | o.2.1 ≠ thr d.c o.1}
  have hb : MeasurableSet B := (measurableSet_eq_fun (measurable_fst.comp measurable_snd)
    ((measurable_thr d.c).comp measurable_fst)).compl
  let F := fun p : (Iic t → Obs) × Obs => B.indicator (1 : Obs → ℝ≥0∞) p.2
  have hm : Measurable F := (measurable_const.indicator hb).comp measurable_snd
  have h := traj_ind (Measure.dirac default) (trajKernel d.M d.c) t hm
  have hz (ω : PathRD) : (∫⁻ o, F (frestrictLe t ω,o) ∂trajKernel d.M d.c t (frestrictLe t ω)) = 0 := by
    rw [trajKernel, Kernel.comap_apply, stepKernel, Kernel.lintegral_map _ (measurable_obsOf _) _
      (show Measurable (fun o => F (frestrictLe t ω,o)) from measurable_const.indicator hb)]
    simp [F,B]
  simp_rw [hz, lintegral_zero] at h
  rw [ae_iff]
  exact (lintegral_indicator_one (hb.preimage (show Measurable (fun ω : PathRD => ω (t+1)) from
    measurable_pi_apply _))).symm.trans h

private def deg (i : Fin 3) : ℕ := if i = 0 then 0 else 1
private def side (i : Fin 3) : ℝ := if i = 1 then 1 else 0
private def moments (n t j : ℕ) (l : ℝ) (ω : PathRD) :=
  W d.K d.c (d.h n) j true (Zt ω t) + (l * (-1)^j) * W d.K d.c (d.h n) j false (Zt ω t)

private lemma moment_limit (t : ℕ) (ht : (t : ℕ∞) ≤ d.T) (j : ℕ) (l : ℝ) :
    Tendsto (fun n => ∫ ω, d.moments n t j l ω ∂d.μ) atTop
      (𝓝 ((1 + l * (-1)^j)*d.k j*d.mass t)) := by
  let F : PathRD → ℝ := fun _ => 1
  have he (s : PHist t) (z : EReal) (a : Bool) : qVal d.M d.c t a F s z = 1 := by simp [F,qVal]
  have hl (a : Bool) : Tendsto (fun n => ∫ ω, W d.K d.c (d.h n) j a (Zt ω t) ∂d.μ)
      atTop (𝓝 (d.k j*d.mass t)) := by
    have hb : ∀ᵐ ω ∂d.μ, ∀ x : ℝ, |x-d.c| ≤ d.η →
        |qVal d.M d.c t a F (St ω t) x| ≤ 1*d.Bm t (St ω t) := by
      filter_upwards [(d.env.2.2.2.1 t ht).2.2] with ω h
      intro x _; rw [he, abs_one, one_mul]; exact h.1
    have hc : ∀ᵐ ω ∂d.μ, ContinuousAt (fun x : ℝ => qVal d.M d.c t a F (St ω t) x) d.c := by
      simp only [he]; exact ae_of_all _ fun _ => continuousAt_const
    have hh := avg_limit d.disc d.den d.env d.pos d.small j a ht (F := F) measurable_const
      (integrable_const _) zero_le_one hb hc
    simp only [he, one_mul, F, mul_one] at hh
    exact hh
  have hs := (hl true).add ((hl false).const_mul (l*(-1)^j))
  rw [show (1+l*(-1)^j)*d.k j*d.mass t = d.k j*d.mass t + l*(-1)^j*(d.k j*d.mass t) by ring]
  refine hs.congr fun n => ?_
  obtain ⟨D,_,hD⟩ := w_bound d.hk
  have hi (a : Bool) : Integrable (fun ω => W d.K d.c (d.h n) j a (Zt ω t)) d.μ :=
    Integrable.of_bound ((w_meas d.hk _ _ _ _).comp (z_meas t)).aestronglyMeasurable (D/d.h n)
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hD _ _ (d.pos n) _ _ _)
  rw [← integral_const_mul, ← integral_add (hi true) ((hi false).const_mul _)]
  rfl

private lemma rawlimits (t : ℕ) (ht : (t : ℕ∞) ≤ d.T) (i j : Fin 3) :
    Tendsto (fun n => ∫ ω, d.w n t ω * d.x n t i ω ∂d.μ) atTop
      (𝓝 ((1+side i*(-1)^deg i)*d.k (deg i)*d.mass t)) ∧
    Tendsto (fun n => ∫ ω, d.w n t ω * d.x n t i ω * d.x n t j ω ∂d.μ) atTop
      (𝓝 ((1+side i*side j*(-1)^(deg i+deg j))*d.k (deg i+deg j)*d.mass t)) := by
  have e (n : ℕ) (ω : PathRD) (hw : (ω (t+1)).2.1 = thr d.c (Zt ω t)) (hz : Zt ω t ≠ ⊤)
      (k : ℕ) (l : ℝ) : d.moments n t k l ω = d.w n t ω * (At ω t + l*(1-At ω t)) * Ut (d.h n) d.c ω t ^ k := by
    have h1 := signed_weight hz d.K d.c (d.h n) k true
    have h2 := signed_weight hz d.K d.c (d.h n) k false
    have ha : At ω t = indGe d.c (Zt ω t) := by simp [At, hw, thr, indGe]
    simp only [mark, orientation, if_true, Bool.false_eq_true, if_false, one_mul] at h1 h2
    unfold moments w Ut zc
    rw [ha]
    linear_combination -h1 - l*h2
  constructor
  · refine (d.moment_limit t ht (deg i) (side i)).congr fun n => integral_congr_ae ?_
    filter_upwards [d.action t, score_finite d.M d.c t] with ω hw hz
    rw [e n ω hw hz]
    fin_cases i <;> simp [x, Xreg, deg, side]
    ring
  · refine (d.moment_limit t ht (deg i+deg j) (side i*side j)).congr fun n => integral_congr_ae ?_
    filter_upwards [d.action t, score_finite d.M d.c t] with ω hw hz
    rw [e n ω hw hz, pow_add]
    rcases (show At ω t = 0 ∨ At ω t = 1 by unfold At; split <;> simp) with ha | ha <;>
      fin_cases i <;> fin_cases j <;> simp [x, Xreg, deg, side, ha] <;> ring

private lemma p_limit (t : ℕ) (ht : (t : ℕ∞) ≤ d.T) :
    Tendsto (fun n => d.p n t) atTop (𝓝 (2*d.k 0*d.mass t)) := by
  have h := d.moment_limit t ht 0 1
  norm_num at h
  refine h.congr fun n => integral_congr_ae ?_
  filter_upwards with ω
  simp [moments, d.wsplit]

private lemma kpos : 0 < d.k 0 := by
  obtain ⟨z,hz,hn⟩ := d.hk.2.2.2
  have hc := d.hk.1
  apply intervalIntegral.integral_pos zero_lt_one (by fun_prop)
  · intro u _; simpa using d.hk.2.1 u
  · exact ⟨z,hz,by simpa using (d.hk.2.1 z).lt_of_ne hn.symm⟩

private lemma kdet : 0 < d.k 0*d.k 2 - d.k 1^2 := by
  let a := d.k 0
  let b := d.k 1
  have ha : 0 < a := d.kpos
  have hc := d.hk.1
  obtain ⟨z,hz,hn⟩ := d.hk.2.2.2
  have hx : ∃ u ∈ Set.Icc (0:ℝ) 1, 0 < (a*u-b)^2*d.K u := by
    have hz' := (d.hk.2.1 z).lt_of_ne hn.symm
    by_cases he : a*z-b = 0
    · have hpos := hc.continuousAt.tendsto.eventually (lt_mem_nhds hz')
      have find : ∃ u ∈ Set.Icc (0:ℝ) 1, u ≠ z ∧ 0 < d.K u := by
        by_cases hz1 : z < 1
        · have hj : ∀ᶠ u in 𝓝[>] z, z < u ∧ u < 1 ∧ 0 < d.K u := by
            filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hz1),
              hpos.filter_mono nhdsWithin_le_nhds] with u h1 h2 h3 using ⟨h1,h2,h3⟩
          obtain ⟨u,hu,hul,hk⟩ := hj.exists
          exact ⟨u,⟨hz.1.trans (le_of_lt hu), le_of_lt hul⟩,ne_of_gt hu,hk⟩
        · have hz0 : 0 < z := by linarith
          have hj : ∀ᶠ u in 𝓝[<] z, u < z ∧ 0 < u ∧ 0 < d.K u := by
            filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hz0),
              hpos.filter_mono nhdsWithin_le_nhds] with u h1 h2 h3 using ⟨h1,h2,h3⟩
          obtain ⟨u,hu,hul,hk⟩ := hj.exists
          exact ⟨u,⟨le_of_lt hul,(le_of_lt hu).trans hz.2⟩,ne_of_lt hu,hk⟩
      obtain ⟨u,hu,huz,hku⟩ := find
      have hne : a*u-b ≠ 0 := fun h => huz (mul_left_cancel₀ ha.ne' (by linarith : a*u = a*z))
      exact ⟨u,hu,mul_pos (sq_pos_of_ne_zero hne) hku⟩
    · exact ⟨z,hz,mul_pos (sq_pos_of_ne_zero he) hz'⟩
  have hv := intervalIntegral.integral_pos zero_lt_one (f := fun u => (a*u-b)^2*d.K u)
    (by fun_prop) (fun u _ => mul_nonneg (sq_nonneg _) (d.hk.2.1 u)) hx
  have hp (j : ℕ) (x : ℝ) : IntervalIntegrable (fun u => x*(u^j*d.K u)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hval : (∫ u in (0:ℝ)..1, (a*u-b)^2*d.K u) = a^2*d.k 2 - 2*a*b*d.k 1 + b^2*d.k 0 := by
    have eq (u : ℝ) : (a*u-b)^2*d.K u = a^2*(u^2*d.K u) - 2*a*b*(u^1*d.K u) + b^2*(u^0*d.K u) := by ring
    simp_rw [eq]
    rw [intervalIntegral.integral_add ((hp 2 _).sub (hp 1 _)) (hp 0 _),
      intervalIntegral.integral_sub (hp _ _) (hp _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rfl
  rw [hval] at hv
  apply pos_of_mul_pos_right _ ha.le
  unfold a b at hv
  unfold a
  linarith

private lemma row_limit (t : ℕ) (ht : (t : ℕ∞) ≤ d.T) (i j : Fin 3) :
    Tendsto (fun n => d.row n t i j) atTop (𝓝 (d.mass t * Mlim d.K i j)) := by
  by_cases h : d.mass t = 0
  · rw [h, zero_mul]
    have hp := d.p_limit t ht
    rw [h, mul_zero] at hp
    have hb := hp.const_mul 2
    rw [mul_zero] at hb
    exact squeeze_zero_norm (fun n => d.row_bound n t i j) hb
  have hp := d.kpos
  have hq := (d.rawlimits t ht i j).1.div (d.p_limit t ht) (by exact mul_ne_zero (by positivity) h)
  have he := (d.rawlimits t ht i j).2.sub (hq.mul (d.rawlimits t ht j i).1)
  have heq : ((1+side i*side j*(-1)^(deg i+deg j))*d.k (deg i+deg j)*d.mass t) -
      ((1+side i*(-1)^deg i)*d.k (deg i)*d.mass t / (2*d.k 0*d.mass t)) *
        ((1+side j*(-1)^deg j)*d.k (deg j)*d.mass t) = d.mass t * Mlim d.K i j := by
    have hh : kappa d.K 0 ≠ 0 := hp.ne'
    fin_cases i <;> fin_cases j <;> norm_num [Mlim, Matrix.vecMulVec, k, side, deg] <;> field_simp
  rw [heq] at he
  exact he.congr fun n => (d.row_eq n t i j).symm

private lemma den_data (t : ℕ) (ht : (t : ℕ∞) ≤ d.T) :
    Integrable (fun ω => d.f t (St ω t) d.c) d.μ ∧ d.mass t ≤ d.envMass t := by
  have hi := (period_dom d.disc d.env).1 t ht
  have hb : ∀ᵐ ω ∂d.μ, d.f t (St ω t) d.c ≤ d.Bm t (St ω t)*d.Bf t (St ω t) := by
    filter_upwards [(d.env.2.2.2.1 t ht).2.2] with ω hw
    have he := (hw.2 d.c (by simpa using d.env.2.2.1.le)).1
    exact (le_max_left _ _).trans (he.trans (le_mul_of_one_le_left
      ((zero_le_one.trans (le_max_right _ _)).trans he) hw.1))
  have hm : Measurable (fun ω => d.f t (St ω t) d.c) :=
    (density_meas d.den.1 d.smooth t ht).comp (st_meas t)
  have h0 : 0 ≤ᵐ[d.μ] (fun ω => d.f t (St ω t) d.c) := ae_of_all _ fun ω => (d.den.1 t ht _).1 _
  exact ⟨hi.mono_nonneg hm.aestronglyMeasurable h0 hb, integral_mono_of_nonneg h0 hi hb⟩

private lemma Fpos : 0 < Fdens d.M d.T d.γ d.c d.f d.c := by
  let g := fun t : ℕ => if (t : ℕ∞) ≤ d.T then d.γ^t*d.mass t else 0
  have h0 (t : ℕ) : 0 ≤ g t := by
    unfold g; split
    · rename_i ht
      exact mul_nonneg (pow_nonneg d.γpos.le _) (integral_nonneg fun ω => (d.den.1 t ht _).1 _)
    · exact le_rfl
  have hs : Summable g := by
    apply (period_dom d.disc d.env).2.of_norm_bounded
    intro t
    rw [Real.norm_of_nonneg (h0 t)]
    unfold g; split
    · rename_i ht
      exact mul_le_mul_of_nonneg_left (d.den_data t ht).2 (pow_nonneg d.γpos.le _)
    · exact le_rfl
  by_contra! h
  have hf : ∀ᵐ ω ∂d.μ, ∀ t : ℕ, (if (t : ℕ∞) ≤ d.T then
      ENNReal.ofReal (d.γ^t*d.f t (St ω t) d.c) else 0) = 0 := by
    rw [ae_all_iff]
    intro t
    by_cases ht : (t : ℕ∞) ≤ d.T
    · have he : g t = 0 := le_antisymm ((hs.le_tsum t (fun i _ => h0 i)).trans h) (h0 t)
      rw [show g t = d.γ^t*d.mass t from if_pos ht, mul_eq_zero] at he
      have hm := (integral_eq_zero_iff_of_nonneg (fun ω => (d.den.1 t ht (St ω t)).1 d.c)
        (d.den_data t ht).1).mp (he.resolve_left (pow_ne_zero _ d.γpos.ne'))
      filter_upwards [hm] with ω hw
      change d.f t (St ω t) d.c = 0 at hw
      simp [hw]
    · exact ae_of_all _ fun _ => if_neg ht
  have hp := d.den.2.2
  have hz : (∫⁻ ω, ∑' t : ℕ, (if (t : ℕ∞) ≤ d.T then ENNReal.ofReal (d.γ^t*d.f t (St ω t) d.c)
      else 0) ∂d.μ) = 0 := by
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [hf] with ω hw
    simp only [hw, tsum_zero, Pi.zero_apply]
  exact hp.ne hz.symm

private lemma aggregate {F : ℕ → ℕ → ℝ} {G : ℕ → ℝ} {D : ℝ}
    (hl : ∀ t : ℕ, (t : ℕ∞) ≤ d.T → Tendsto (fun n => F n t) atTop (𝓝 (G t)))
    (hb : ∀ᶠ n in atTop, ∀ t : ℕ, (t : ℕ∞) ≤ d.T → ‖F n t‖ ≤ D*d.envMass t) :
    Tendsto (fun n => ∑ t ∈ range (d.N n+1), d.γ^t * F n t) atTop (𝓝 (dsum d.T d.γ G)) := by
  let g := fun n t => if t ≤ d.N n then d.γ^t * F n t else 0
  have ht : Tendsto (fun n => ∑' t, g n t) atTop (𝓝 (dsum d.T d.γ G)) := by
    refine tendsto_tsum_of_dominated_convergence ((period_dom d.disc d.env).2.mul_left D) ?_ ?_
    · intro t
      by_cases h : (t : ℕ∞) ≤ d.T
      · rw [if_pos h]
        refine ((hl t h).const_mul _).congr' ?_
        filter_upwards [horizon_eventually d.obs h] with n hn
        exact (if_pos hn).symm
      · have hn (n) : ¬t ≤ d.N n := fun he => h ((ENat.natCast_le_natCast.mpr he).trans (horizon_le d.obs _))
        simp only [g, if_neg h, if_neg (hn _)]; exact tendsto_const_nhds
    · filter_upwards [hb] with n hn
      intro t
      by_cases h : (t : ℕ∞) ≤ d.T
      · rw [if_pos h, mul_left_comm]
        unfold g; split
        · rw [norm_mul, Real.norm_of_nonneg (pow_nonneg d.γpos.le _)]
          exact mul_le_mul_of_nonneg_left (hn _ h) (pow_nonneg d.γpos.le _)
        · rw [norm_zero]; exact mul_nonneg (pow_nonneg d.γpos.le _) ((norm_nonneg _).trans (hn _ h))
      · have he : ¬t ≤ d.N n := fun he => h ((ENat.natCast_le_natCast.mpr he).trans (horizon_le d.obs _))
        simp only [g, if_neg h, if_neg he, mul_zero, norm_zero, le_refl]
  refine ht.congr fun n => ?_
  rw [tsum_eq_sum (s := range (d.N n+1))]
  · exact sum_congr rfl fun i hi => if_pos (Nat.le_of_lt_succ (mem_range.mp hi))
  · exact fun i hi => if_neg fun h => hi (mem_range.mpr (Nat.lt_succ_of_le h))

private lemma pbound : ∀ᶠ n in atTop, ∀ t : ℕ, (t : ℕ∞) ≤ d.T →
    d.p n t ≤ 2*d.k 0*d.envMass t := by
  filter_upwards [d.small.eventually (ge_mem_nhds d.env.2.2.1)] with n hn
  intro t ht
  have hi := (period_dom d.disc d.env).1 t ht
  have hb (a : Bool) : (∫ ω, W d.K d.c (d.h n) 0 a (Zt ω t) ∂d.μ) ≤ d.k 0*d.envMass t := by
    let F : PathRD → ℝ := fun _ => 1
    have hh : ∀ᵐ ω ∂d.μ, ∀ x : ℝ, |x-d.c| ≤ d.η →
        |qVal d.M d.c t a F (St ω t) x| ≤ 1*d.Bm t (St ω t) := by
      filter_upwards [(d.env.2.2.2.1 t ht).2.2] with ω h
      intro x _; simpa [qVal, F] using h.1
    have hx := avg_bound d.den.1 d.env (d.pos n) hn 0 a ht F zero_le_one hh
    have h' := norm_integral_le_of_norm_le (hi.const_mul _) hx
    rw [integral_const_mul, one_mul] at h'
    have he := weight_conditional d.M d.c t d.hk (d.pos n) 0 a (F := F) measurable_const (integrable_const _)
    unfold localAvg at h'
    rw [← he] at h'
    simp only [F, mul_one] at h'
    exact (Real.le_norm_self _).trans h'
  have hi' (a : Bool) : Integrable (fun ω => W d.K d.c (d.h n) 0 a (Zt ω t)) d.μ := by
    obtain ⟨D,_,hD⟩ := w_bound d.hk
    exact Integrable.of_bound ((w_meas d.hk _ _ _ _).comp (z_meas t)).aestronglyMeasurable (D/d.h n)
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hD _ _ (d.pos n) _ _ _)
  unfold p
  simp_rw [d.wsplit n t]
  rw [integral_add (hi' true) (hi' false)]
  exact (add_le_add (hb true) (hb false)).trans_eq (by ring)

private lemma ibound : ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, ∀ i j : Fin 3,
    |(Mpop d.M d.γ d.c d.K (d.h n) (d.N n))⁻¹ i j| ≤ B := by
  let L := Fdens d.M d.T d.γ d.c d.f d.c • Mlim d.K
  have hl : Tendsto (fun n => Mpop d.M d.γ d.c d.K (d.h n) (d.N n)) atTop (𝓝 L) := by
    apply tendsto_pi_nhds.mpr; intro i
    apply tendsto_pi_nhds.mpr; intro j
    have he := d.aggregate (F := fun n t => d.row n t i j) (G := fun t => d.mass t * Mlim d.K i j)
      (D := 2*(2*d.k 0)) (fun t ht => d.row_limit t ht i j) (by
        filter_upwards [d.pbound] with n hn
        intro t ht
        exact (d.row_bound _ _ _ _).trans ((mul_le_mul_of_nonneg_left (hn t ht) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)))
    have e : dsum d.T d.γ (fun t => d.mass t * Mlim d.K i j) = L i j := by
      change _ = Fdens d.M d.T d.γ d.c d.f d.c * Mlim d.K i j
      unfold dsum Fdens
      rw [dsum, ← tsum_mul_right]
      apply tsum_congr; intro t; split <;> [exact (mul_assoc _ _ _).symm; simp]
    rw [e] at he
    exact he
  have ha : kappa d.K 0 ≠ 0 := d.kpos.ne'
  have he : (Mlim d.K).det = (d.k 0*d.k 2-d.k 1^2)^2/(2*d.k 0) := by
    let a := d.k 0
    let b := d.k 1
    let c := d.k 2
    let q := 1/(2*a)
    have h00 : Mlim d.K 0 0 = a - q*(a*a) := rfl
    have h01 : Mlim d.K 0 1 = b - q*(a*0) := rfl
    have h02 : Mlim d.K 0 2 = b - q*(a*b) := rfl
    have h10 : Mlim d.K 1 0 = b - q*(0*a) := rfl
    have h11 : Mlim d.K 1 1 = 2*c - q*(0*0) := rfl
    have h12 : Mlim d.K 1 2 = c - q*(0*b) := rfl
    have h20 : Mlim d.K 2 0 = b - q*(b*a) := rfl
    have h21 : Mlim d.K 2 1 = c - q*(b*0) := rfl
    have h22 : Mlim d.K 2 2 = c - q*(b*b) := rfl
    rw [Matrix.det_fin_three, h00, h01, h02, h10, h11, h12, h20, h21, h22]
    unfold q a b c k
    field_simp; ring
  have hu : L.det ≠ 0 := by
    unfold L
    rw [Matrix.det_smul, he]
    have := d.Fpos
    have := d.kdet
    have := d.kpos
    positivity
  have hh := (continuousAt_matrix_inv L (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hu)).tendsto.comp hl
  let B := 1 + ∑ i : Fin 3, ∑ j : Fin 3, |L⁻¹ i j|
  refine ⟨B, by unfold B; positivity, eventually_all.mpr fun i => eventually_all.mpr fun j => ?_⟩
  have hb : |L⁻¹ i j| < B := by
    have h1 := single_le_sum (s := univ) (f := fun j => |L⁻¹ i j|) (fun j _ => abs_nonneg _) (mem_univ j)
    have h2 := single_le_sum (s := univ) (f := fun i => ∑ j : Fin 3, |L⁻¹ i j|)
      (fun i _ => sum_nonneg fun j _ => abs_nonneg _) (mem_univ i)
    unfold B; linarith
  have hentry := (continuous_id.matrix_elem i j (R := ℝ)).tendsto (L⁻¹)
  exact (hentry.comp hh).abs.eventually (ge_mem_nhds hb)

private abbrev b (n : ℕ) := Real.sqrt (Real.sqrt ((n:ℝ)*d.h n))
private lemma blim : Tendsto d.b atTop atTop := Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp d.nh)
private lemma bp (n : ℕ) : 0 ≤ d.b n := Real.sqrt_nonneg _
private abbrev full (R : Resp) (t : ℕ) := retFrom d.T d.γ R t
private def extreme (R : Resp) (n t : ℕ) : PathRD → ℝ :=
  {ω | d.b n < |d.full R t ω|}.indicator (fun ω => d.full R t ω ^ 2)
private lemma ex0 (R : Resp) (n t : ℕ) (ω : PathRD) :
    0 ≤ d.extreme R n t ω ∧ d.extreme R n t ω ≤ d.full R t ω ^ 2 := by
  unfold extreme; rw [Set.indicator]; split <;> simp [sq_nonneg]
private lemma exm (R : Resp) (n t : ℕ) : Measurable (d.extreme R n t) :=
  ((ret_meas _ _ _ _).pow_const 2).indicator (measurableSet_lt measurable_const (ret_meas _ _ _ _).abs)

private lemma full2 (R : Resp) : ∃ B : ℝ, 0 ≤ B ∧ ∀ t, MemLp (d.full R t) 2 d.μ ∧
    (∫ ω, d.full R t ω ^ 2 ∂d.μ) ≤ B := by
  obtain ⟨B,hB⟩ := d.env.2.2.2.2.2
  refine ⟨_,sq_nonneg _,fun t => future_bound d.disc (show 0 < |B|+1 by positivity) d.μ R t ?_⟩
  exact fun j hj => (hB _ hj).trans (ENNReal.ofReal_le_ofReal (by linarith [le_abs_self B]))

private lemma exi (R : Resp) (n t : ℕ) : Integrable (d.extreme R n t) d.μ := by
  obtain ⟨_,_,h⟩ := d.full2 R
  exact (h t).1.integrable_sq.indicator (measurableSet_lt measurable_const (ret_meas _ _ _ _).abs)

private lemma ex_q (R : Resp) (a : Bool) : ∃ D : ℝ, 0 ≤ D ∧
    (∀ᶠ n in atTop, ∀ t : ℕ, (t : ℕ∞) ≤ d.T → ∀ᵐ ω ∂d.μ, ∀ x : ℝ, |x-d.c| ≤ d.η →
      |qVal d.M d.c t a (d.extreme R n t) (St ω t) x| ≤ D * d.Bm t (St ω t)) ∧
    (∀ t : ℕ, (t : ℕ∞) ≤ d.T → ∀ᵐ ω ∂d.μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ x : ℝ, |x-d.c| ≤ d.h n → |qVal d.M d.c t a (d.extreme R n t) (St ω t) x| ≤ ε) := by
  cases R with
  | A =>
    obtain ⟨B,hB⟩ := action_limit d.disc
    have he (n : ℕ) (hn : B ≤ d.b n) (t) : d.extreme .A n t = 0 := by
      funext ω
      rw [extreme, Set.indicator_of_notMem (show ω ∉ {x | d.b n < |d.full .A t x|} from
        not_lt.mpr ((hB t ω).trans hn))]; rfl
    refine ⟨0,le_rfl,?_,?_⟩
    · filter_upwards [d.blim.eventually (eventually_ge_atTop B)] with n hn
      intro t ht
      simp [he n hn, qVal]
    · intro t ht
      refine ae_of_all _ fun ω ε hε => ?_
      filter_upwards [d.blim.eventually (eventually_ge_atTop B)] with n hn
      simp [he n hn,qVal,hε.le]
  | Y =>
    have hQ (n t) (s : PHist t) (x : ℝ) :
        ENNReal.ofReal |qVal d.M d.c t a (d.extreme .Y n t) s x| =
          tailM2 d.M d.T d.γ d.c t s x a (d.b n) ∨ qVal d.M d.c t a (d.extreme .Y n t) s x = 0 := by
      let μ' := forcedK d.M d.c t (s,x,a)
      by_cases hi : Integrable (d.extreme .Y n t) μ'
      · left
        unfold qVal
        rw [abs_of_nonneg (integral_nonneg (fun ω => (d.ex0 .Y n t ω).1))]
        have h := ofReal_integral_norm_eq_lintegral_enorm hi
        simp_rw [fun ω => Real.norm_of_nonneg (d.ex0 .Y n t ω).1,
          fun ω => Real.enorm_of_nonneg (d.ex0 .Y n t ω).1] at h
        refine h.trans ?_
        unfold tailM2
        rw [← lintegral_indicator (measurableSet_lt measurable_const (ret_meas _ _ _ _).abs)]
        apply lintegral_congr
        intro ω
        by_cases he : d.b n < |d.full .Y t ω| <;> unfold full at he <;> simp [extreme, Set.indicator, full, he]
      · exact Or.inr (integral_undef hi)
    refine ⟨1,zero_le_one, Eventually.of_forall (fun n t ht => ?_), ?_⟩
    · filter_upwards [(d.env.2.2.2.1 t ht).2.2] with ω hω
      intro x hx
      rw [one_mul]
      have h0 := zero_le_one.trans hω.1
      rcases hQ n t (St ω t) x with he|he
      · apply (ENNReal.ofReal_le_ofReal_iff h0).mp
        rw [he]
        apply le_trans _ ((hω.2 x hx).2 a)
        unfold tailM2 m2
        exact lintegral_mono' Measure.restrict_le_self le_rfl
      · rw [he,abs_zero]; exact h0
    · obtain ⟨δ,hδ,hu⟩ := d.ui
      intro t ht
      filter_upwards [hu t ht] with ω hw
      intro ε hε
      filter_upwards [d.small.eventually (ge_mem_nhds hδ),
        d.blim.eventually ((ENNReal.tendsto_nhds_zero.mp (hw a)) _ (ENNReal.ofReal_pos.mpr hε))] with n hn he
      intro x hx
      rcases hQ n t (St ω t) x with h|h
      · apply (ENNReal.ofReal_le_ofReal_iff hε.le).mp
        rw [h]
        have hx' := abs_le.mp (hx.trans hn)
        exact (le_iSup₂_of_le x (show x ∈ Set.Icc (d.c-δ) (d.c+δ) from ⟨by linarith, by linarith⟩)
          le_rfl).trans he
      · rw [h, abs_zero]; exact hε.le

private lemma ex_sum (R : Resp) (a : Bool) : Tendsto (fun n =>
    ∑ t ∈ range (d.N n+1), d.γ^t * ∫ ω, W d.K d.c (d.h n) 0 a (Zt ω t)*d.extreme R n t ω ∂d.μ)
    atTop (𝓝 0) := by
  obtain ⟨D,hD,hb,hc⟩ := d.ex_q R a
  let F := fun n t => localAvg d.M d.c d.K (d.h n) 0 a t (d.extreme R n t)
  let g := fun n t => ∫ ω, F n t ω ∂d.μ
  have hbound : ∀ᶠ n in atTop, ∀ t : ℕ, (t : ℕ∞) ≤ d.T →
      ∀ᵐ ω ∂d.μ, ‖F n t ω‖ ≤ (D*d.k 0)*(d.Bm t (St ω t)*d.Bf t (St ω t)) := by
    filter_upwards [hb, d.small.eventually (ge_mem_nhds d.env.2.2.1)] with n hbn hn
    exact fun t ht => avg_bound d.den.1 d.env (d.pos n) hn 0 a ht _ hD (hbn t ht)
  have hi := (period_dom d.disc d.env).1
  have hl (t : ℕ) (ht : (t : ℕ∞) ≤ d.T) : Tendsto (fun n => g n t) atTop (𝓝 0) := by
    have he : (0:ℝ) = ∫ _ : PathRD, (0:ℝ) ∂d.μ := by simp
    conv => rhs; rw [he]
    refine tendsto_integral_filter_of_dominated_convergence (F := fun n => F n t)
      (fun ω => (D*d.k 0)*(d.Bm t (St ω t)*d.Bf t (St ω t)))
      (Eventually.of_forall (fun n => (avg_meas _ _ d.hk _ _ _ _ (d.exm R n t)).aestronglyMeasurable))
      (hbound.mono fun _ hn => hn t ht) ((hi t ht).const_mul _) ?_
    filter_upwards [hc t ht, d.den.2.1 t ht] with ω hω hd
    have hmass := mass_limit d.den.1 d.hk ht (St ω t) d.pos d.small 0 a hd
    let B := d.f t (St ω t) d.c * d.k 0 + 1
    have hp : 0 < B := by
      have := (d.den.1 t ht (St ω t)).1 d.c
      have := d.kpos
      unfold B; positivity
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hω (ε/B) (by positivity), hmass.eventually
      (gt_mem_nhds (show d.f t (St ω t) d.c*kappa d.K 0 < B by unfold B k; linarith))] with n hn hm
    have h' := localized_bound (M := d.M) (s := St ω t) d.hk (d.pos n) (c := d.c) 0 a
      (q := qVal d.M d.c t a (d.extreme R n t) (St ω t)) hn
    have h'' := norm_integral_le_of_norm_le ((w_int d.hk (d.pos n) d.c 0 a _).mul_const _) h'
    rw [integral_mul_const] at h''
    rw [dist_zero_right]
    exact h''.trans_lt ((mul_lt_mul_of_pos_right hm (div_pos hε hp)).trans_eq (mul_div_cancel₀ _ hp.ne'))
  have hag := d.aggregate (F := g) (G := fun _ => 0) (D := D*d.k 0) hl (by
    filter_upwards [hbound] with n hn
    intro t ht
    have h := norm_integral_le_of_norm_le ((hi t ht).const_mul _) (hn t ht)
    rw [integral_const_mul] at h; exact h)
  simp [dsum] at hag
  refine hag.congr fun n => sum_congr rfl fun t _ => ?_
  exact congrArg (d.γ^t * ·) (weight_conditional d.M d.c t d.hk (d.pos n) 0 a (d.exm R n t) (d.exi R n t)).symm

private def err (R : Resp) (n t : ℕ) (ω : PathRD) :=
  2*d.extreme R n t ω + 2*(d.g n t R ω - d.full R t ω)^2
private abbrev loss (R : Resp) (n t : ℕ) := ∫ ω, d.w n t ω*d.err R n t ω ∂d.μ
private abbrev lossSum (R : Resp) (n : ℕ) := ∑ t ∈ range (d.N n+1), d.γ^t*d.loss R n t
private lemma err0 (R : Resp) (n t : ℕ) (ω : PathRD) : 0 ≤ d.err R n t ω :=
  add_nonneg (mul_nonneg (by norm_num) (d.ex0 R n t ω).1) (by positivity)
private lemma lossp (R : Resp) (n t : ℕ) : 0 ≤ d.loss R n t :=
  integral_nonneg (fun ω => mul_nonneg (d.w0 n t ω) (d.err0 R n t ω))
private lemma gsquare (R : Resp) (n t : ℕ) (ω : PathRD) :
    (d.g n t R ω)^2 ≤ 2*d.b n^2 + d.err R n t ω := by
  have hb : d.full R t ω ^2 ≤ d.b n ^ 2 + d.extreme R n t ω := by
    unfold extreme; rw [Set.indicator]; split
    · linarith [sq_nonneg (d.b n)]
    · rename_i h
      have h' : |d.full R t ω| ≤ d.b n := le_of_not_gt h
      rw [add_zero]; exact sq_le_sq.mpr (h'.trans (le_abs_self _))
  unfold err
  nlinarith [sq_nonneg (d.g n t R ω - 2*d.full R t ω)]

private lemma wcap : ∃ D : ℝ, 0 < D ∧ ∀ n t ω, d.w n t ω ≤ D/d.h n := by
  obtain ⟨D,hD,hd⟩ := w_bound d.hk
  refine ⟨2*D+1,by positivity,fun n t ω => ?_⟩
  rw [d.wsplit]
  have hp := d.pos n
  refine (add_le_add ((le_abs_self _).trans (hd _ _ hp _ _ _))
    ((le_abs_self _).trans (hd _ _ hp _ _ _))).trans ?_
  rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hp.le

private lemma with_w (n t : ℕ) {Y : PathRD → ℝ} (hi : Integrable Y d.μ) :
    Integrable (fun ω => d.w n t ω * Y ω) d.μ := by
  obtain ⟨D,_,hb⟩ := d.wcap
  exact hi.bdd_mul (d.wi n t).1 (ae_of_all _ fun ω => by
    rw [Real.norm_of_nonneg (d.w0 n t ω)]; exact hb _ _ _)

private lemma clip_diff (R : Resp) (n t : ℕ) (ht : t ≤ d.N n) :
    (fun ω => (d.g n t R ω - d.full R t ω)^2) =ᵐ[d.μ]
      (fun ω => (d.γ^(d.N n-t+1))^2 * d.full R (d.N n+1) ω ^2) := by
  have h := d.obs
  by_cases he : d.T = ⊤
  · obtain ⟨C,hC,hb⟩ := path_response d.env R
    have hγ := d.disc
    rw [he] at hγ hb
    filter_upwards [ret_shift hγ R (M := d.M) (c := d.c) hC hb (d.N n)] with ω hw
    unfold full g
    rw [he, hw t ht]; ring
  · obtain ⟨k,hk⟩ := ENat.ne_top_iff_exists.mp he
    have he' : d.T = ↑(d.N n) := by rw [h.1 k hk.symm n, hk]
    refine ae_of_all _ fun ω => ?_
    have hzero : d.full R (d.N n+1) ω = 0 := by
      have hfalse (j : ℕ) : ¬ ((d.N n+1+j : ℕ) : ℕ∞) ≤ d.T := by
        rw [he', ENat.natCast_le_natCast]; omega
      simp only [full, retFrom, if_neg (hfalse _), tsum_zero]
    have hG : d.full R t ω = d.g n t R ω := by
      unfold full retFrom g Gam
      rw [tsum_eq_sum (s := range (d.N n-t+1))]
      · apply sum_congr rfl
        intro i hi; apply if_pos; rw [he', ENat.natCast_le_natCast]; have := mem_range.mp hi; omega
      · intro i hi; apply if_neg; rw [he', ENat.natCast_le_natCast]; simp only [mem_range] at hi; omega
    simp [hzero,hG]

private lemma err_int (R : Resp) (n t : ℕ) (ht : t ≤ d.N n) :
    Integrable (fun ω => d.w n t ω * d.err R n t ω) d.μ := by
  obtain ⟨B,_,hb⟩ := d.full2 R
  have hi := (((hb (d.N n+1)).1.integrable_sq.const_mul _).congr (d.clip_diff R n t ht).symm)
  exact d.with_w _ _ (((d.exi R n t).const_mul 2).add (hi.const_mul 2))

private lemma loss_limit (R : Resp) : Tendsto (d.lossSum R) atTop (𝓝 0) := by
  let tail := fun n t => ∫ ω, d.w n t ω * (d.g n t R ω - d.full R t ω)^2 ∂d.μ
  have ht (n t) (hle : t ≤ d.N n) : Integrable
      (fun ω => d.w n t ω * (d.g n t R ω - d.full R t ω)^2) d.μ := by
    obtain ⟨_,_,hb⟩ := d.full2 R
    exact d.with_w _ _ (((hb (d.N n+1)).1.integrable_sq.const_mul _).congr (d.clip_diff R n t hle).symm)
  have htail : Tendsto (fun n => ∑ t ∈ range (d.N n+1), d.γ^t*tail n t) atTop (𝓝 0) := by
    by_cases he : d.T = ⊤
    · obtain ⟨D,hD,hcap⟩ := d.wcap
      obtain ⟨B,hB,hb⟩ := d.full2 R
      have hlim := (d.rate he).mul_const (D*B)
      rw [zero_mul] at hlim
      refine tendsto_const_nhds.squeeze' hlim ?_ ?_
      · exact Eventually.of_forall fun n => sum_nonneg fun t _ => mul_nonneg
          (pow_nonneg d.γpos.le _) (integral_nonneg fun ω => mul_nonneg (d.w0 n t ω) (sq_nonneg _))
      refine Eventually.of_forall fun n => ?_
      have hn := d.pos n
      have heg := d.γpos
      calc
        _ ≤ ∑ _t ∈ range (d.N n+1), d.γ^(d.N n+1)*(D/d.h n * B) := by
          apply sum_le_sum
          intro t hle
          have hl := Nat.le_of_lt_succ (mem_range.mp hle)
          have hineq : tail n t ≤ (D/d.h n * (d.γ^(d.N n-t+1))^2)*B := by
            have hi := (hb (d.N n+1)).1.integrable_sq.const_mul (D/d.h n * (d.γ^(d.N n-t+1))^2)
            refine (integral_mono_ae (ht n t hl) hi ?_).trans ?_
            · filter_upwards [d.clip_diff R n t hl] with ω hw
              rw [hw, ← mul_assoc]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hcap n t ω)
                (sq_nonneg _)) (sq_nonneg _)
            · rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hb _).2 (by positivity)
          have hp : d.γ^t * (d.γ^(d.N n-t+1))^2 ≤ d.γ^(d.N n+1) := by
            rw [← pow_mul, ← pow_add]
            exact pow_le_pow_of_le_one d.γpos.le d.disc.2.1 (by omega)
          refine (mul_le_mul_of_nonneg_left hineq (pow_nonneg d.γpos.le _)).trans ?_
          exact (show d.γ^t*(D/d.h n*(d.γ^(d.N n-t+1))^2*B) =
            d.γ^t*(d.γ^(d.N n-t+1))^2*(D/d.h n*B) by ring).trans_le
            (mul_le_mul_of_nonneg_right hp (by positivity))
        _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring
    · obtain ⟨k,hk⟩ := ENat.ne_top_iff_exists.mp he
      refine tendsto_const_nhds.congr fun n => ?_
      symm; apply sum_eq_zero
      intro t ht
      have hfalse (j : ℕ) : ¬ ((d.N n+1+j : ℕ) : ℕ∞) ≤ d.T := by
        rw [d.obs.1 k hk.symm n, ← hk, ENat.natCast_le_natCast]; omega
      have hz : tail n t = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [d.clip_diff R n t (Nat.le_of_lt_succ (mem_range.mp ht))] with ω hw
        rw [hw]; simp only [full,retFrom,if_neg (hfalse _),tsum_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,Pi.zero_apply]
      rw [hz,mul_zero]
  have hl := (((d.ex_sum R true).add (d.ex_sum R false)).const_mul 2).add (htail.const_mul 2)
  simp only [add_zero,mul_zero] at hl
  refine hl.congr fun n => ?_
  rw [← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro t ht'
  let f := fun a ω => W d.K d.c (d.h n) 0 a (Zt ω t)*d.extreme R n t ω
  have hi (a) : Integrable (f a) d.μ := weight_product_int d.M d.c t d.hk (d.pos n) 0 a (d.exi R n t)
  have he : d.loss R n t = ∫ ω, 2 * (f true ω + f false ω) +
      2 * (d.w n t ω * (d.g n t R ω - d.full R t ω)^2) ∂d.μ := by
    apply integral_congr_ae
    filter_upwards with ω
    unfold err f
    rw [d.wsplit n t ω]; ring
  rw [he]
  have hif : Integrable (fun ω => f true ω + f false ω) d.μ := (hi _).add (hi _)
  rw [integral_add (hif.const_mul _) ((ht n t (Nat.le_of_lt_succ (mem_range.mp ht'))).const_mul _),
    integral_const_mul, integral_const_mul, integral_add (hi true) (hi false)]
  unfold tail f; ring

private abbrev P (n : ℕ) := ∑ t ∈ range (d.N n+1), d.γ^t*d.p n t
private abbrev ζ (n : ℕ) (R : Resp) := zetaN d.M d.γ d.c d.K (d.h n) (d.N n) R
private abbrev α (n t : ℕ) (R : Resp) := alphaN d.M d.γ d.c d.K (d.h n) (d.N n) R t
private abbrev v (n : ℕ) (R : Resp) := vpop d.M d.γ d.c d.K (d.h n) (d.N n) R
private abbrev B (n : ℕ) := d.b n + 1
private lemma Bp (n : ℕ) : 1 ≤ d.B n := le_add_of_nonneg_left (d.bp n)

private lemma Pbound : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, d.P n ≤ C := by
  have hl := d.aggregate (F := d.p) (G := fun t => 2*d.k 0*d.mass t) (D := 2*d.k 0)
    d.p_limit (by
      filter_upwards [d.pbound] with n hn
      intro t ht; rw [Real.norm_of_nonneg (d.wp n t)]; exact hn t ht)
  generalize dsum d.T d.γ (fun t => 2*d.k 0*d.mass t) = a at hl
  exact ⟨|a|+1, by positivity, hl.eventually (ge_mem_nhds (by linarith [le_abs_self a]))⟩

private lemma v_bound (R : Resp) (n : ℕ) (i : Fin 3) :
    |d.v n R i| ≤ 4*d.B n * d.P n + 2*d.lossSum R n := by
  unfold P lossSum v vpop
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro t ht
  have hi := d.err_int R n t (Nat.le_of_lt_succ (mem_range.mp ht))
  rw [abs_mul, abs_of_pos (pow_pos d.γpos _)]
  have he : |∫ ω, d.w n t ω * (d.x n t i ω - d.m n t i) * d.g n t R ω ∂d.μ| ≤
      4*d.B n*d.p n t + 2*d.loss R n t := by
    rw [← Real.norm_eq_abs]
    have h1 := (d.wi n t).const_mul (4*d.B n)
    have h2 := hi.const_mul 2
    refine (norm_integral_le_of_norm_le (h1.add h2) ?_).trans_eq ?_
    · filter_upwards with ω
      simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (d.w0 n t ω)]
      by_cases h : d.w n t ω = 0
      · simp [h]
      have hx := (abs_sub _ _).trans (add_le_add (d.xb n t i ω h) (d.mb n t i))
      have hg : |d.g n t R ω| ≤ 2*d.B n + d.err R n t ω := by
        have hh := d.gsquare R n t ω
        rw [← sq_abs] at hh
        have hn := d.err0 R n t ω
        have hp := d.bp n
        unfold B
        by_contra! he
        nlinarith [sq_lt_sq₀ (by positivity) (abs_nonneg _) |>.mpr he]
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul hx hg (abs_nonneg _) (by norm_num)) (d.w0 n t ω)).trans_eq (by ring)
    · erw [integral_add h1 h2, integral_const_mul, integral_const_mul]
  exact (mul_le_mul_of_nonneg_left he (pow_nonneg d.γpos.le _)).trans_eq (by ring)

private lemma vec_bound (x y : Fin 3 → ℝ) {B C : ℝ} (hx : ∀ i, |x i| ≤ B) (hy : ∀ i, |y i| ≤ C) :
    |dotProduct x y| ≤ 3*B*C := by
  unfold dotProduct
  apply (abs_sum_le_sum_abs _ _).trans
  have hb := (abs_nonneg _).trans (hx 0)
  calc
    _ ≤ ∑ _i : Fin 3, B*C := by
      apply sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (hx i) (hy i) (abs_nonneg _) hb
    _ = _ := by simp; ring

private lemma zbound (R : Resp) : ∃ Z : ℝ, 0 < Z ∧ ∀ᶠ n in atTop, ∀ i, |d.ζ n R i| ≤ Z*d.B n := by
  obtain ⟨C,hC,hP⟩ := d.Pbound
  obtain ⟨I,hI,hM⟩ := d.ibound
  refine ⟨3*I*(4*C+2), by positivity, ?_⟩
  filter_upwards [hP,hM,(d.loss_limit R).eventually (ge_mem_nhds zero_lt_one)] with n hp hM' he
  intro i
  have hv (j) : |d.v n R j| ≤ (4*C+2)*d.B n := by
    refine (d.v_bound R n j).trans ?_
    have h := d.Bp n
    nlinarith [mul_le_mul_of_nonneg_left hp (zero_le_one.trans h)]
  exact (vec_bound _ _ (hM' i) hv).trans_eq (by ring)

private abbrev fitted (R : Resp) (n t : ℕ) (ω : PathRD) :=
  dotProduct (d.ζ n R) (Xreg (d.h n) d.c ω t)
private lemma fitted_bound (R : Resp) (n t : ℕ) {Z : ℝ} (hz : ∀ i, |d.ζ n R i| ≤ Z*d.B n)
    (ω : PathRD) (hw : d.w n t ω ≠ 0) : |d.fitted R n t ω| ≤ 3*Z*d.B n :=
  (vec_bound _ _ hz (fun i => d.xb n t i ω hw)).trans_eq (by ring)

private def cst (Z : ℝ) := 4 + 18*Z^2
private lemma residual (R : Resp) (n t : ℕ) {Z : ℝ} (hz : ∀ i, |d.ζ n R i| ≤ Z*d.B n)
    (ω : PathRD) (hw : d.w n t ω ≠ 0) :
    (d.g n t R ω - d.fitted R n t ω)^2 ≤ cst Z*d.B n^2 + 2*d.err R n t ω := by
  have hf := sq_le_sq.mpr ((d.fitted_bound R n t hz ω hw).trans (le_abs_self _))
  have hB : d.b n ^ 2 ≤ d.B n ^ 2 := pow_le_pow_left₀ (d.bp n) (by unfold B; linarith) _
  unfold cst
  nlinarith [d.gsquare R n t ω, sq_nonneg (d.g n t R ω+d.fitted R n t ω)]

private lemma alpha_sq (R : Resp) (n t : ℕ) (ht : t ≤ d.N n) {Z : ℝ} (hz : ∀ i, |d.ζ n R i| ≤ Z*d.B n) :
    d.α n t R ^ 2 ≤ cst Z*d.B n^2 + 2*(d.loss R n t / d.p n t) := by
  have hp := d.wp n t
  have h0 := d.lossp R n t
  have hc : 0 ≤ cst Z := by unfold cst; positivity
  let A := d.α n t R
  let f := fun ω => d.w n t ω*(d.g n t R ω-d.fitted R n t ω)
  have he : A = (∫ ω, f ω ∂d.μ) / d.p n t := rfl
  by_cases h : d.p n t = 0
  · change A^2 ≤ _; rw [he,h, div_zero, div_zero, zero_pow (by decide : 2 ≠ 0)]; positivity
  by_cases hf : (∫ ω, f ω ∂d.μ) = 0
  · change A^2 ≤ _; rw [he,hf,zero_div, zero_pow (by decide : 2 ≠ 0)]; positivity
  have hi := (Integrable.of_integral_ne_zero hf).const_mul (2*A)
  have h1 := (d.wi n t).const_mul (A^2+cst Z*d.B n^2)
  have h2 := (d.err_int R n t ht).const_mul 2
  have hh : (∫ ω, 2*A*f ω ∂d.μ) ≤ ∫ ω, (A^2+cst Z*d.B n^2)*d.w n t ω +
      2*(d.w n t ω*d.err R n t ω) ∂d.μ := by
    apply integral_mono hi (h1.add h2)
    intro ω
    dsimp only [f, Pi.add_apply]
    by_cases hw : d.w n t ω = 0
    · simp [hw]
    have hx : 2*A*(d.g n t R ω-d.fitted R n t ω) ≤ A^2+cst Z*d.B n^2 + 2*d.err R n t ω := by
      nlinarith [d.residual R n t hz ω hw, sq_nonneg (A - (d.g n t R ω-d.fitted R n t ω))]
    linarith only [mul_le_mul_of_nonneg_left hx (d.w0 n t ω)]
  rw [integral_const_mul, integral_add h1 h2, integral_const_mul, integral_const_mul,
    ← (eq_div_iff h).mp he] at hh
  apply (mul_le_mul_iff_left₀ (hp.lt_of_ne (Ne.symm h))).mp
  rw [add_mul, mul_assoc (2:ℝ) (_ / _) _, div_mul_cancel₀ _ h]
  change 2*A*(A*d.p n t) ≤ (A^2+cst Z*d.B n^2)*d.p n t + 2*d.loss R n t at hh
  change A^2 * d.p n t ≤ _
  linarith

private abbrev Rerr (R : Resp) (n t : ℕ) (ω : PathRD) :=
  d.err R n t ω + d.loss R n t / d.p n t
private def budget (R : Resp) (n : ℕ) (ω : PathRD) :=
  ∑ t ∈ range (d.N n+1), d.γ^t * (d.w n t ω*d.Rerr R n t ω)
private lemma budget0 (R : Resp) (n : ℕ) (ω : PathRD) : 0 ≤ d.budget R n ω :=
  sum_nonneg fun t _ => mul_nonneg (pow_nonneg d.γpos.le t)
    (mul_nonneg (d.w0 n t ω) (add_nonneg (d.err0 R n t ω) (div_nonneg (d.lossp R n t) (d.wp n t))))
private lemma budget_control (R : Resp) (n : ℕ) : Integrable (d.budget R n) d.μ ∧
    (∫ ω, d.budget R n ω ∂d.μ) ≤ 2*d.lossSum R n := by
  have hi (t) (ht : t ∈ range (d.N n+1)) : Integrable (fun ω => d.γ^t * (d.w n t ω*d.Rerr R n t ω)) d.μ := by
    simp only [Rerr, mul_add]
    exact ((d.err_int R n t (Nat.le_of_lt_succ (mem_range.mp ht))).const_mul _).add
      (((d.wi n t).mul_const _).const_mul _)
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  unfold budget lossSum
  rw [integral_finsetSum _ hi, mul_sum]
  apply sum_le_sum
  intro t ht
  rw [integral_const_mul, mul_left_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg d.γpos.le _)
  simp only [Rerr, mul_add]
  rw [integral_add (d.err_int R n t (Nat.le_of_lt_succ (mem_range.mp ht))) ((d.wi n t).mul_const _),
    integral_mul_const]
  change d.loss R n t + d.p n t * (d.loss R n t/d.p n t) ≤ _
  by_cases h : d.p n t = 0
  · rw [h,zero_mul,add_zero]; linarith [d.lossp R n t]
  · rw [mul_div_cancel₀ _ h]; linarith

private def weight (n t : ℕ) (ω : PathRD) := d.γ^t*d.w n t ω
private lemma weight0 (n t : ℕ) (ω : PathRD) : 0 ≤ d.weight n t ω :=
  mul_nonneg (pow_nonneg d.γpos.le _) (d.w0 _ _ _)
private lemma weight_bound : ∃ D : ℝ, 0 < D ∧ ∀ n ω,
    (∑ t ∈ range (d.N n+1), d.weight n t ω) ≤ D/d.h n := by
  obtain ⟨H,hH,hb⟩ := d.wcap
  refine ⟨C1 d.γ d.T * H, mul_pos (cpos d.disc) hH, fun n ω => ?_⟩
  have h := summable_wt d.disc
  calc
    _ ≤ ∑ t ∈ range (d.N n+1), wt d.T d.γ t * (H/d.h n) := by
      apply sum_le_sum
      intro t ht
      have hle := (ENat.natCast_le_natCast.mpr (Nat.le_of_lt_succ (mem_range.mp ht))).trans (horizon_le d.obs n)
      rw [wt, if_pos hle]
      exact mul_le_mul_of_nonneg_left (hb n t ω) (pow_nonneg d.γpos.le _)
    _ ≤ _ := by
      rw [← sum_mul,mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (h.sum_le_tsum _ (fun j _ => (wt_bounds d.disc j).1))
        (div_nonneg hH.le (d.pos n).le)

private lemma weight_cauchy (n : ℕ) (ω : PathRD) (r : ℕ → ℝ) :
    (∑ t ∈ range (d.N n+1), d.weight n t ω*r t)^2 ≤
    (∑ t ∈ range (d.N n+1), d.weight n t ω) * ∑ t ∈ range (d.N n+1), d.weight n t ω*r t^2 := by
  have h := sum_mul_sq_le_sq_mul_sq (range (d.N n+1)) (fun t => Real.sqrt (d.weight n t ω))
    (fun t => Real.sqrt (d.weight n t ω)*r t)
  simpa only [← mul_assoc, ← sq, mul_pow, Real.sq_sqrt (d.weight0 _ _ _)] using h

private abbrev invM (n : ℕ) := (Mpop d.M d.γ d.c d.K (d.h n) (d.N n))⁻¹
private abbrev ψ (R : Resp) (n : ℕ) := psiN d.M d.γ d.c d.K (d.h n) (d.N n) R
private lemma psi_bound (R : Resp) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ ω,
    d.ψ R n ω ^ 2 ≤ C * (d.B n ^ 2 / d.h n + d.budget R n ω) := by
  obtain ⟨D,hD,hcap⟩ := d.weight_bound
  obtain ⟨I,hI,hI'⟩ := d.ibound
  obtain ⟨Z,hZ,hZ'⟩ := d.zbound R
  let U := 4*cst Z*D
  let V := D*(6*I)^2
  have hu : 0 ≤ U := by unfold U cst; positivity
  have hv : 0 < V := by unfold V; positivity
  refine ⟨V*(U+4), by positivity, ?_⟩
  filter_upwards [hI',hZ'] with n hn hz
  intro ω
  let L := fun t i => d.x n t i ω - d.m n t i
  let g := fun t => d.g n t R ω - d.α n t R - d.fitted R n t ω
  let r := fun t => dotProduct (d.invM n 0) (L t) * g t
  let s := range (d.N n+1)
  have he : d.ψ R n ω = Real.sqrt (d.h n) * ∑ t ∈ s, d.weight n t ω * r t := by
    unfold ψ psiN
    congr 1
    rw [Matrix.mulVec, dotProduct]
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro t _
    unfold r dotProduct
    rw [sum_mul, mul_sum]
    apply sum_congr rfl
    intro i _
    change d.invM n 0 i * (d.weight n t ω * L t i * g t) = _
    ring
  have hsq (t) (ht : t ∈ s) : d.weight n t ω * r t^2 ≤
      (6*I)^2 * (4*cst Z*d.B n ^ 2*d.weight n t ω + 4*d.γ^t*(d.w n t ω*d.Rerr R n t ω)) := by
    by_cases hw : d.w n t ω = 0
    · simp [weight,hw]
    have hb (i) : |L t i| ≤ 2 := (abs_sub _ _).trans
      ((add_le_add (d.xb n t i ω hw) (d.mb n t i)).trans_eq (by norm_num))
    have hdot := vec_bound _ _ (hn 0) hb
    have hr : g t ^ 2 ≤ 4*cst Z*d.B n ^ 2 + 4*d.Rerr R n t ω := by
      unfold g Rerr
      nlinarith only [d.residual R n t hz ω hw, d.alpha_sq R n t
        (Nat.le_of_lt_succ (mem_range.mp ht)) hz, sq_nonneg (d.g n t R ω - d.fitted R n t ω + d.α n t R)]
    have hs : (dotProduct (d.invM n 0) (L t))^2 ≤ (6*I)^2 :=
      sq_le_sq.mpr (hdot.trans (by rw [abs_of_pos (by positivity : 0 < 6*I)]; linarith))
    unfold r
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hs hr (sq_nonneg _) (sq_nonneg _))
      (d.weight0 _ _ _)).trans_eq (by unfold weight; ring)
  have hws := sum_le_sum hsq
  rw [← mul_sum, sum_add_distrib, ← mul_sum, show (∑ t ∈ s, 4*d.γ^t*(d.w n t ω*d.Rerr R n t ω)) =
      4*d.budget R n ω by unfold budget; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring] at hws
  have hp := d.pos n
  have hp' := d.budget0 R n ω
  have h0 : 0 ≤ cst Z := by unfold cst; positivity
  have hww : 0 ≤ ∑ t ∈ s, d.weight n t ω := sum_nonneg fun t _ => d.weight0 n t ω
  rw [he,mul_pow,Real.sq_sqrt hp.le]
  refine (mul_le_mul_of_nonneg_left (d.weight_cauchy n ω r) hp.le).trans ?_
  rw [← mul_assoc]
  have hds := (mul_le_mul_of_nonneg_left (hcap n ω) hp.le).trans_eq (mul_div_cancel₀ _ hp.ne')
  have hnn : 0 ≤ ∑ t ∈ s, d.weight n t ω*r t^2 := sum_nonneg fun t _ =>
    mul_nonneg (d.weight0 _ _ _) (sq_nonneg _)
  refine (mul_le_mul hds hws hnn hD.le).trans ?_
  have hbound := mul_le_mul_of_nonneg_left (hcap n ω) (show 0 ≤ 4*cst Z*d.B n^2 by positivity)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add_left hbound _)
    (sq_nonneg _)) hD.le).trans ?_
  have hna : 0 ≤ d.B n ^ 2 / d.h n := by positivity
  have heq : D*((6*I)^2*(4*cst Z*d.B n^2*(D/d.h n)+4*d.budget R n ω)) =
      V*(U*(d.B n^2/d.h n)+4*d.budget R n ω) := by unfold V U; ring
  rw [heq, mul_assoc V (U+4)]
  apply mul_le_mul_of_nonneg_left _ hv.le
  nlinarith [mul_nonneg hu hp']

private lemma final_limit (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => ∫ ω, {p | ε * Real.sqrt (n:ℝ) ≤ ‖pair (d.ψ .Y n p) (d.ψ .A n p)‖}.indicator
      (fun p => ‖pair (d.ψ .Y n p) (d.ψ .A n p)‖^2) ω ∂d.μ) atTop (𝓝 0) := by
  obtain ⟨Y,hY,h1⟩ := d.psi_bound .Y
  obtain ⟨A,hA,h2⟩ := d.psi_bound .A
  have hlim := (((d.loss_limit .Y).const_mul (4*Y)).add ((d.loss_limit .A).const_mul (4*A)))
  simp only [mul_zero,add_zero] at hlim
  have htop := Real.tendsto_sqrt_atTop.comp d.nh
  refine tendsto_const_nhds.squeeze' hlim ?_ ?_
  · exact Eventually.of_forall fun n => integral_nonneg fun ω => by rw [Set.indicator]; split <;> positivity
  filter_upwards [h1,h2,d.blim.eventually (eventually_ge_atTop 1),
    htop.eventually (eventually_ge_atTop (8*(Y+A)/ε^2))] with n hY' hA' hb hn
  have hp := d.pos n
  have hs : (Y+A)*(d.B n ^ 2/d.h n) ≤ ε^2*(n:ℝ)/2 := by
    have hc : d.B n ^ 2 ≤ 4*Real.sqrt ((n:ℝ)*d.h n) := by
      have he : d.b n^2 = Real.sqrt ((n:ℝ)*d.h n) := Real.sq_sqrt (by positivity)
      unfold B; nlinarith
    change 8*(Y+A)/ε^2 ≤ Real.sqrt ((n:ℝ)*d.h n) at hn
    rw [div_le_iff₀ (sq_pos_of_pos hε)] at hn
    rw [← mul_div_assoc, div_le_iff₀ hp]
    have hhh := mul_le_mul_of_nonneg_right hn (Real.sqrt_nonneg ((n:ℝ)*d.h n))
    have he := Real.sq_sqrt (show 0 ≤ (n:ℝ)*d.h n by positivity)
    nlinarith only [hhh,mul_le_mul_of_nonneg_left hc (show 0 ≤ Y+A by positivity),
      congrArg (ε^2 * ·) he]
  let E := fun ω => 2*Y*d.budget .Y n ω + 2*A*d.budget .A n ω
  have hI := d.budget_control .Y n
  have hJ := d.budget_control .A n
  have hi : Integrable E d.μ := (hI.1.const_mul _).add (hJ.1.const_mul _)
  refine (integral_mono_of_nonneg ?_ hi ?_).trans ?_
  · filter_upwards with ω
    rw [Set.indicator]; split <;> positivity
  · filter_upwards with ω
    have h0 := d.budget0 .Y n ω
    have h0' := d.budget0 .A n ω
    dsimp only [E]
    rw [Set.indicator]
    split
    · rename_i he
      have hx := pow_le_pow_left₀ (by positivity : 0 ≤ ε*Real.sqrt (n:ℝ)) he 2
      rw [mul_pow,Real.sq_sqrt (by positivity)] at hx
      have eq : ‖pair (d.ψ .Y n ω) (d.ψ .A n ω)‖^2 = d.ψ .Y n ω ^2 + d.ψ .A n ω ^2 := by
        simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,pair,Real.norm_eq_abs]
      rw [eq] at hx ⊢
      linarith only [hx,hs,hY' ω,hA' ω]
    · positivity
  · unfold E
    rw [integral_add (hI.1.const_mul _) (hJ.1.const_mul _), integral_const_mul, integral_const_mul]
    linarith only [mul_le_mul_of_nonneg_left hI.2 hY.le, mul_le_mul_of_nonneg_left hJ.2 hA.le]

end Design

theorem solution (M : Model) (T : ℕ∞) (γ c : ℝ)
    (f : (t : ℕ) → PHist t → ℝ → ℝ) (K : ℝ → ℝ) (h : ℕ → ℝ) (Tn : ℕ → ℕ)
    (hcond : Thm5Conditions_v2 M T γ c f K h Tn) :
    ∀ ε : ℝ, 0 < ε →
      let W := fun n ω => pair (psiN M γ c K (h n) (Tn n) .Y ω) (psiN M γ c K (h n) (Tn n) .A ω)
      Tendsto (fun n : ℕ => ∫ ω, {ω' | ε * Real.sqrt (n : ℝ) ≤ ‖W n ω'‖}.indicator
        (fun ω' => ‖W n ω'‖^2) ω ∂(law M c)) atTop (𝓝 0) := by
  obtain ⟨⟨⟨hγ,hf,_,⟨η,Bf,Bm,h5,h6⟩,ho,hh,hsmall,hcut⟩,hnh⟩,_,hui⟩ := hcond
  have h0 : Tendsto h atTop (𝓝 0) := hsmall.trans_tendsto
    (by simpa only [Function.comp_def,neg_div] using
      (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/5)).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have ht (he : T = ⊤) : Tendsto (fun n => ((Tn n : ℝ)+1)*γ^(Tn n+1)/h n) atTop (𝓝 0) := by
    have h1 := (Asymptotics.isLittleO_iff_tendsto (g := fun n => h n ^ 3) (fun n hn => False.elim ((pow_ne_zero 3 (hh n).ne') hn))).mp
      (hcut he).2
    have h2 := h1.mul (h0.pow 2)
    rw [zero_mul] at h2
    refine h2.congr fun n => ?_
    have := hh n
    field_simp
  let d : Design := ⟨M,T,γ,c,f,K,h,Tn,η,Bf,Bm,hγ,hf,h5,h6,ho,hh,h0,hnh,ht,hui⟩
  exact d.final_limit
