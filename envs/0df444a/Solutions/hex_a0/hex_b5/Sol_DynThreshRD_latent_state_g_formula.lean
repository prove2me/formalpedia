-- Prove2me | solution 1 for DynThreshRD.latent_state_g_formula
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:46:00.275746+00:00
-- url     : https://prove2.me/submissions/97e14b15-9bcd-48de-ae0b-953c0aa74c38

import Definitions.hex_e9.hex_ca.Def_DynThreshRD_LatentModel

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Finset Preorder DynThreshRD
open scoped ENNReal Classical

noncomputable section

variable {U : Type*} [MeasurableSpace U] {t : ℕ}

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

private def agrees (c : ℝ) (s : PHist t) : Prop :=
  ∀ i, (s i).2.1 = thr c (s i).1

private lemma agrees_meas (c : ℝ) (t : ℕ) : MeasurableSet {s : PHist t | agrees c s} := by
  unfold agrees
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  exact measurableSet_eq_fun (by fun_prop) ((measurable_thr c).comp (by fun_prop))

private lemma agrees_append (c : ℝ) (s : PHist t) (o : Obs) :
    agrees c (appendObs s o) ↔ agrees c s ∧ o.2.1 = thr c o.1 := by
  simp only [agrees, appendObs, Fin.forall_fin_succ', Fin.snoc_last, Fin.snoc_castSucc]

private abbrev Input (U : Type*) (t : ℕ) := U × PHist t × EReal × Bool
private abbrev Full (U : Type*) (t : ℕ) := Input U t × (ℝ × U)

private abbrev drawZ (L : LatentModel U) (t : ℕ) (ρ : Measure (U × PHist t)) :=
  ρ ⊗ₘ (L.kZ t).comap Prod.fst measurable_fst

private def assign (a : Bool) (p : (U × PHist t) × EReal) : Input U t :=
  (p.1.1, p.1.2, p.2, a)

@[fun_prop] private lemma assign_meas (a : Bool) : Measurable (assign (U := U) (t := t) a) := by
  unfold assign; fun_prop

private abbrev branches (L : LatentModel U) (t : ℕ) (ρ : Measure (U × PHist t)) :=
  (drawZ L t ρ).map (assign true) + (drawZ L t ρ).map (assign false)

private def advance (p : Full U t) : U × PHist (t + 1) :=
  (p.2.2, appendObs p.1.2.1 (p.1.2.2.1, p.1.2.2.2, p.2.1))

@[fun_prop] private lemma advance_meas : Measurable (advance (U := U) (t := t)) := by
  unfold advance; fun_prop

-- Counting both actions makes restriction to a deterministic policy exact, without rescaling.
private def refLaw (L : LatentModel U) : (t : ℕ) → Measure (U × PHist t)
  | 0 => L.u0.map (fun u => (u, default))
  | t + 1 => (branches L t (refLaw L t) ⊗ₘ L.kYU t).map advance

private instance refFinite (L : LatentModel U) (t : ℕ) : IsFiniteMeasure (refLaw L t) := by
  induction t with
  | zero =>
    have := L.u0_prob
    rw [refLaw]; infer_instance
  | succ t ih => rw [refLaw]; infer_instance

private abbrev refZ (L : LatentModel U) (t : ℕ) : Measure (PHist t × EReal) :=
  (drawZ L t (refLaw L t)).map (fun p => (p.1.2, p.2))

private abbrev refY (L : LatentModel U) (t : ℕ) : Measure ((PHist t × EReal × Bool) × ℝ) :=
  (branches L t (refLaw L t) ⊗ₘ L.kYU t).map (fun p => (p.1.2, p.2.1))

private def cutTop (z : EReal) : EReal := if z = ⊤ then ⊥ else z

@[fun_prop] private lemma cutTop_meas : Measurable cutTop := by
  unfold cutTop
  exact Measurable.ite (measurableSet_singleton _) measurable_const measurable_id

private def projected (L : LatentModel U) : Model where
  kZ t := (refZ L t).condKernel.map cutTop
  kY t := (refY L t).condKernel
  markovZ _ := Kernel.IsMarkovKernel.map _ cutTop_meas
  markovY _ := by infer_instance
  noTop t s := by
    have he : cutTop ⁻¹' {⊤} = (∅ : Set EReal) := by
      ext z; by_cases h : z = ⊤ <;> simp [cutTop, h]
    rw [Kernel.map_apply _ cutTop_meas, Measure.map_apply cutTop_meas
      (measurableSet_singleton _), he, measure_empty]

private lemma z_marginal (L : LatentModel U) (t : ℕ) :
    (refZ L t).fst = (refLaw L t).map Prod.snd := by
  unfold refZ
  rw [Measure.fst_map_prodMk measurable_snd]
  change (drawZ L t (refLaw L t)).map (Prod.snd ∘ Prod.fst) = _
  rw [← Measure.map_map measurable_snd measurable_fst]
  change (drawZ L t (refLaw L t)).fst.map Prod.snd = _
  rw [Measure.fst_compProd]

private lemma y_marginal (L : LatentModel U) (t : ℕ) :
    (refY L t).fst = (branches L t (refLaw L t)).map Prod.snd := by
  unfold refY
  rw [Measure.fst_map_prodMk (show Measurable (fun p : Full U t => p.2.1) by fun_prop)]
  change (branches L t (refLaw L t) ⊗ₘ L.kYU t).map (Prod.snd ∘ Prod.fst) = _
  rw [← Measure.map_map measurable_snd measurable_fst]
  change (branches L t (refLaw L t) ⊗ₘ L.kYU t).fst.map Prod.snd = _
  rw [Measure.fst_compProd]

private lemma integrate_z (L : LatentModel U) (t : ℕ) {f : PHist t × EReal → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ r, ∫⁻ z, f (r.2, z) ∂(projected L).kZ t r.2 ∂refLaw L t) =
    ∫⁻ p, f (p.1.2, p.2) ∂drawZ L t (refLaw L t) := by
  have hn : ∀ᵐ p ∂drawZ L t (refLaw L t), p.2 ≠ ⊤ := by
    rw [ae_iff]
    simp only [ne_eq, not_not]
    rw [Measure.compProd_apply (show MeasurableSet {p : (U × PHist t) × EReal | p.2 = ⊤}
      from measurable_snd (measurableSet_singleton _))]
    have he (r : U × PHist t) : Prod.mk r ⁻¹' {p : (U × PHist t) × EReal | p.2 = ⊤} = {⊤} := rfl
    simp only [he, Kernel.comap_apply, L.noTop, lintegral_zero]
  let g : PHist t × EReal → ℝ≥0∞ := fun p => f (p.1, cutTop p.2)
  have hg : Measurable g := hf.comp (measurable_fst.prodMk (cutTop_meas.comp measurable_snd))
  have hd := Measure.lintegral_condKernel (ρ := refZ L t) hg
  rw [z_marginal, lintegral_map (hg.lintegral_kernel_prod_right' (κ := (refZ L t).condKernel))
    measurable_snd] at hd
  refine Eq.trans ?_ (hd.trans ?_)
  · apply lintegral_congr
    intro r
    exact Kernel.lintegral_map _ cutTop_meas _ (hf.comp (measurable_const.prodMk measurable_id))
  · rw [lintegral_map hg (by fun_prop)]
    apply lintegral_congr_ae
    filter_upwards [hn] with p hp
    simp [g, cutTop, hp]

private lemma prune (L : LatentModel U) (c : ℝ) (t : ℕ)
    {f : Input U t → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ b, if b.2.2.2 = thr c b.2.2.1 then f b else 0 ∂branches L t (refLaw L t)) =
    ∫⁻ p, f (assign (thr c p.2) p) ∂drawZ L t (refLaw L t) := by
  have h : Measurable (fun b : Input U t => if b.2.2.2 = thr c b.2.2.1 then f b else 0) :=
    Measurable.ite (measurableSet_eq_fun (by fun_prop) ((measurable_thr c).comp (by fun_prop)))
      hf measurable_const
  rw [lintegral_add_measure, lintegral_map h (assign_meas true), lintegral_map h (assign_meas false)]
  erw [← lintegral_add_left (h.comp (assign_meas true))]
  apply lintegral_congr
  intro p
  cases hp : thr c p.2 <;> simp [assign, hp]

private lemma integrate_obs (L : LatentModel U) (c : ℝ) (t : ℕ)
    {f : PHist t × Obs → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ r, ∫⁻ o, f (r.2, o) ∂stepKernel (projected L) c t r.2 ∂refLaw L t) =
    ∫⁻ p, (if p.1.2.2.2 = thr c p.1.2.2.1 then
      f (p.1.2.1, p.1.2.2.1, p.1.2.2.2, p.2.1) else 0)
      ∂(branches L t (refLaw L t) ⊗ₘ L.kYU t) := by
  let g : (PHist t × EReal × Bool) × ℝ → ℝ≥0∞ := fun p =>
    f (p.1.1, p.1.2.1, p.1.2.2, p.2)
  let G : PHist t × EReal × Bool → ℝ≥0∞ := fun q => ∫⁻ y, g (q, y) ∂(refY L t).condKernel q
  have hg : Measurable g := hf.comp (by fun_prop)
  have hG : Measurable G := hg.lintegral_kernel_prod_right'
  let h : PHist t × EReal → ℝ≥0∞ := fun q => G (q.1, q.2, thr c q.2)
  have hh : Measurable h := hG.comp (measurable_fst.prodMk
    (measurable_snd.prodMk ((measurable_thr c).comp measurable_snd)))
  let j := fun p : (PHist t × EReal × Bool) × ℝ =>
    if p.1.2.2 = thr c p.1.2.1 then g p else 0
  have hj : Measurable j := Measurable.ite (measurableSet_eq_fun (by fun_prop)
    ((measurable_thr c).comp (by fun_prop))) hg measurable_const
  have hd := Measure.lintegral_condKernel (ρ := refY L t) hj
  rw [y_marginal, lintegral_map (hj.lintegral_kernel_prod_right' (κ := (refY L t).condKernel))
    measurable_snd] at hd
  refine Eq.trans ?_ ((integrate_z L t hh).trans ((prune L c t (hG.comp measurable_snd)).symm.trans
    (Eq.trans ?_ (hd.trans ?_))))
  · apply lintegral_congr
    intro r
    have hm : Measurable (fun o => f (r.2, o)) := hf.comp (measurable_const.prodMk measurable_id)
    rw [stepKernel, Kernel.lintegral_map _ (measurable_obsOf c) _ hm]
    exact Kernel.lintegral_compProd _ _ _ (hm.comp (measurable_obsOf c))
  · apply lintegral_congr
    intro b
    by_cases e : b.2.2.2 = thr c b.2.2.1 <;> simp [j, G, e]
  · rw [lintegral_map hj (by fun_prop)]

private def stateStep (L : LatentModel U) (c : ℝ) (t : ℕ) :
    Kernel (U × PHist t) (U × Obs) :=
  (((L.kZ t).comap Prod.fst measurable_fst) ⊗ₖ
    ((L.kYU t).comap (fun p : (U × PHist t) × EReal => assign (thr c p.2) p)
      (by unfold assign; have := measurable_thr c; fun_prop))).map
    (fun p : EReal × (ℝ × U) => (p.2.2, ((p.1, thr c p.1, p.2.1) : Obs)))

private instance stateMarkov (L : LatentModel U) (c : ℝ) (t : ℕ) : IsMarkovKernel (stateStep L c t) := by
  unfold stateStep; exact Kernel.IsMarkovKernel.map _ (measurable_latentOut c)

private lemma integrate_latent (L : LatentModel U) (c : ℝ) (t : ℕ)
    {f : (U × PHist t) × (U × Obs) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ r, ∫⁻ o, f (r, o) ∂stateStep L c t r ∂refLaw L t) =
    ∫⁻ p, (if p.1.2.2.2 = thr c p.1.2.2.1 then
      f ((p.1.1, p.1.2.1), p.2.2, p.1.2.2.1, p.1.2.2.2, p.2.1) else 0)
      ∂(branches L t (refLaw L t) ⊗ₘ L.kYU t) := by
  let g : Full U t → ℝ≥0∞ := fun p =>
    f ((p.1.1, p.1.2.1), p.2.2, p.1.2.2.1, p.1.2.2.2, p.2.1)
  have hg : Measurable g := hf.comp (by fun_prop)
  let j := fun p : Full U t => if p.1.2.2.2 = thr c p.1.2.2.1 then g p else 0
  have hj : Measurable j := Measurable.ite (measurableSet_eq_fun (by fun_prop)
    ((measurable_thr c).comp (by fun_prop))) hg measurable_const
  have hG := hg.lintegral_kernel_prod_right' (κ := L.kYU t)
  have hp := prune L c t hG
  have ha : Measurable (fun p : (U × PHist t) × EReal => assign (thr c p.2) p) := by
    unfold assign; have := measurable_thr c; fun_prop
  erw [Measure.lintegral_compProd (hG.comp ha)] at hp
  refine Eq.trans ?_ (hp.symm.trans ((Eq.trans ?_ (Measure.lintegral_compProd hj).symm)))
  · apply lintegral_congr
    intro r
    have hm : Measurable (fun o => f (r, o)) := hf.comp (measurable_const.prodMk measurable_id)
    rw [stateStep, Kernel.lintegral_map _ (measurable_latentOut c) _ hm]
    exact Kernel.lintegral_compProd _ _ _ (hm.comp (measurable_latentOut c))
  · apply lintegral_congr
    intro b
    by_cases e : b.2.2.2 = thr c b.2.2.1 <;> simp [j, e]

private lemma traj_init {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (κ : (n : ℕ) → Kernel (Iic n → X) X) [∀ n, IsMarkovKernel (κ n)] :
    (Kernel.trajMeasure (X := fun _ => X) μ κ).map (fun ω => ω 0) = μ := by
  have he : (fun ω : ℕ → X => ω 0) =
      (fun s : Iic 0 → X => s default) ∘ frestrictLe (π := fun _ : ℕ => X) 0 := rfl
  rw [he, ← Measure.map_map (show Measurable (fun s : Iic 0 → X => s default) from
      measurable_pi_apply _) (measurable_frestrictLe (X := fun _ : ℕ => X) 0),
    Kernel.trajMeasure, Measure.map_comp _ _ (measurable_frestrictLe _),
    Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp,
    Measure.map_map (measurable_pi_apply _) (by fun_prop)]
  exact Measure.map_id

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

private lemma latent_hist (L : LatentModel U) (c : ℝ) (t : ℕ)
    {F : Obs × U × PHist t → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ ω, F ((ω 0).2, (ω t).1, St (obsPart ω) t) ∂latentLaw L c) =
    ∫⁻ r, if agrees c r.2 then F (default, r) else 0 ∂refLaw L t := by
  have := L.u0_prob
  induction t with
  | zero =>
    have e (ω : ℕ → U × Obs) : St (obsPart ω) 0 = default := Subsingleton.elim _ _
    simp only [e]
    let f : U × Obs → ℝ≥0∞ := fun p => F (p.2, p.1, default)
    have hf : Measurable f := hF.comp (by fun_prop)
    change (∫⁻ ω, f (ω 0) ∂latentLaw L c) = _
    rw [← lintegral_map hf (measurable_pi_apply _), latentLaw, traj_init, lintegral_map hf
      (by fun_prop), refLaw]
    have e0 (s : PHist 0) : agrees c s := by intro i; exact Fin.elim0 i
    simp only [e0, if_true]
    rw [lintegral_map (show Measurable (fun r : U × PHist 0 => F (default, r)) by fun_prop)
      (by fun_prop)]
  | succ t ih =>
    let f := fun p : (Iic t → U × Obs) × (U × Obs) =>
      F ((p.1 ⟨0, mem_Iic.mpr (Nat.zero_le _)⟩).2, p.2.1, appendObs (sCur t p.1) p.2.2)
    have hf : Measurable f := by
      have hs := measurable_sCur (U := U) t
      unfold f; fun_prop
    let G := fun p : Obs × U × PHist t => ∫⁻ o, F (p.1, o.1, appendObs p.2.2 o.2) ∂stateStep L c t p.2
    have hG : Measurable G := by
      let k : Kernel (Obs × U × PHist t) (U × Obs) := (stateStep L c t).comap _ measurable_snd
      have hk : IsMarkovKernel k := by unfold k; infer_instance
      have hm : Measurable (fun p : (Obs × U × PHist t) × U × Obs =>
          F (p.1.1, p.2.1, appendObs p.1.2.2 p.2.2)) := by fun_prop
      exact hm.lintegral_kernel_prod_right' (κ := k)
    simp only [st_succ]
    have hμ : IsProbabilityMeasure (L.u0.map (fun u => (u, (default : Obs)))) :=
      Measure.isProbabilityMeasure_map (by fun_prop)
    refine (traj_ind _ (latentStep L c) t hf).trans (Eq.trans ?_ ((ih hG).trans ?_))
    · apply lintegral_congr
      intro ω
      let H := fun o : U × Obs => F ((ω 0).2, o.1, appendObs (St (obsPart ω) t) o.2)
      have hH : Measurable H := by unfold H; fun_prop
      change (∫⁻ o, H o ∂latentStep L c t (frestrictLe t ω)) =
        ∫⁻ o, H o ∂stateStep L c t ((ω t).1, St (obsPart ω) t)
      rw [latentStep, stateStep, Kernel.lintegral_map _ (measurable_latentOut c) _ hH,
        Kernel.lintegral_map _ (measurable_latentOut c) _ hH]
      have hh := hH.comp (measurable_latentOut c)
      simp only [Function.comp_def] at hh
      rw [Kernel.lintegral_compProd _ _ _ hh, Kernel.lintegral_compProd _ _ _ hh]
      rfl
    · let g := fun p : (U × PHist t) × U × Obs => if agrees c p.1.2 then
          F (default, p.2.1, appendObs p.1.2 p.2.2) else 0
      have hg : Measurable g := Measurable.ite ((agrees_meas c t).preimage
        (measurable_snd.comp measurable_fst)) (by fun_prop) measurable_const
      have hm : Measurable (fun r : U × PHist (t+1) =>
          if agrees c r.2 then F (default, r) else 0) := Measurable.ite
        ((agrees_meas c _).preimage measurable_snd) (by fun_prop) measurable_const
      rw [refLaw, lintegral_map hm advance_meas]
      refine Eq.trans ?_ ((integrate_latent L c t hg).trans ?_)
      · apply lintegral_congr
        intro r
        by_cases h : agrees c r.2 <;> simp [G, g, h]
      · apply lintegral_congr
        intro p
        by_cases h : agrees c p.1.2.1 <;> simp [advance, agrees_append, g, h]

private lemma observed_hist (L : LatentModel U) (c : ℝ) (t : ℕ)
    {F : Obs × PHist t → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ ω, F (ω 0, St ω t) ∂law (projected L) c) =
    ∫⁻ r, if agrees c r.2 then F (default, r.2) else 0 ∂refLaw L t := by
  have := L.u0_prob
  induction t with
  | zero =>
    have e (ω : ℕ → Obs) : St ω 0 = default := Subsingleton.elim _ _
    simp only [e]
    have hf : Measurable (fun o => F (o, default)) := by fun_prop
    rw [← lintegral_map hf (measurable_pi_apply _), law, traj_init, lintegral_dirac, refLaw]
    have e0 (s : PHist 0) : agrees c s := by intro i; exact Fin.elim0 i
    simp only [e0, if_true]
    rw [lintegral_map (show Measurable (fun r : U × PHist 0 => F (default, r.2)) by fun_prop)
      (by fun_prop)]
    simp
  | succ t ih =>
    let f := fun p : (Iic t → Obs) × Obs =>
      F (p.1 ⟨0, mem_Iic.mpr (Nat.zero_le _)⟩, appendObs (dropDummy t p.1) p.2)
    have hf : Measurable f := by
      have hs := measurable_dropDummy t
      unfold f; fun_prop
    let G := fun p : Obs × PHist t => ∫⁻ o, F (p.1, appendObs p.2 o) ∂stepKernel (projected L) c t p.2
    have hG : Measurable G := by
      let k : Kernel (Obs × PHist t) Obs := (stepKernel (projected L) c t).comap _ measurable_snd
      have hk : IsMarkovKernel k := by unfold k; infer_instance
      have hm : Measurable (fun p : (Obs × PHist t) × Obs => F (p.1.1, appendObs p.1.2 p.2)) := by fun_prop
      exact hm.lintegral_kernel_prod_right' (κ := k)
    simp only [st_succ]
    refine (traj_ind (Measure.dirac default) (trajKernel (projected L) c) t hf).trans
      ((ih hG).trans ?_)
    let g := fun p : PHist t × Obs => if agrees c p.1 then F (default, appendObs p.1 p.2) else 0
    have hg : Measurable g := Measurable.ite ((agrees_meas c t).preimage measurable_fst)
      (by fun_prop) measurable_const
    have hm : Measurable (fun r : U × PHist (t+1) =>
        if agrees c r.2 then F (default, r.2) else 0) := Measurable.ite
      ((agrees_meas c _).preimage measurable_snd) (by fun_prop) measurable_const
    rw [refLaw, lintegral_map hm advance_meas]
    refine Eq.trans ?_ ((integrate_obs L c t hg).trans ?_)
    · apply lintegral_congr
      intro r
      by_cases h : agrees c r.2 <;> simp [G, g, h]
    · apply lintegral_congr
      intro p
      by_cases h : agrees c p.1.2.1 <;> simp [advance, agrees_append, g, h]

private def restore (t : ℕ) (p : Obs × PHist t) (i : Iic t) : Obs :=
  if h : i.1 = 0 then p.1 else p.2 ⟨i.1 - 1, by have := mem_Iic.mp i.2; omega⟩

private lemma restore_meas (t : ℕ) : Measurable (restore t) := by
  apply measurable_pi_lambda
  intro i
  by_cases h : i.1 = 0
  · simp only [restore, dif_pos h]; exact measurable_fst
  · simp only [restore, dif_neg h]; exact (measurable_pi_apply _).comp measurable_snd

private lemma restore_eq (t : ℕ) (ω : ℕ → Obs) :
    restore t (ω 0, St ω t) = frestrictLe (π := fun _ : ℕ => Obs) t ω := by
  funext i
  by_cases h : i.1 = 0
  · simp [restore, h, frestrictLe]
  · simp only [restore, dif_neg h, St, Nat.sub_add_cancel (show 1 ≤ i.1 by omega)]
    rfl

theorem solution {U : Type*} [MeasurableSpace U] (L : LatentModel U) :
    ∃ M : Model, ∀ c : ℝ, (latentLaw L c).map obsPart = law M c := by
  refine ⟨projected L, fun c => ?_⟩
  let P := fun I : Finset ℕ => (law (projected L) c).map (I.restrict (π := fun _ => Obs))
  have hp : IsProjectiveMeasureFamily (α := fun _ : ℕ => Obs) P := by
    intro I J h
    unfold P
    exact (Measure.map_map (Finset.measurable_restrict₂ (X := fun _ : ℕ => Obs) h)
      (Finset.measurable_restrict (X := fun _ : ℕ => Obs) I)).symm
  have ho : Measurable (obsPart (U := U)) := by unfold obsPart; fun_prop
  have h : IsProjectiveLimit (law (projected L) c) P := fun _ => rfl
  refine IsProjectiveLimit.unique ((isProjectiveLimit_nat_iff hp _).mpr ?_) h
  intro t
  apply Measure.ext_of_lintegral
  intro f hf
  let F := f ∘ restore t
  have hF : Measurable F := hf.comp (restore_meas t)
  have hm : Measurable (fun p : Obs × U × PHist t => F (p.1, p.2.2)) := by fun_prop
  have he := (latent_hist L c t hm).trans (observed_hist L c t hF).symm
  simp only [F, Function.comp_apply, restore_eq] at he
  change _ = ∫⁻ x, f x ∂(law (projected L) c).map (frestrictLe t)
  rw [lintegral_map hf (measurable_frestrictLe t),
    lintegral_map (show Measurable (fun ω : ℕ → Obs => f (frestrictLe t ω)) by fun_prop) ho,
    lintegral_map hf (measurable_frestrictLe t)]
  have e (ω : ℕ → U × Obs) :
      restore t ((ω 0).2, St (obsPart ω) t) = frestrictLe t (obsPart ω) := restore_eq t (obsPart ω)
  simp only [e] at he
  exact he
