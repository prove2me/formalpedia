-- Prove2me | solution 1 for DynThreshRD.fixed_effects_representation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:05:00.183571+00:00
-- url     : https://prove2.me/submissions/cf4126d1-63a3-4cee-9373-2273e363b470

import Definitions.hex_11.hex_ac.Def_DynThreshRD_Conditions
section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Finset Preorder
open scoped ENNReal Topology
noncomputable section
namespace DynThreshRD
namespace G2
namespace LOC
lemma measurable_liftHist (t : ℕ) : Measurable (liftHist t) := by
  refine measurable_pi_lambda _ fun i => ?_
  by_cases h : (i : ℕ) = 0
  · simp only [liftHist, h, dif_pos]; exact measurable_const
  · simp only [liftHist, h, dif_neg, not_false_eq_true]; exact measurable_pi_apply _
lemma measurable_St (t : ℕ) : Measurable (fun ω : ℕ → Obs => St ω t) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _
lemma measurable_snoc (t : ℕ) :
    Measurable (fun p : PHist t × Obs => (Fin.snoc p.1 p.2 : PHist (t + 1))) := by
  refine measurable_pi_lambda _ fun j => ?_
  rcases Fin.eq_castSucc_or_eq_last j with ⟨k, rfl⟩ | rfl
  · simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply k).comp measurable_fst
  · simp only [Fin.snoc_last]; exact measurable_snd
lemma ext_liftHist (t : ℕ) (s : PHist t) (o : Obs) :
    IicProdIoc (X := fun _ : ℕ => Obs) t (t + 1)
      (liftHist t s, MeasurableEquiv.piSingleton (X := fun _ : ℕ => Obs) t o) =
      liftHist (t + 1) (Fin.snoc s o) := by
  funext i; rcases i with ⟨i, hi⟩; simp only [IicProdIoc, liftHist]
  by_cases h : i ≤ t
  · rw [dif_pos h]
    by_cases h0 : i = 0
    · simp [h0]
    · simp only [h0, dite_false]
      have : i - 1 < t := by omega
      rw [Fin.snoc]; simp [this]
  · rw [dif_neg h]
    have hi' : i = t + 1 := by simp at hi; omega
    subst hi'; simp [MeasurableEquiv.piSingleton, Fin.snoc]
lemma dropDummy_liftHist (t : ℕ) (s : PHist t) : dropDummy t (liftHist t s) = s := by
  funext j; simp [dropDummy, liftHist]
variable (M : Model) (c : ℝ)
lemma lintegral_traj_succ (a : ℕ) (x : Iic a → Obs) {F : (ℕ → Obs) → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ ω, F ω ∂(Kernel.traj (X := fun _ => Obs) (trajKernel M c) a x) =
      ∫⁻ y, ∫⁻ ω, F ω ∂(Kernel.traj (X := fun _ => Obs) (trajKernel M c) (a + 1)
        (IicProdIoc (X := fun _ => Obs) a (a + 1)
          (x, MeasurableEquiv.piSingleton (X := fun _ => Obs) a y))) ∂(trajKernel M c a x) := by
  have hI : Measurable (IicProdIoc (X := fun _ => Obs) a (a + 1)) := measurable_IicProdIoc
  have hg : Measurable (fun p => ∫⁻ b, F b ∂(Kernel.traj (X := fun _ => Obs) (trajKernel M c) (a + 1)
      (IicProdIoc (X := fun _ => Obs) a (a + 1) p))) := (hF.lintegral_kernel).comp hI
  rw [← Kernel.traj_comp_partialTraj (Nat.le_add_right a 1), Kernel.lintegral_comp _ _ _ hF,
    Kernel.partialTraj_succ_self, Kernel.map_apply _ hI,
    lintegral_map (hF.lintegral_kernel) hI, Kernel.lintegral_id_prod hg,
    Kernel.map_apply _ (MeasurableEquiv.measurable _),
    lintegral_map _ (MeasurableEquiv.measurable _)]
  exact hg.comp measurable_prodMk_left
lemma lintegral_stepKernel (t : ℕ) (s : PHist t) (g : Obs → ℝ≥0∞)
    (hg : Measurable g) :
    ∫⁻ o, g o ∂(stepKernel M c t s) =
      ∫⁻ z, ∫⁻ y, g (z, thr c z, y) ∂(M.kY t (s, z, thr c z)) ∂(M.kZ t s) := by
  unfold stepKernel
  rw [Kernel.map_apply _ (measurable_obsOf c), lintegral_map hg (measurable_obsOf c),
    Kernel.lintegral_compProd _ _ _ (f := fun p : EReal × ℝ => g (p.1, thr c p.1, p.2))
      (hg.comp (measurable_obsOf c))]
  rfl
lemma law_eq :
    law M c = Kernel.traj (X := fun _ => Obs) (trajKernel M c) 0
      ((MeasurableEquiv.piUnique (fun _ : Iic 0 => Obs)).symm default) := by
  unfold law Kernel.trajMeasure
  have h1 : (Measure.dirac (default : Obs)).map ((MeasurableEquiv.piUnique (fun _ : Iic 0 => Obs)).symm)
      = Measure.dirac ((MeasurableEquiv.piUnique (fun _ : Iic 0 => Obs)).symm default) :=
    Measure.map_dirac' (MeasurableEquiv.measurable _) _
  show Measure.bind ((Measure.dirac (default : Obs)).map ((MeasurableEquiv.piUnique (fun _ : Iic 0 => Obs)).symm)) (Kernel.traj (X := fun _ => Obs) (trajKernel M c) 0) = _
  rw [h1]
  exact Measure.dirac_bind (Kernel.measurable _) _
def contK (t : ℕ) : Kernel (PHist t) (ℕ → Obs) :=
  (Kernel.traj (X := fun _ => Obs) (trajKernel M c) t).comap (liftHist t) (measurable_liftHist t)
instance (t : ℕ) : IsMarkovKernel (contK M c t) := by unfold contK; infer_instance
lemma contK_apply (t : ℕ) (s : PHist t) : contK M c t s = contLaw M c t s := rfl
lemma measurable_snocMap (t : ℕ) :
    Measurable (fun p : (PHist t × EReal × Bool) × ℝ =>
      (Fin.snoc p.1.1 ((p.1.2.1, p.1.2.2, p.2) : Obs) : PHist (t + 1))) :=
  (measurable_snoc t).comp ((measurable_fst.comp measurable_fst).prodMk
    ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
      ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)))
def FK (t : ℕ) : Kernel (PHist t × EReal × Bool) (ℕ → Obs) :=
  ((M.kY t) ⊗ₖ ((contK M c (t + 1)).comap _ (measurable_snocMap t))).map Prod.snd
instance (t : ℕ) : IsMarkovKernel (FK M c t) := by
  unfold FK; exact Kernel.IsMarkovKernel.map _ measurable_snd
lemma measurable_forcedFun (t : ℕ) (s : PHist t) (z : EReal) (a : Bool) :
    Measurable (fun y : ℝ => contLaw M c (t + 1) (Fin.snoc s ((z, a, y) : Obs))) :=
  (contK M c (t + 1)).measurable.comp ((measurable_snoc t).comp
    (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_id))))
lemma FK_apply (t : ℕ) (s : PHist t) (z : EReal) (a : Bool) :
    FK M c t (s, z, a) = forcedLaw M c t s z a := by
  ext S hS
  rw [FK, Kernel.map_apply' _ measurable_snd _ hS,
    Kernel.compProd_apply (hS.preimage measurable_snd), forcedLaw,
    Measure.bind_apply hS (measurable_forcedFun M c t s z a).aemeasurable]
  rfl
instance (t : ℕ) (s : PHist t) (z : EReal) (a : Bool) :
    IsProbabilityMeasure (forcedLaw M c t s z a) := by
  rw [← FK_apply]; infer_instance
instance (t : ℕ) (s : PHist t) : IsProbabilityMeasure (contLaw M c t s) := by
  rw [← contK_apply]; infer_instance
lemma lintegral_forcedLaw (t : ℕ) (s : PHist t) (z : EReal) (a : Bool) {G : (ℕ → Obs) → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ ω, G ω ∂(forcedLaw M c t s z a) =
      ∫⁻ y, ∫⁻ ω, G ω ∂(contLaw M c (t + 1) (Fin.snoc s ((z, a, y) : Obs))) ∂(M.kY t (s, z, a)) := by
  rw [forcedLaw, Measure.lintegral_bind (measurable_forcedFun M c t s z a).aemeasurable
    hG.aemeasurable]
lemma lintegral_contLaw (t : ℕ) (s : PHist t) {G : (ℕ → Obs) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, G ω ∂(contLaw M c t s) =
      ∫⁻ z, ∫⁻ ω, G ω ∂(forcedLaw M c t s z (thr c z)) ∂(M.kZ t s) := by
  rw [contLaw, lintegral_traj_succ M c t _ hG]
  change ∫⁻ y, _ ∂(stepKernel M c t (dropDummy t (liftHist t s))) = _
  rw [dropDummy_liftHist]
  have hm : Measurable (fun y : Obs => ∫⁻ ω, G ω ∂(Kernel.traj (X := fun _ => Obs) (trajKernel M c) (t + 1)
      (IicProdIoc (X := fun _ => Obs) t (t + 1)
        (liftHist t s, MeasurableEquiv.piSingleton (X := fun _ => Obs) t y)))) :=
    hG.lintegral_kernel.comp (measurable_IicProdIoc.comp (measurable_const.prodMk (MeasurableEquiv.measurable _)))
  rw [lintegral_stepKernel M c t s _ hm]
  refine lintegral_congr fun z => ?_
  rw [lintegral_forcedLaw M c t s z _ hG]
  simp_rw [ext_liftHist]
  rfl
lemma ae_traj_frestrict (t : ℕ) (x : Iic t → Obs) :
    ∀ᵐ ω ∂(Kernel.traj (X := fun _ => Obs) (trajKernel M c) t x), frestrictLe t ω = x := by
  have h := Kernel.traj_map_frestrictLe_apply (X := fun _ => Obs) (κ := trajKernel M c) t t x
  rw [Kernel.partialTraj_self, Kernel.id_apply] at h
  have : ∀ᵐ y ∂((Kernel.traj (X := fun _ => Obs) (trajKernel M c) t x).map (frestrictLe t)), y = x := by
    rw [h, ae_dirac_eq]; exact Filter.eventually_pure.2 rfl
  exact ae_of_ae_map (measurable_frestrictLe t).aemeasurable this
lemma ae_law_zero : ∀ᵐ ω ∂(law M c), ω 0 = default := by
  rw [law_eq]
  filter_upwards [ae_traj_frestrict M c 0 _] with ω hω
  have := congrFun hω ⟨0, by simp⟩
  simpa [frestrictLe] using this
lemma frestrict_eq_lift (ω : ℕ → Obs) (h0 : ω 0 = default) (t : ℕ) :
    frestrictLe t ω = liftHist t (St ω t) := by
  funext i; rcases i with ⟨i, hi⟩
  simp only [frestrictLe, liftHist, St]
  by_cases h : i = 0
  · subst h; simp [h0]
  · simp only [h, dite_false]
    have e : i - 1 + 1 = i := by omega
    simp [e]
lemma lintegral_law (t : ℕ) {G : (ℕ → Obs) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, G ω ∂(law M c) = ∫⁻ ω, ∫⁻ ω', G ω' ∂(contLaw M c t (St ω t)) ∂(law M c) := by
  have h0 := ae_law_zero M c
  rw [law_eq] at h0 ⊢
  rw [← Kernel.traj_comp_partialTraj (Nat.zero_le t), Kernel.lintegral_comp _ _ _ hG,
    ← Kernel.traj_map_frestrictLe_apply, lintegral_map hG.lintegral_kernel (measurable_frestrictLe t)]
  rw [Kernel.traj_comp_partialTraj (Nat.zero_le t)]
  refine lintegral_congr_ae ?_
  filter_upwards [h0] with ω hω
  rw [frestrict_eq_lift ω hω t]
  rfl
def CK (t : ℕ) : Kernel (ℕ → Obs) (ℕ → Obs) :=
  (contK M c t).comap (fun ω => St ω t) (measurable_St t)
instance (t : ℕ) : IsMarkovKernel (CK M c t) := by unfold CK; infer_instance
lemma CK_apply (t : ℕ) (ω : ℕ → Obs) : CK M c t ω = contLaw M c t (St ω t) := rfl
lemma law_bind (t : ℕ) : law M c = (law M c).bind (CK M c t) := by
  ext S hS
  rw [Measure.bind_apply hS (Kernel.aemeasurable _)]
  have := lintegral_law M c t (G := S.indicator 1) (measurable_one.indicator hS)
  simpa [lintegral_indicator hS, CK_apply] using this
def ZK (t : ℕ) (s : PHist t) : Kernel EReal (ℕ → Obs) :=
  (FK M c t).comap (fun z => (s, z, thr c z))
    (measurable_const.prodMk (measurable_id.prodMk (measurable_thr c)))
instance (t : ℕ) (s : PHist t) : IsMarkovKernel (ZK M c t s) := by unfold ZK; infer_instance
lemma ZK_apply (t : ℕ) (s : PHist t) (z : EReal) : ZK M c t s z = forcedLaw M c t s z (thr c z) := by
  rw [ZK, Kernel.comap_apply, FK_apply]
lemma contLaw_bind (t : ℕ) (s : PHist t) : contLaw M c t s = (M.kZ t s).bind (ZK M c t s) := by
  ext S hS
  rw [Measure.bind_apply hS (Kernel.aemeasurable _)]
  have := lintegral_contLaw M c t s (G := S.indicator 1) (measurable_one.indicator hS)
  simpa [lintegral_indicator hS, ZK_apply] using this
lemma integral_bind' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    [SFinite μ] {κ : Kernel α β} [IsSFiniteKernel κ] {F : β → ℝ} (hF : Integrable F (μ.bind κ)) :
    ∫ y, F y ∂(μ.bind κ) = ∫ x, ∫ y, F y ∂(κ x) ∂μ := by
  have h := Kernel.integral_comp (η := κ) (κ := Kernel.const Unit μ) (a := ()) (f := F)
  simp only [Kernel.comp_apply, Kernel.const_apply] at h
  exact h hF
lemma integral_law_disint (t : ℕ) {F : (ℕ → Obs) → ℝ} (hF : Integrable F (law M c)) :
    ∫ ω, F ω ∂(law M c) =
      ∫ ω, ∫ z, ∫ ω', F ω' ∂(forcedLaw M c t (St ω t) z (thr c z)) ∂(M.kZ t (St ω t)) ∂(law M c) := by
  have hF' := hF
  rw [law_bind M c t] at hF'
  conv_lhs => rw [law_bind M c t]
  rw [integral_bind' hF']
  refine integral_congr_ae ?_
  filter_upwards [Measure.ae_integrable_of_integrable_comp hF'] with ω hω
  rw [CK_apply] at hω ⊢
  rw [contLaw_bind] at hω ⊢
  rw [integral_bind' hω]
  simp_rw [ZK_apply]
lemma lintegral_law_disint (t : ℕ) {G : (ℕ → Obs) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, G ω ∂(law M c) =
      ∫⁻ ω, ∫⁻ z, ∫⁻ ω', G ω' ∂(forcedLaw M c t (St ω t) z (thr c z)) ∂(M.kZ t (St ω t)) ∂(law M c) := by
  rw [lintegral_law M c t hG]
  simp_rw [lintegral_contLaw M c t _ hG]
lemma ae_contLaw (t : ℕ) (s : PHist t) : ∀ᵐ ω ∂(contLaw M c t s), St ω t = s := by
  filter_upwards [ae_traj_frestrict M c t (liftHist t s)] with ω hω
  funext j
  have := congrFun hω ⟨j.1 + 1, by simp⟩
  simpa [frestrictLe, liftHist, St] using this
lemma ae_forcedLaw (t : ℕ) (s : PHist t) (z : EReal) (a : Bool) :
    ∀ᵐ ω ∂(forcedLaw M c t s z a), St ω t = s ∧ Zt ω t = z ∧ (ω (t + 1)).2.1 = a := by
  have hmeas : MeasurableSet {ω : ℕ → Obs | St ω t = s ∧ Zt ω t = z ∧ (ω (t + 1)).2.1 = a} := by
    refine ((measurable_St t) (measurableSet_singleton s)).inter
      (MeasurableSet.inter ?_ ?_)
    · exact (measurable_fst.comp (measurable_pi_apply (t + 1))) (measurableSet_singleton z)
    · exact (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply (t + 1))))
        (measurableSet_singleton a)
  rw [ae_iff]
  change forcedLaw M c t s z a {ω | St ω t = s ∧ Zt ω t = z ∧ (ω (t + 1)).2.1 = a}ᶜ = 0
  rw [forcedLaw, Measure.bind_apply hmeas.compl (measurable_forcedFun M c t s z a).aemeasurable]
  refine (lintegral_congr fun y => ?_).trans lintegral_zero
  refine ae_iff.mp ?_
  filter_upwards [ae_contLaw M c (t + 1) (Fin.snoc s ((z, a, y) : Obs))] with ω hω
  refine ⟨?_, ?_, ?_⟩
  · funext j
    have := congrFun hω j.castSucc
    simpa [St] using this
  · have := congrFun hω (Fin.last t)
    simp [St] at this
    simp [Zt, this]
  · have := congrFun hω (Fin.last t)
    simp [St] at this
    simp [this]
lemma measurable_Zt (t : ℕ) : Measurable (fun ω : ℕ → Obs => Zt ω t) :=
  measurable_fst.comp (measurable_pi_apply _)
lemma measurable_At (t : ℕ) : Measurable (fun ω : ℕ → Obs => At ω t) := by
  unfold At
  exact Measurable.ite ((measurable_fst.comp (measurable_snd.comp (measurable_pi_apply _)))
    (measurableSet_singleton true)) measurable_const measurable_const
lemma measurable_Yt (t : ℕ) : Measurable (fun ω : ℕ → Obs => Yt ω t) :=
  measurable_snd.comp (measurable_snd.comp (measurable_pi_apply _))
lemma measurable_Rat (R : Resp) (t : ℕ) : Measurable (fun ω : ℕ → Obs => R.at ω t) := by
  cases R
  · exact measurable_Yt t
  · exact measurable_At t
lemma measurable_retFrom (T : ℕ∞) (γ : ℝ) (R : Resp) (t : ℕ) :
    Measurable (retFrom T γ R t) := by
  unfold retFrom
  refine Measurable.tsum fun j => ?_
  split_ifs
  · exact measurable_const.mul (measurable_Rat R _)
  · exact measurable_const
lemma measurable_Gam (γ : ℝ) (Tn : ℕ) (R : Resp) (t : ℕ) :
    Measurable (fun ω => Gam γ Tn R ω t) := by
  unfold Gam
  exact Finset.measurable_sum _ fun j _ => measurable_const.mul (measurable_Rat R _)
lemma measurable_indGe : Measurable (indGe c) := by
  unfold indGe
  exact Measurable.ite measurableSet_Ici measurable_const measurable_const
lemma measurable_kw {K : ℝ → ℝ} (hK : Measurable K) (h : ℝ) : Measurable (kw K h c) := by
  unfold kw
  refine Measurable.ite (measurableSet_singleton ⊥) measurable_const ?_
  exact hK.comp (((measurable_ereal_toReal.sub measurable_const).abs).div_const _)
lemma measurable_Kh {K : ℝ → ℝ} (hK : Measurable K) (h : ℝ) : Measurable (Kh K h c) :=
  (measurable_kw c hK h).div_const _
lemma measurable_Q (T : ℕ∞) (γ : ℝ) (R : Resp) (t : ℕ) :
    Measurable (fun p : PHist t × EReal × Bool => Q M T γ c R t p.1 p.2.1 p.2.2) := by
  have := ((measurable_retFrom T γ R t).stronglyMeasurable.integral_kernel (κ := FK M c t)).measurable
  convert this using 2 with p
  rw [Q, ← FK_apply]
theorem ae_At : ∀ᵐ ω ∂(law M c), ∀ t, At ω t = indGe c (Zt ω t) := by
  rw [ae_all_iff]; intro t
  have hB : MeasurableSet {ω : ℕ → Obs | At ω t ≠ indGe c (Zt ω t)} :=
    (measurableSet_eq_fun (measurable_At t) ((measurable_indGe c).comp (measurable_Zt t))).compl
  rw [ae_iff]
  have := lintegral_law_disint M c t (G := {ω : ℕ → Obs | At ω t ≠ indGe c (Zt ω t)}.indicator 1)
    (measurable_one.indicator hB)
  simp only [lintegral_indicator hB, Pi.one_apply, lintegral_one, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter] at this
  rw [this]
  refine (lintegral_congr fun ω => ?_).trans lintegral_zero
  refine (lintegral_congr fun z => ?_).trans lintegral_zero
  refine ae_iff.mp ?_
  filter_upwards [ae_forcedLaw M c t (St ω t) z (thr c z)] with ω' hω'
  simp only [At, indGe, hω'.2.1, hω'.2.2, thr]
  by_cases hcz : (c : EReal) ≤ z <;> simp [hcz]
lemma integral_law_prod (t : ℕ) (G : PHist t → EReal → ℝ) (X : (ℕ → Obs) → ℝ)
    (hint : Integrable (fun ω => G (St ω t) (Zt ω t) * X ω) (law M c)) :
    ∫ ω, G (St ω t) (Zt ω t) * X ω ∂(law M c) =
      ∫ ω, ∫ z, G (St ω t) z * ∫ ω', X ω' ∂(forcedLaw M c t (St ω t) z (thr c z))
        ∂(M.kZ t (St ω t)) ∂(law M c) := by
  rw [integral_law_disint M c t hint]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_forcedLaw M c t (St ω t) z (thr c z)] with ω' hω'
  rw [hω'.1, hω'.2.1]
lemma lintegral_law_prod (t : ℕ) (G : PHist t → EReal → ℝ≥0∞) (X : (ℕ → Obs) → ℝ≥0∞)
    (hG : Measurable (fun p : PHist t × EReal => G p.1 p.2)) (hX : Measurable X) :
    ∫⁻ ω, G (St ω t) (Zt ω t) * X ω ∂(law M c) =
      ∫⁻ ω, ∫⁻ z, G (St ω t) z * ∫⁻ ω', X ω' ∂(forcedLaw M c t (St ω t) z (thr c z))
        ∂(M.kZ t (St ω t)) ∂(law M c) := by
  have hm : Measurable (fun ω => G (St ω t) (Zt ω t) * X ω) :=
    (hG.comp ((measurable_St t).prodMk (measurable_Zt t))).mul hX
  rw [lintegral_law_disint M c t hm]
  refine lintegral_congr fun ω => ?_
  refine lintegral_congr fun z => ?_
  rw [← lintegral_const_mul _ hX]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_forcedLaw M c t (St ω t) z (thr c z)] with ω' hω'
  rw [hω'.1, hω'.2.1]
end LOC
end G2
end DynThreshRD
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace DynThreshRD
namespace G2
def sideInd (side : Bool) (c : ℝ) (z : EReal) : ℝ := if side then indGe c z else 1 - indGe c z
def sideSign (side : Bool) (j : ℕ) : ℝ := if side then 1 else (-1) ^ j
def pt (M : Model) (c : ℝ) (f : (t : ℕ) → PHist t → ℝ → ℝ) (t : ℕ) : ℝ :=
  ∫ ω, f t (St ω t) c ∂(law M c)
def qt (M : Model) (T : ℕ∞) (γ c : ℝ) (f : (t : ℕ) → PHist t → ℝ → ℝ) (R : Resp) (t : ℕ)
    (a : Bool) : ℝ :=
  ∫ ω, Q M T γ c R t (St ω t) (c : EReal) a * f t (St ω t) c ∂(law M c)
namespace LOC
def psiF (K : ℝ → ℝ) (side : Bool) (j : ℕ) (u : ℝ) : ℝ :=
  K |u| * (if side then (if 0 ≤ u then 1 else 0) else (if u < 0 then 1 else 0)) * |u| ^ j
def phiF (K : ℝ → ℝ) (h c : ℝ) (side : Bool) (j : ℕ) (x : ℝ) : ℝ :=
  psiF K side j ((x - c) / h) / h
lemma kernel_bdd {K : ℝ → ℝ} (hK : KernelOK K) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u, K u ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hK.1.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun u => ?_⟩
  by_cases hu : |u| ≤ 1
  · have := hC u (by rw [Set.mem_Icc]; constructor <;> [linarith [neg_abs_le u]; linarith [le_abs_self u]])
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans (this.trans (le_max_left _ _))
  · rw [hK.2.2.1 u (lt_of_not_ge hu)]; exact le_max_right _ _
lemma psiF_nonneg {K : ℝ → ℝ} (hK : KernelOK K) (side : Bool) (j : ℕ) (u : ℝ) :
    0 ≤ psiF K side j u := by
  unfold psiF
  refine mul_nonneg (mul_nonneg (hK.2.1 _) ?_) (pow_nonneg (abs_nonneg _) _)
  split_ifs <;> norm_num
lemma psiF_eq_zero {K : ℝ → ℝ} (hK : KernelOK K) (side : Bool) (j : ℕ) {u : ℝ} (hu : 1 < |u|) :
    psiF K side j u = 0 := by
  unfold psiF; rw [hK.2.2.1 _ (by rwa [abs_abs])]; ring
lemma psiF_le {K : ℝ → ℝ} (hK : KernelOK K) {C : ℝ} (hC : ∀ u, K u ≤ C) (side : Bool) (j : ℕ)
    (u : ℝ) : psiF K side j u ≤ C := by
  have hC0 : 0 ≤ C := (hK.2.1 0).trans (hC 0)
  by_cases hu : |u| ≤ 1
  · unfold psiF
    have h1 : |u| ^ j ≤ 1 := pow_le_one₀ (abs_nonneg _) hu
    have h2 : (if side then (if 0 ≤ u then (1 : ℝ) else 0) else (if u < 0 then 1 else 0)) ≤ 1 := by
      split_ifs <;> norm_num
    have h3 : 0 ≤ (if side then (if 0 ≤ u then (1 : ℝ) else 0) else (if u < 0 then 1 else 0)) := by
      split_ifs <;> norm_num
    calc K |u| * (if side then (if 0 ≤ u then (1 : ℝ) else 0) else (if u < 0 then 1 else 0)) * |u| ^ j
        ≤ C * 1 * 1 :=
          mul_le_mul (mul_le_mul (hC _) h2 h3 hC0) h1 (pow_nonneg (abs_nonneg _) _) (by linarith)
      _ = C := by ring
  · rw [psiF_eq_zero hK side j (lt_of_not_ge hu)]; exact hC0
lemma measurable_psiF {K : ℝ → ℝ} (hK : KernelOK K) (side : Bool) (j : ℕ) :
    Measurable (psiF K side j) := by
  unfold psiF
  refine ((hK.1.measurable.comp measurable_abs).mul ?_).mul (measurable_abs.pow_const _)
  cases side
  · simp only [Bool.false_eq_true, if_false]
    exact Measurable.ite measurableSet_Iio measurable_const measurable_const
  · simp only [if_true]
    exact Measurable.ite measurableSet_Ici measurable_const measurable_const
lemma integral_psiF {K : ℝ → ℝ} (hK : KernelOK K) (side : Bool) (j : ℕ) :
    ∫ u, psiF K side j u = kappa K j := by
  have key : ∀ F : ℝ → ℝ, (∀ u ∉ Set.Icc (0 : ℝ) 1, F u = 0) →
      (∀ u ∈ Set.Ioc (0 : ℝ) 1, F u = u ^ j * K u) → ∫ u, F u = kappa K j := by
    intro F hF0 hF1
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hF0, integral_Icc_eq_integral_Ioc,
      kappa, intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_congr_fun measurableSet_Ioc hF1
  cases side
  · rw [← integral_neg_eq_self]
    apply key
    · intro u hu
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu
      rcases hu with hu | hu
      · simp [psiF]; intro h; linarith
      · exact psiF_eq_zero hK _ _ (by rw [abs_neg, abs_of_pos (by linarith)]; exact hu)
    · intro u hu
      have hu0 : 0 < u := hu.1
      simp [psiF, abs_of_pos hu0, hu0]; ring
  · apply key
    · intro u hu
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu
      rcases hu with hu | hu
      · simp [psiF, not_le.mpr hu]
      · exact psiF_eq_zero hK _ _ (by rw [abs_of_pos (by linarith)]; exact hu)
    · intro u hu
      have hu0 : 0 < u := hu.1
      simp [psiF, abs_of_pos hu0, hu0.le]; ring
lemma kappa_nonneg {K : ℝ → ℝ} (hK : KernelOK K) (j : ℕ) : 0 ≤ kappa K j := by
  rw [← integral_psiF hK true j]; exact integral_nonneg (psiF_nonneg hK true j)
variable (c : ℝ)
lemma Kh_coe (K : ℝ → ℝ) (h x : ℝ) : Kh K h c (x : EReal) = K (|x - c| / h) / h := by
  simp [Kh, kw]
lemma Kh_bot (K : ℝ → ℝ) (h : ℝ) : Kh K h c ⊥ = 0 := by simp [Kh, kw]
lemma w_eq {K : ℝ → ℝ} {h : ℝ} (hh : 0 < h) (side : Bool) (j : ℕ) (x : ℝ) :
    Kh K h c (x : EReal) * sideInd side c (x : EReal) * ((x - c) / h) ^ j =
      sideSign side j * phiF K h c side j x := by
  rw [Kh_coe, phiF, psiF, abs_div, abs_of_pos hh]
  simp only [sideInd, sideSign, indGe, EReal.coe_le_coe_iff]
  cases side
  · simp only [Bool.false_eq_true, if_false]
    by_cases hx : c ≤ x
    · have : ¬ (x - c) / h < 0 := not_lt.mpr (div_nonneg (by linarith) hh.le)
      simp [hx, this]
    · have hneg : (x - c) / h < 0 := div_neg_of_neg_of_pos (by linarith) hh
      have habs : |x - c| / h = -((x - c) / h) := by
        rw [abs_of_neg (by linarith), neg_div]
      simp only [hx, hneg, if_false, if_true, habs]
      rw [show ((x - c) / h) = -(-((x - c) / h)) by ring, neg_pow (-((x - c) / h))]
      field_simp
      ring_nf
  · simp only [if_true]
    by_cases hx : c ≤ x
    · have h0 : 0 ≤ (x - c) / h := div_nonneg (by linarith) hh.le
      have habs : |x - c| / h = (x - c) / h := by rw [abs_of_nonneg (by linarith)]
      simp only [hx, h0, if_true, habs]
      field_simp
    · have h0 : ¬ 0 ≤ (x - c) / h := not_le.mpr (div_neg_of_neg_of_pos (by linarith) hh)
      simp [hx, h0]
lemma phiF_nonneg {K : ℝ → ℝ} (hK : KernelOK K) {h : ℝ} (hh : 0 < h) (side : Bool) (j : ℕ)
    (x : ℝ) : 0 ≤ phiF K h c side j x :=
  div_nonneg (psiF_nonneg hK _ _ _) hh.le
lemma phiF_le {K : ℝ → ℝ} (hK : KernelOK K) {C : ℝ} (hC : ∀ u, K u ≤ C) {h : ℝ} (hh : 0 < h)
    (side : Bool) (j : ℕ) (x : ℝ) : phiF K h c side j x ≤ C / h :=
  div_le_div_of_nonneg_right (psiF_le hK hC _ _ _) hh.le
lemma phiF_eq_zero {K : ℝ → ℝ} (hK : KernelOK K) {h : ℝ} (hh : 0 < h) (side : Bool) (j : ℕ)
    {x : ℝ} (hx : x ∉ Set.Icc (c - h) (c + h)) : phiF K h c side j x = 0 := by
  unfold phiF
  rw [psiF_eq_zero hK, zero_div]
  rw [abs_div, abs_of_pos hh, lt_div_iff₀ hh, one_mul]
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
  rcases hx with hx | hx
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; linarith
lemma measurable_phiF {K : ℝ → ℝ} (hK : KernelOK K) (h : ℝ) (side : Bool) (j : ℕ) :
    Measurable (phiF K h c side j) :=
  ((measurable_psiF hK side j).comp ((measurable_id.sub measurable_const).div_const _)).div_const _
lemma integral_phiF {K : ℝ → ℝ} (hK : KernelOK K) {h : ℝ} (hh : 0 < h) (side : Bool) (j : ℕ) :
    ∫ x, phiF K h c side j x = kappa K j := by
  unfold phiF
  rw [integral_div]
  have : ∫ x, psiF K side j ((x - c) / h) = ∫ x, psiF K side j (h⁻¹ * (x - c)) := by
    congr 1; funext x; rw [div_eq_inv_mul]
  rw [this, integral_sub_right_eq_self (fun x => psiF K side j (h⁻¹ * x)) c,
    Measure.integral_comp_mul_left (fun u => psiF K side j u), inv_inv, abs_of_pos hh,
    integral_psiF hK, smul_eq_mul]
  field_simp
lemma integrable_phiF {K : ℝ → ℝ} (hK : KernelOK K) {h : ℝ} (hh : 0 < h) (side : Bool) (j : ℕ) :
    Integrable (phiF K h c side j) := by
  obtain ⟨C, -, hC⟩ := kernel_bdd hK
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := Set.Icc (c - h) (c + h)) ?_
    (fun x hx => phiF_eq_zero c hK hh side j hx)
  refine Measure.integrableOn_of_bounded (M := C / h) (by simp) (measurable_phiF c hK h side j).aestronglyMeasurable ?_
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (phiF_nonneg c hK hh side j x)]
  exact phiF_le c hK hC hh side j x
lemma integral_le_of_meas_le {ν μ : Measure ℝ} {I : Set ℝ} (hI : MeasurableSet I)
    (hle : ∀ S, MeasurableSet S → S ⊆ I → ν S ≤ μ S) {φ : ℝ → ℝ} (h0 : ∀ x, 0 ≤ φ x)
    (hsupp : ∀ x ∉ I, φ x = 0) (hint : Integrable φ μ) : ∫ x, φ x ∂ν ≤ ∫ x, φ x ∂μ := by
  have hres : ν.restrict I ≤ μ.restrict I := Measure.le_iff.2 fun S hS => by
    rw [Measure.restrict_apply hS, Measure.restrict_apply hS]
    exact hle _ (hS.inter hI) Set.inter_subset_right
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp (μ := ν),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp (μ := μ)]
  exact integral_mono_measure hres (ae_of_all _ h0) hint.restrict
lemma integral_phiF_bounds (ν : Measure ℝ) [IsFiniteMeasure ν] {K : ℝ → ℝ} (hK : KernelOK K)
    {h δ m Mx : ℝ} (hh : 0 < h) (hhδ : h ≤ δ) (hm : 0 ≤ m) (hMx : 0 ≤ Mx)
    (hup : ∀ S, MeasurableSet S → S ⊆ Set.Icc (c - δ) (c + δ) → ν S ≤ ENNReal.ofReal Mx * volume S)
    (hlo : ∀ S, MeasurableSet S → S ⊆ Set.Icc (c - δ) (c + δ) → ENNReal.ofReal m * volume S ≤ ν S)
    (side : Bool) (j : ℕ) :
    m * kappa K j ≤ ∫ x, phiF K h c side j x ∂ν ∧ ∫ x, phiF K h c side j x ∂ν ≤ Mx * kappa K j := by
  obtain ⟨C, -, hC⟩ := kernel_bdd hK
  have hsub : Set.Icc (c - h) (c + h) ⊆ Set.Icc (c - δ) (c + δ) :=
    Set.Icc_subset_Icc (by linarith) (by linarith)
  have hsupp : ∀ x ∉ Set.Icc (c - δ) (c + δ), phiF K h c side j x = 0 :=
    fun x hx => phiF_eq_zero c hK hh side j (fun h' => hx (hsub h'))
  have hint := integrable_phiF c hK hh side j
  have hintν : Integrable (phiF K h c side j) ν := by
    refine Integrable.of_bound (measurable_phiF c hK h side j).aestronglyMeasurable (C / h)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (phiF_nonneg c hK hh side j x)]
    exact phiF_le c hK hC hh side j x
  constructor
  · have := integral_le_of_meas_le (ν := ENNReal.ofReal m • volume) (μ := ν) measurableSet_Icc
      (fun S hS hSI => by rw [Measure.smul_apply, smul_eq_mul]; exact hlo S hS hSI)
      (phiF_nonneg c hK hh side j) hsupp hintν
    rwa [integral_smul_measure, integral_phiF c hK hh, ENNReal.toReal_ofReal hm, smul_eq_mul] at this
  · have := integral_le_of_meas_le (ν := ν) (μ := ENNReal.ofReal Mx • volume) measurableSet_Icc
      (fun S hS hSI => by rw [Measure.smul_apply, smul_eq_mul]; exact hup S hS hSI)
      (phiF_nonneg c hK hh side j) hsupp (hint.smul_measure ENNReal.ofReal_ne_top)
    rwa [integral_smul_measure, integral_phiF c hK hh, ENNReal.toReal_ofReal hMx, smul_eq_mul] at this
lemma abs_integral_w_le (ν : Measure ℝ) [IsFiniteMeasure ν] {K : ℝ → ℝ} (hK : KernelOK K)
    {η Bf D h : ℝ} (hh : 0 < h) (hhη : h ≤ η) (hBf : 0 ≤ Bf) (hD : 0 ≤ D)
    (hband : ∀ S, MeasurableSet S → S ⊆ Set.Icc (c - η) (c + η) → ν S ≤ ENNReal.ofReal Bf * volume S)
    (g : ℝ → ℝ) (hgD : ∀ x ∈ Set.Icc (c - η) (c + η), |g x| ≤ D)
    (side : Bool) (j : ℕ) :
    |∫ x, Kh K h c (x : EReal) * sideInd side c (x : EReal) * ((x - c) / h) ^ j * g x ∂ν| ≤
      D * (Bf * kappa K j) := by
  obtain ⟨C, -, hC⟩ := kernel_bdd hK
  have hsub : Set.Icc (c - h) (c + h) ⊆ Set.Icc (c - η) (c + η) :=
    Set.Icc_subset_Icc (by linarith) (by linarith)
  have hintν : Integrable (phiF K h c side j) ν := by
    refine Integrable.of_bound (measurable_phiF c hK h side j).aestronglyMeasurable (C / h)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (phiF_nonneg c hK hh side j x)]
    exact phiF_le c hK hC hh side j x
  have h1 : |∫ x, Kh K h c (x : EReal) * sideInd side c (x : EReal) * ((x - c) / h) ^ j * g x ∂ν|
      ≤ ∫ x, D * phiF K h c side j x ∂ν := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hintν.const_mul D) (Eventually.of_forall fun x => ?_)
    rw [w_eq c hh, Real.norm_eq_abs, abs_mul, abs_mul]
    have hσ : |sideSign side j| = 1 := by
      unfold sideSign; split_ifs <;> simp
    rw [hσ, one_mul, abs_of_nonneg (phiF_nonneg c hK hh side j x)]
    by_cases hx : x ∈ Set.Icc (c - h) (c + h)
    · rw [mul_comm D]
      exact mul_le_mul_of_nonneg_left (hgD x (hsub hx)) (phiF_nonneg c hK hh side j x)
    · rw [phiF_eq_zero c hK hh side j hx]; simp
  rw [integral_const_mul] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hD)
  exact (integral_phiF_bounds c ν hK hh hhη le_rfl hBf hband
    (fun S _ _ => by simp) side j).2
lemma tendsto_local (ν : Measure ℝ) [IsFiniteMeasure ν] {K : ℝ → ℝ} (hK : KernelOK K)
    {L : ℝ} (hL : 0 ≤ L)
    (hsand : ∀ ε > 0, ∃ δ > 0, ∀ S, MeasurableSet S → S ⊆ Set.Icc (c - δ) (c + δ) →
      ν S ≤ ENNReal.ofReal (L + ε) * volume S ∧ ENNReal.ofReal (L - ε) * volume S ≤ ν S)
    (g : ℝ → ℝ) (hg : Measurable g) (hgc : ContinuousAt g c)
    (h : ℕ → ℝ) (hpos : ∀ n, 0 < h n) (hlim : Tendsto h atTop (𝓝 0)) (side : Bool) (j : ℕ) :
    Tendsto (fun n => ∫ x, Kh K (h n) c (x : EReal) * sideInd side c (x : EReal) *
        ((x - c) / h n) ^ j * g x ∂ν) atTop (𝓝 (sideSign side j * kappa K j * (L * g c))) := by
  obtain ⟨C, hC0, hC⟩ := kernel_bdd hK
  set κ := kappa K j with hκdef
  have hκ : 0 ≤ κ := kappa_nonneg hK j
  have hev : ∀ δ > 0, ∀ᶠ n in atTop, h n < δ := fun δ hδ => (tendsto_order.1 hlim).2 δ hδ
  have hrw : ∀ n, ∫ x, Kh K (h n) c (x : EReal) * sideInd side c (x : EReal) *
      ((x - c) / h n) ^ j * g x ∂ν = sideSign side j * ∫ x, phiF K (h n) c side j x * g x ∂ν := by
    intro n
    rw [← integral_const_mul]
    congr 1; funext x; rw [w_eq c (hpos n)]; ring
  simp_rw [hrw]
  rw [show sideSign side j * κ * (L * g c) = sideSign side j * (κ * L * g c) by ring]
  refine Tendsto.const_mul _ ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  set ε' := ε / ((L + 1 + |g c|) * (κ + 1)) with hε'def
  have hden : 0 < (L + 1 + |g c|) * (κ + 1) := by positivity
  have hε' : 0 < ε' := div_pos hε hden
  have hε'1 : ε' ≤ 1 ∨ 1 < ε' := le_or_gt ε' 1
  obtain ⟨δ1, hδ1, hS1⟩ := hsand (min ε' 1) (lt_min hε' one_pos)
  obtain ⟨δg, hδg, hg'⟩ := Metric.continuousAt_iff.1 hgc ε' hε'
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hev (min δ1 δg) (lt_min hδ1 hδg))
  refine ⟨N, fun n hn => ?_⟩
  have hhn := hN n hn
  have hh := hpos n
  have hh1 : h n ≤ δ1 := (hhn.trans_le (min_le_left _ _)).le
  have hhg : h n < δg := hhn.trans_le (min_le_right _ _)
  have hb := integral_phiF_bounds c ν hK hh hh1 (le_max_right (L - min ε' 1) 0)
    (add_nonneg hL (le_min hε'.le zero_le_one))
    (fun S hS hSI => (hS1 S hS hSI).1)
    (fun S hS hSI => by
      rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
      exact (hS1 S hS hSI).2) side j
  have hΦlo : (L - min ε' 1) * κ ≤ ∫ x, phiF K (h n) c side j x ∂ν :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hκ).trans hb.1
  have hΦhi := hb.2
  have hmin : min ε' 1 ≤ ε' := min_le_left _ _
  have hmin1 : min ε' 1 ≤ 1 := min_le_right _ _
  have hφν : Integrable (phiF K (h n) c side j) ν := by
    refine Integrable.of_bound (measurable_phiF c hK (h n) side j).aestronglyMeasurable (C / h n)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (phiF_nonneg c hK hh side j x)]
    exact phiF_le c hK hC hh side j x
  have hptw : ∀ x, |phiF K (h n) c side j x * (g x - g c)| ≤ ε' * phiF K (h n) c side j x := by
    intro x
    rw [abs_mul, abs_of_nonneg (phiF_nonneg c hK hh side j x), mul_comm ε']
    by_cases hx : x ∈ Set.Icc (c - h n) (c + h n)
    · refine mul_le_mul_of_nonneg_left ?_ (phiF_nonneg c hK hh side j x)
      have : dist x c < δg := by
        rw [Real.dist_eq]
        exact (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩).trans_lt hhg
      exact (hg' this).le
    · rw [phiF_eq_zero c hK hh side j hx]; simp
  have hdiffint : Integrable (fun x => phiF K (h n) c side j x * (g x - g c)) ν := by
    refine Integrable.of_bound (((measurable_phiF c hK (h n) side j).mul
      (hg.sub measurable_const)).aestronglyMeasurable) (ε' * (C / h n))
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact (hptw x).trans (mul_le_mul_of_nonneg_left (phiF_le c hK hC hh side j x) hε'.le)
  have hsplit : ∫ x, phiF K (h n) c side j x * g x ∂ν =
      ∫ x, phiF K (h n) c side j x * (g x - g c) ∂ν + g c * ∫ x, phiF K (h n) c side j x ∂ν := by
    rw [← integral_const_mul, ← integral_add hdiffint (hφν.const_mul _)]
    congr 1; funext x; ring
  have hdiff : |∫ x, phiF K (h n) c side j x * (g x - g c) ∂ν| ≤ ε' * ((L + 1) * κ) := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hφν.const_mul ε') (Eventually.of_forall fun x => ?_)).trans ?_
    · rw [Real.norm_eq_abs]; exact hptw x
    · rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left (hΦhi.trans ?_) hε'.le
      exact mul_le_mul_of_nonneg_right (by linarith) hκ
  have hΦ : |∫ x, phiF K (h n) c side j x ∂ν - L * κ| ≤ ε' * κ := by
    rw [abs_le]; constructor
    · nlinarith
    · nlinarith
  rw [Real.dist_eq, hsplit]
  have hgc' : |g c| * |∫ x, phiF K (h n) c side j x ∂ν - L * κ| ≤ |g c| * (ε' * κ) :=
    mul_le_mul_of_nonneg_left hΦ (abs_nonneg _)
  calc |∫ x, phiF K (h n) c side j x * (g x - g c) ∂ν + g c * ∫ x, phiF K (h n) c side j x ∂ν
        - κ * L * g c|
      = |∫ x, phiF K (h n) c side j x * (g x - g c) ∂ν +
          g c * (∫ x, phiF K (h n) c side j x ∂ν - L * κ)| := by congr 1; ring
    _ ≤ |∫ x, phiF K (h n) c side j x * (g x - g c) ∂ν| +
          |g c| * |∫ x, phiF K (h n) c side j x ∂ν - L * κ| := by
        rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ ε' * ((L + 1) * κ) + |g c| * (ε' * κ) := add_le_add hdiff hgc'
    _ = ε' * ((L + 1 + |g c|) * κ) := by ring
    _ < ε := by
        rw [hε'def, div_mul_eq_mul_div, div_lt_iff₀ hden]
        have : (L + 1 + |g c|) * κ < (L + 1 + |g c|) * (κ + 1) :=
          mul_lt_mul_of_pos_left (by linarith) (by positivity)
        nlinarith
lemma ae_ne_top_of (μ : Measure EReal) (hTop : μ {⊤} = 0) : ∀ᵐ z ∂μ, z ≠ ⊤ := by
  rw [ae_iff]; simpa using hTop
lemma integral_EReal_eq (μ : Measure EReal) (hTop : μ {⊤} = 0) (G : EReal → ℝ) (hG : G ⊥ = 0) :
    ∫ z, G z ∂μ = ∫ x : ℝ, G (x : EReal) ∂(μ.comap Real.toEReal) := by
  rw [← EReal.measurableEmbedding_coe.integral_map, EReal.measurableEmbedding_coe.map_comap,
    setIntegral_eq_integral_of_ae_compl_eq_zero]
  filter_upwards [ae_ne_top_of μ hTop] with z hz hzr
  induction z using EReal.rec with
  | bot => exact hG
  | coe x => exact absurd ⟨x, rfl⟩ hzr
  | top => exact absurd rfl hz
lemma lintegral_EReal_eq (μ : Measure EReal) (hTop : μ {⊤} = 0) (G : EReal → ℝ≥0∞) (hG : G ⊥ = 0) :
    ∫⁻ z, G z ∂μ = ∫⁻ x : ℝ, G (x : EReal) ∂(μ.comap Real.toEReal) := by
  have hs := EReal.measurableEmbedding_coe.measurableSet_range
  rw [← EReal.measurableEmbedding_coe.lintegral_map, EReal.measurableEmbedding_coe.map_comap,
    ← lintegral_add_compl G hs]
  have : ∫⁻ z in (Set.range Real.toEReal)ᶜ, G z ∂μ = 0 := by
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    rw [Filter.EventuallyEq, ae_restrict_iff' hs.compl]
    filter_upwards [ae_ne_top_of μ hTop] with z hz hzr
    induction z using EReal.rec with
    | bot => exact hG
    | coe x => exact absurd ⟨x, rfl⟩ hzr
    | top => exact absurd rfl hz
  rw [this, add_zero]
lemma isFiniteMeasure_comap (μ : Measure EReal) [IsFiniteMeasure μ] :
    IsFiniteMeasure (μ.comap Real.toEReal) :=
  ⟨by rw [EReal.measurableEmbedding_coe.comap_apply]; exact measure_lt_top _ _⟩
lemma sand_of_density (μ : Measure EReal) (f : ℝ → ℝ)
    (hdens : ∀ B : Set ℝ, MeasurableSet B →
      μ ((fun x : ℝ => (x : EReal)) '' B) = ∫⁻ z in B, ENNReal.ofReal (f z))
    (hc : ContinuousAt f c) :
    ∀ ε > 0, ∃ δ > 0, ∀ S, MeasurableSet S → S ⊆ Set.Icc (c - δ) (c + δ) →
      μ.comap Real.toEReal S ≤ ENNReal.ofReal (f c + ε) * volume S ∧
        ENNReal.ofReal (f c - ε) * volume S ≤ μ.comap Real.toEReal S := by
  intro ε hε
  obtain ⟨δ0, hδ0, hf⟩ := Metric.continuousAt_iff.1 hc ε hε
  refine ⟨δ0 / 2, by positivity, fun S hS hSI => ?_⟩
  have hx : ∀ x ∈ S, |f x - f c| < ε := by
    intro x hxS
    have := hSI hxS
    rw [← Real.dist_eq]; refine hf ?_
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [this.1, this.2]
  rw [EReal.measurableEmbedding_coe.comap_apply]
  change μ ((fun x : ℝ => (x : EReal)) '' S) ≤ _ ∧ _ ≤ μ ((fun x : ℝ => (x : EReal)) '' S)
  rw [hdens S hS]
  constructor
  · rw [← setLIntegral_const]
    refine setLIntegral_mono' hS fun x hxS => ENNReal.ofReal_le_ofReal ?_
    linarith [(abs_lt.1 (hx x hxS)).2]
  · rw [← setLIntegral_const]
    refine setLIntegral_mono' hS fun x hxS => ENNReal.ofReal_le_ofReal ?_
    linarith [(abs_lt.1 (hx x hxS)).1]
lemma band_of_density (μ : Measure EReal) (f : ℝ → ℝ)
    (hdens : ∀ B : Set ℝ, MeasurableSet B →
      μ ((fun x : ℝ => (x : EReal)) '' B) = ∫⁻ z in B, ENNReal.ofReal (f z))
    {η Bf : ℝ} (hf : ∀ x, |x - c| ≤ η → f x ≤ Bf) :
    ∀ S, MeasurableSet S → S ⊆ Set.Icc (c - η) (c + η) →
      μ.comap Real.toEReal S ≤ ENNReal.ofReal Bf * volume S := by
  intro S hS hSI
  rw [EReal.measurableEmbedding_coe.comap_apply]
  change μ ((fun x : ℝ => (x : EReal)) '' S) ≤ _
  rw [hdens S hS, ← setLIntegral_const]
  refine setLIntegral_mono' hS fun x hxS => ENNReal.ofReal_le_ofReal (hf x ?_)
  have := hSI hxS
  rw [abs_le]; constructor <;> linarith [this.1, this.2]
lemma density_limit (ν : Measure ℝ) [IsFiniteMeasure ν] {L : ℝ} (hL : 0 ≤ L)
    (hsand : ∀ ε > 0, ∃ δ > 0, ∀ S, MeasurableSet S → S ⊆ Set.Icc (c - δ) (c + δ) →
      ν S ≤ ENNReal.ofReal (L + ε) * volume S ∧ ENNReal.ofReal (L - ε) * volume S ≤ ν S) :
    Tendsto (fun k : ℕ => ((k : ℝ) + 1) * (ν (Set.Ioc c (c + 1 / ((k : ℝ) + 1)))).toReal)
      atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hS⟩ := hsand (ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨N, fun k hk => ?_⟩
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hsmall : 1 / ((k : ℝ) + 1) ≤ δ := by
    rw [div_le_iff₀ hk1]
    have : 1 / δ < (k : ℝ) + 1 := by
      have : (N : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    rw [div_lt_iff₀ hδ] at this; linarith
  have hsub : Set.Ioc c (c + 1 / ((k : ℝ) + 1)) ⊆ Set.Icc (c - δ) (c + δ) := by
    intro x hx; constructor <;> linarith [hx.1, hx.2]
  obtain ⟨hup, hlo⟩ := hS _ measurableSet_Ioc hsub
  rw [Real.volume_Ioc, show c + 1 / ((k : ℝ) + 1) - c = 1 / ((k : ℝ) + 1) by ring] at hup hlo
  have hfin : ν (Set.Ioc c (c + 1 / ((k : ℝ) + 1))) ≠ ⊤ := measure_ne_top _ _
  have hup' := ENNReal.toReal_mono (by rw [← ENNReal.ofReal_mul (by linarith)]; exact ENNReal.ofReal_ne_top) hup
  rw [← ENNReal.ofReal_mul (by linarith), ENNReal.toReal_ofReal (by positivity)] at hup'
  set v := (ν (Set.Ioc c (c + 1 / ((k : ℝ) + 1)))).toReal with hv
  have hlo'' : (L - ε / 2) * (1 / ((k : ℝ) + 1)) ≤ v := by
    rcases le_or_gt (L - ε / 2) 0 with h0 | h0
    · exact (mul_nonpos_of_nonpos_of_nonneg h0 (by positivity)).trans ENNReal.toReal_nonneg
    · have := ENNReal.toReal_mono hfin hlo
      rwa [← ENNReal.ofReal_mul h0.le, ENNReal.toReal_ofReal (by positivity)] at this
  have e1 : ((k : ℝ) + 1) * ((L + ε / 2) * (1 / ((k : ℝ) + 1))) = L + ε / 2 := by field_simp
  have e2 : ((k : ℝ) + 1) * ((L - ε / 2) * (1 / ((k : ℝ) + 1))) = L - ε / 2 := by field_simp
  rw [Real.dist_eq, abs_lt]
  constructor
  · have := mul_le_mul_of_nonneg_left hlo'' hk1.le
    rw [e2] at this; linarith
  · have := mul_le_mul_of_nonneg_left hup' hk1.le
    rw [e1] at this; linarith
end LOC
end G2
end DynThreshRD
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology
noncomputable section
namespace DynThreshRD
namespace G2
namespace LOC
section Helpers
variable {M : Model} {T : ℕ∞} {γ c : ℝ}
lemma BA_bound (hdisc : DiscountOK T γ) : ∃ BA : ℝ, 0 ≤ BA ∧ ∀ t : ℕ,
    ∑' j : ℕ, (if ((t + j : ℕ) : ℕ∞) ≤ T then ENNReal.ofReal (γ ^ j) else 0) ≤ ENNReal.ofReal BA := by
  obtain ⟨hγ0, hγ1, hγT⟩ := hdisc
  rcases eq_top_or_lt_top T with hT | hT
  · refine ⟨(1 - γ)⁻¹, by have := hγT hT; exact inv_nonneg.2 (by linarith), fun t => ?_⟩
    have hγ := hγT hT
    calc ∑' j : ℕ, (if ((t + j : ℕ) : ℕ∞) ≤ T then ENNReal.ofReal (γ ^ j) else 0)
        ≤ ∑' j : ℕ, ENNReal.ofReal (γ ^ j) := ENNReal.tsum_le_tsum fun j => by split_ifs <;> simp
      _ = ENNReal.ofReal (∑' j : ℕ, γ ^ j) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun j => pow_nonneg hγ0.le j)
            (summable_geometric_of_lt_one hγ0.le hγ)).symm
      _ = ENNReal.ofReal (1 - γ)⁻¹ := by rw [tsum_geometric_of_lt_one hγ0.le hγ]
  · obtain ⟨k, rfl⟩ := ENat.ne_top_iff_exists.1 hT.ne
    refine ⟨(k : ℝ) + 1, by positivity, fun t => ?_⟩
    have hsupp : ∀ j ∉ Finset.range (k + 1),
        (if ((t + j : ℕ) : ℕ∞) ≤ (k : ℕ∞) then ENNReal.ofReal (γ ^ j) else 0) = 0 := by
      intro j hj
      rw [Finset.mem_range, not_lt] at hj
      rw [if_neg]
      intro h
      have : t + j ≤ k := by exact_mod_cast h
      omega
    rw [tsum_eq_sum hsupp]
    calc ∑ j ∈ Finset.range (k + 1),
          (if ((t + j : ℕ) : ℕ∞) ≤ (k : ℕ∞) then ENNReal.ofReal (γ ^ j) else 0)
        ≤ ∑ j ∈ Finset.range (k + 1), (1 : ℝ≥0∞) := by
          refine Finset.sum_le_sum fun j _ => ?_
          split_ifs
          · rw [ENNReal.ofReal_le_one]; exact pow_le_one₀ hγ0.le hγ1
          · exact zero_le
      _ = ENNReal.ofReal ((k : ℝ) + 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
          push_cast; ring
lemma enorm_retFrom_le (hγ : 0 ≤ γ) (R : Resp) (t : ℕ) (ω : ℕ → Obs) :
    ‖retFrom T γ R t ω‖ₑ ≤ absRetFrom T γ R t ω := by
  unfold retFrom absRetFrom
  refine enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun j => ?_)
  split_ifs
  · rw [enorm_mul, Real.enorm_eq_ofReal_abs (γ ^ j), abs_of_nonneg (pow_nonneg hγ j)]
  · simp
lemma enorm_At_le (ω : ℕ → Obs) (t : ℕ) : ‖At ω t‖ₑ ≤ 1 := by
  unfold At; split_ifs <;> simp
lemma absRetFrom_A_le {BA : ℝ}
    (hBA : ∀ t : ℕ, ∑' j : ℕ, (if ((t + j : ℕ) : ℕ∞) ≤ T then ENNReal.ofReal (γ ^ j) else 0) ≤
      ENNReal.ofReal BA) (t : ℕ) (ω : ℕ → Obs) :
    absRetFrom T γ .A t ω ≤ ENNReal.ofReal BA := by
  refine le_trans (ENNReal.tsum_le_tsum fun j => ?_) (hBA t)
  split_ifs
  · calc ENNReal.ofReal (γ ^ j) * ‖Resp.at .A ω (t + j)‖ₑ ≤ ENNReal.ofReal (γ ^ j) * 1 :=
          by gcongr; exact enorm_At_le ω _
      _ = _ := mul_one _
  · exact le_rfl
lemma enorm_le_one_add_sq (x : ℝ) : ‖x‖ₑ ≤ 1 + ‖x‖ₑ ^ 2 := by
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_one, ← ENNReal.ofReal_pow (abs_nonneg x),
    ← ENNReal.ofReal_add zero_le_one (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  nlinarith [abs_nonneg x, sq_abs x]
end Helpers
section Env
variable {M : Model} {T : ℕ∞} {γ c : ℝ} {f : (t : ℕ) → PHist t → ℝ → ℝ} {K : ℝ → ℝ} {η : ℝ}
  {Bf Bm2 : (t : ℕ) → PHist t → ℝ}
lemma moment_bounds (henv : Assumption5Env M T γ c f K η Bf Bm2) :
    ∃ CR : ℝ, 1 ≤ CR ∧ ∀ (R : Resp) (t : ℕ), (t : ℕ∞) ≤ T →
      ∫⁻ ω, ‖R.at ω t‖ₑ ∂(law M c) ≤ ENNReal.ofReal CR ∧
      ∫⁻ ω, ‖R.at ω t‖ₑ ^ 2 ∂(law M c) ≤ ENNReal.ofReal CR := by
  obtain ⟨CY, hCY⟩ := henv.2.2.2.2.2
  have hB2 : (0 : ℝ) ≤ 1 + max CY 0 := by linarith [le_max_right CY 0]
  refine ⟨2 + max CY 0, by linarith [le_max_right CY 0], fun R t ht => ?_⟩
  have hsq : ∫⁻ ω, ‖R.at ω t‖ₑ ^ 2 ∂(law M c) ≤ ENNReal.ofReal (1 + max CY 0) := by
    cases R
    · exact (hCY t ht).trans (ENNReal.ofReal_le_ofReal (by linarith [le_max_left CY 0]))
    · calc ∫⁻ ω, ‖Resp.at .A ω t‖ₑ ^ 2 ∂(law M c) ≤ ∫⁻ _ω, 1 ∂(law M c) :=
            lintegral_mono fun ω => by
              have := enorm_At_le ω t
              calc ‖Resp.at .A ω t‖ₑ ^ 2 ≤ 1 ^ 2 := by gcongr; exact this
                _ = 1 := one_pow 2
        _ = 1 := by simp
        _ ≤ _ := by
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith [le_max_right CY 0])
  constructor
  · calc ∫⁻ ω, ‖R.at ω t‖ₑ ∂(law M c) ≤ ∫⁻ ω, (1 + ‖R.at ω t‖ₑ ^ 2) ∂(law M c) :=
          lintegral_mono fun ω => enorm_le_one_add_sq _
      _ = 1 + ∫⁻ ω, ‖R.at ω t‖ₑ ^ 2 ∂(law M c) := by
          rw [lintegral_add_left measurable_const]; simp
      _ ≤ 1 + ENNReal.ofReal (1 + max CY 0) := by gcongr
      _ = ENNReal.ofReal (2 + max CY 0) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hB2]; ring_nf
  · exact hsq.trans (ENNReal.ofReal_le_ofReal (by linarith))
lemma lintegral_absRet_le {BA CR : ℝ}
    (hBA : ∀ t : ℕ, ∑' j : ℕ, (if ((t + j : ℕ) : ℕ∞) ≤ T then ENNReal.ofReal (γ ^ j) else 0) ≤
      ENNReal.ofReal BA)
    (hCR : ∀ (R : Resp) (t : ℕ), (t : ℕ∞) ≤ T → ∫⁻ ω, ‖R.at ω t‖ₑ ∂(law M c) ≤ ENNReal.ofReal CR)
    (R : Resp) (t : ℕ) :
    ∫⁻ ω, absRetFrom T γ R t ω ∂(law M c) ≤ ENNReal.ofReal BA * ENNReal.ofReal CR := by
  unfold absRetFrom
  rw [lintegral_tsum (fun j => by
    split_ifs
    · exact (measurable_const.mul (measurable_Rat R _).enorm).aemeasurable
    · exact aemeasurable_const)]
  calc ∑' j, ∫⁻ ω, (if ((t + j : ℕ) : ℕ∞) ≤ T then
          ENNReal.ofReal (γ ^ j) * ‖R.at ω (t + j)‖ₑ else 0) ∂(law M c)
      ≤ ∑' j, (if ((t + j : ℕ) : ℕ∞) ≤ T then ENNReal.ofReal (γ ^ j) else 0) * ENNReal.ofReal CR := by
        refine ENNReal.tsum_le_tsum fun j => ?_
        split_ifs with hj
        · rw [lintegral_const_mul _ (measurable_Rat R _).enorm]
          gcongr
          exact hCR R _ (le_trans (by exact_mod_cast le_refl _) hj)
        · simp
    _ = (∑' j, (if ((t + j : ℕ) : ℕ∞) ≤ T then ENNReal.ofReal (γ ^ j) else 0)) * ENNReal.ofReal CR :=
        ENNReal.tsum_mul_right
    _ ≤ _ := by gcongr; exact hBA t
end Env
section Integ
variable {M : Model} {T : ℕ∞} {γ c : ℝ}
lemma integrable_of_lintegral_enorm {F : (ℕ → Obs) → ℝ} (hF : Measurable F) {B : ℝ≥0∞}
    (hB : ∫⁻ ω, ‖F ω‖ₑ ∂(law M c) ≤ B) (hBt : B < ⊤) : Integrable F (law M c) :=
  ⟨hF.aestronglyMeasurable, lt_of_le_of_lt hB hBt⟩
lemma integrable_retFrom' (hγ : 0 ≤ γ) {BA CR : ℝ}
    (hBA : ∀ t : ℕ, ∑' j : ℕ, (if ((t + j : ℕ) : ℕ∞) ≤ T then ENNReal.ofReal (γ ^ j) else 0) ≤
      ENNReal.ofReal BA)
    (hCR : ∀ (R : Resp) (t : ℕ), (t : ℕ∞) ≤ T → ∫⁻ ω, ‖R.at ω t‖ₑ ∂(law M c) ≤ ENNReal.ofReal CR)
    (R : Resp) (t : ℕ) : Integrable (retFrom T γ R t) (law M c) :=
  integrable_of_lintegral_enorm (measurable_retFrom T γ R t)
    ((lintegral_mono fun ω => enorm_retFrom_le hγ R t ω).trans (lintegral_absRet_le hBA hCR R t))
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
lemma integrable_Rat' {CR : ℝ}
    (hCR : ∀ (R : Resp) (t : ℕ), (t : ℕ∞) ≤ T → ∫⁻ ω, ‖R.at ω t‖ₑ ∂(law M c) ≤ ENNReal.ofReal CR)
    (R : Resp) (t : ℕ) (ht : (t : ℕ∞) ≤ T) : Integrable (fun ω => R.at ω t) (law M c) :=
  integrable_of_lintegral_enorm (measurable_Rat R t) (hCR R t ht) ENNReal.ofReal_lt_top
lemma integrable_Gam' {CR : ℝ}
    (hCR : ∀ (R : Resp) (t : ℕ), (t : ℕ∞) ≤ T → ∫⁻ ω, ‖R.at ω t‖ₑ ∂(law M c) ≤ ENNReal.ofReal CR)
    (k : ℕ) (hk : (k : ℕ∞) ≤ T) (R : Resp) (t : ℕ) (ht : (t : ℕ∞) ≤ T) :
    Integrable (fun ω => Gam γ k R ω t) (law M c) := by
  unfold Gam
  refine integrable_finsetSum _ fun s hs => (integrable_Rat' hCR R (t + s) ?_).const_mul _
  rw [Finset.mem_range] at hs
  rcases le_total t k with h | h
  · exact le_trans (by exact_mod_cast (by omega : t + s ≤ k)) hk
  · have : s = 0 := by omega
    subst this; simpa using ht
lemma Gam_eq_retFrom (k : ℕ) (R : Resp) (ω : ℕ → Obs) (t : ℕ) (ht : t ≤ k) :
    Gam γ k R ω t = retFrom (k : ℕ∞) γ R t ω := by
  unfold Gam retFrom
  rw [tsum_eq_sum (s := Finset.range (k - t + 1))]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [if_pos (by exact_mod_cast (by omega : t + j ≤ k))]
  · intro j hj
    rw [Finset.mem_range, not_lt] at hj
    rw [if_neg]
    intro h
    have : t + j ≤ k := by exact_mod_cast h
    omega
lemma enorm_Q_le (t : ℕ) (T' : ℕ∞) (R : Resp) (s : PHist t) (z : EReal) (a : Bool) :
    ‖Q M T' γ c R t s z a‖ₑ ≤ 1 + m2 M T' γ c R t s z a := by
  unfold Q m2
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  calc ∫⁻ ω, ‖retFrom T' γ R t ω‖ₑ ∂(forcedLaw M c t s z a)
      ≤ ∫⁻ ω, (1 + ENNReal.ofReal (retFrom T' γ R t ω ^ 2)) ∂(forcedLaw M c t s z a) := by
        refine lintegral_mono fun ω => (enorm_le_one_add_sq _).trans ?_
        rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    _ = 1 + ∫⁻ ω, ENNReal.ofReal (retFrom T' γ R t ω ^ 2) ∂(forcedLaw M c t s z a) := by
        rw [lintegral_add_left measurable_const]; simp
lemma abs_Q_le_of_m2 (t : ℕ) (T' : ℕ∞) (R : Resp) (s : PHist t) (z : EReal) (a : Bool) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : m2 M T' γ c R t s z a ≤ ENNReal.ofReal B) :
    |Q M T' γ c R t s z a| ≤ 1 + B := by
  have h := (enorm_Q_le (M := M) (γ := γ) (c := c) t T' R s z a).trans (add_le_add_right hB 1)
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hB0,
    ENNReal.ofReal_le_ofReal_iff (by linarith)] at h
  exact h
lemma abs_Q_A_le (hγ : 0 ≤ γ) {BA : ℝ} (hBA0 : 0 ≤ BA)
    (hBA : ∀ t : ℕ, ∑' j : ℕ, (if ((t + j : ℕ) : ℕ∞) ≤ T then ENNReal.ofReal (γ ^ j) else 0) ≤
      ENNReal.ofReal BA) (t : ℕ) (s : PHist t) (z : EReal) (a : Bool) :
    |Q M T γ c .A t s z a| ≤ BA := by
  have h : ‖Q M T γ c .A t s z a‖ₑ ≤ ENNReal.ofReal BA := by
    unfold Q
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    calc ∫⁻ ω, ‖retFrom T γ .A t ω‖ₑ ∂(forcedLaw M c t s z a)
        ≤ ∫⁻ _ω, ENNReal.ofReal BA ∂(forcedLaw M c t s z a) :=
          lintegral_mono fun ω => (enorm_retFrom_le hγ _ t ω).trans (absRetFrom_A_le hBA t ω)
      _ = ENNReal.ofReal BA := by simp
  rwa [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hBA0] at h
end Integ
section Env2
variable {M : Model} {T : ℕ∞} {γ c : ℝ} {f : (t : ℕ) → PHist t → ℝ → ℝ} {K : ℝ → ℝ} {η : ℝ}
  {Bf Bm2 : (t : ℕ) → PHist t → ℝ}
lemma env_tsum_lt_top (henv : Assumption5Env M T γ c f K η Bf Bm2) (hγ : 0 ≤ γ) :
    ∑' t : ℕ, (if (t : ℕ∞) ≤ T then ENNReal.ofReal (γ ^ t) *
      ∫⁻ ω, ENNReal.ofReal (Bm2 t (St ω t) * Bf t (St ω t)) ∂(law M c) else 0) < ⊤ := by
  have h := henv.2.2.2.2.1
  have hm : ∀ t : ℕ, AEMeasurable (fun ω => if (t : ℕ∞) ≤ T then
      ENNReal.ofReal (γ ^ t * Bm2 t (St ω t) * Bf t (St ω t)) else 0) (law M c) := by
    intro t
    split_ifs with ht
    · obtain ⟨hBf, hBm2, -⟩ := henv.2.2.2.1 t ht
      exact (ENNReal.measurable_ofReal.comp ((measurable_const.mul (hBm2.comp (measurable_St t))).mul
        (hBf.comp (measurable_St t)))).aemeasurable
    · exact aemeasurable_const
  rw [lintegral_tsum hm] at h
  refine lt_of_le_of_lt (le_of_eq ?_) h
  congr 1; funext t
  split_ifs with ht
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1; funext ω
    rw [← ENNReal.ofReal_mul (pow_nonneg hγ t), mul_assoc]
  · simp
lemma lintegral_env_lt_top (henv : Assumption5Env M T γ c f K η Bf Bm2) (hγ : 0 < γ) (t : ℕ)
    (ht : (t : ℕ∞) ≤ T) :
    ∫⁻ ω, ENNReal.ofReal (Bm2 t (St ω t) * Bf t (St ω t)) ∂(law M c) < ⊤ := by
  have h := lt_of_le_of_lt (ENNReal.le_tsum t) (env_tsum_lt_top henv hγ.le)
  rw [if_pos ht] at h
  rcases ENNReal.mul_lt_top_iff.1 h with h' | h' | h'
  · exact h'.2
  · exact absurd h' (by simp [pow_pos hγ t])
  · rw [h']; exact ENNReal.zero_lt_top
lemma env_ae (henv : Assumption5Env M T γ c f K η Bf Bm2) (t : ℕ) (ht : (t : ℕ∞) ≤ T) :
    ∀ᵐ ω ∂(law M c), 1 ≤ Bm2 t (St ω t) ∧ 1 ≤ Bf t (St ω t) ∧
      ∀ z : ℝ, |z - c| ≤ η → f t (St ω t) z ≤ Bf t (St ω t) ∧
        ∀ a : Bool, m2 M T γ c .Y t (St ω t) (z : EReal) a ≤ ENNReal.ofReal (Bm2 t (St ω t)) := by
  have hη := henv.2.2.1
  filter_upwards [(henv.2.2.2.1 t ht).2.2] with ω hω
  refine ⟨hω.1, ?_, fun z hz => ⟨(le_max_left _ _).trans (hω.2 z hz).1, (hω.2 z hz).2⟩⟩
  exact (le_max_right _ _).trans (hω.2 c (by simp [hη.le])).1
lemma integrable_env (henv : Assumption5Env M T γ c f K η Bf Bm2) (hγ : 0 < γ) (t : ℕ)
    (ht : (t : ℕ∞) ≤ T) :
    Integrable (fun ω => Bm2 t (St ω t) * Bf t (St ω t)) (law M c) := by
  obtain ⟨hBf, hBm2, -⟩ := henv.2.2.2.1 t ht
  refine ⟨((hBm2.comp (measurable_St t)).mul (hBf.comp (measurable_St t))).aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt (le_of_eq (lintegral_congr_ae ?_)) (lintegral_env_lt_top henv hγ t ht)
  filter_upwards [env_ae henv t ht] with ω hω
  rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (by nlinarith [hω.1, hω.2.1])]
lemma aemeas_f (hA3 : Assumption3 M T γ c f) (t : ℕ) (ht : (t : ℕ∞) ≤ T) :
    AEMeasurable (fun ω => f t (St ω t) c) (law M c) := by
  have hS : ∀ k : ℕ, MeasurableSet ((fun x : ℝ => (x : EReal)) ''
      Set.Ioc c (c + 1 / ((k : ℝ) + 1))) :=
    fun k => EReal.measurableEmbedding_coe.measurableSet_image.2 measurableSet_Ioc
  refine aemeasurable_of_tendsto_metrizable_ae atTop
    (f := fun (k : ℕ) ω => ((k : ℝ) + 1) * (M.kZ t (St ω t) ((fun x : ℝ => (x : EReal)) ''
      Set.Ioc c (c + 1 / ((k : ℝ) + 1)))).toReal) (fun k => ?_) ?_
  · exact (measurable_const.mul (ENNReal.measurable_toReal.comp
      (((M.kZ t).measurable_coe (hS k)).comp (measurable_St t)))).aemeasurable
  · filter_upwards [hA3.2.1 t ht] with ω hω
    have := isFiniteMeasure_comap (M.kZ t (St ω t))
    have := density_limit c ((M.kZ t (St ω t)).comap Real.toEReal)
      ((hA3.1 t ht (St ω t)).1 c) (sand_of_density c _ _ (hA3.1 t ht (St ω t)).2 hω)
    simpa [EReal.measurableEmbedding_coe.comap_apply] using this
lemma measurable_sideInd (side : Bool) : Measurable (sideInd side c) := by
  cases side
  · exact measurable_const.sub (measurable_indGe c)
  · exact measurable_indGe c
lemma inner_transfer (t : ℕ) (s : PHist t) (G : EReal → ℝ) (Kf : ℝ → ℝ) (hn : ℝ) (side : Bool)
    (j : ℕ) :
    ∫ z, Kh Kf hn c z * sideInd side c z * ((z.toReal - c) / hn) ^ j * G z ∂(M.kZ t s) =
      ∫ x : ℝ, Kh Kf hn c (x : EReal) * sideInd side c (x : EReal) * ((x - c) / hn) ^ j * G x
        ∂((M.kZ t s).comap Real.toEReal) := by
  rw [integral_EReal_eq (M.kZ t s) (M.noTop t s) _ (by simp [Kh_bot])]
  simp only [EReal.toReal_coe]
end Env2
section General
variable {M : Model} {T : ℕ∞} {γ c : ℝ} {f : (t : ℕ) → PHist t → ℝ → ℝ} {K : ℝ → ℝ} {η : ℝ}
  {Bf Bm2 : (t : ℕ) → PHist t → ℝ}
lemma loc_general {h : ℕ → ℝ}
    (hA3 : Assumption3 M T γ c f) (henv : Assumption5Env M T γ c f K η Bf Bm2)
    (hpos : ∀ n, 0 < h n) (hlim : Tendsto h atTop (𝓝 0)) (hγ : 0 < γ)
    (t : ℕ) (ht : (t : ℕ∞) ≤ T) (side : Bool) (j : ℕ)
    (Qf : PHist t → EReal → ℝ) (hQm : Measurable (fun p : PHist t × EReal => Qf p.1 p.2))
    {D : ℝ} (hD : 0 ≤ D)
    (hbound : ∀ᵐ ω ∂(law M c), ∀ x : ℝ, |x - c| ≤ η → |Qf (St ω t) x| ≤ D * Bm2 t (St ω t))
    (hcont : ∀ᵐ ω ∂(law M c), ContinuousAt (fun x : ℝ => Qf (St ω t) x) c) :
    Tendsto (fun n => ∫ ω, ∫ z, Kh K (h n) c z * sideInd side c z * ((z.toReal - c) / h n) ^ j *
        Qf (St ω t) z ∂(M.kZ t (St ω t)) ∂(law M c)) atTop
      (𝓝 (sideSign side j * kappa K j * ∫ ω, f t (St ω t) c * Qf (St ω t) c ∂(law M c))) := by
  have hK := henv.1
  have hη := henv.2.2.1
  rw [← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun ω => D * (Bm2 t (St ω t) * Bf t (St ω t)) * kappa K j) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun n => ?_
    have hm : Measurable (fun p : PHist t × EReal => Kh K (h n) c p.2 * sideInd side c p.2 *
        ((p.2.toReal - c) / h n) ^ j * Qf p.1 p.2) :=
      ((((measurable_Kh c hK.1.measurable (h n)).comp measurable_snd).mul
        ((measurable_sideInd (c := c) side).comp measurable_snd)).mul
        (((measurable_ereal_toReal.comp measurable_snd).sub measurable_const).div_const _ |>.pow_const j)).mul hQm
    exact ((hm.stronglyMeasurable.integral_kernel_prod_right' (κ := M.kZ t)).measurable.comp
      (measurable_St t)).aestronglyMeasurable
  · filter_upwards [(tendsto_order.1 hlim).2 η hη] with n hn
    filter_upwards [env_ae henv t ht, hbound] with ω hω hb
    rw [inner_transfer, Real.norm_eq_abs]
    have := isFiniteMeasure_comap (M.kZ t (St ω t))
    have h1 := abs_integral_w_le c ((M.kZ t (St ω t)).comap Real.toEReal) hK (hpos n) hn.le
      (by linarith [hω.2.1]) (by nlinarith [hω.1])
      (band_of_density c (M.kZ t (St ω t)) (f t (St ω t)) (hA3.1 t ht (St ω t)).2
        (fun x hx => (hω.2.2 x hx).1))
      (fun x => Qf (St ω t) x) (fun x hx => hb x (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)) side j
    calc _ ≤ D * Bm2 t (St ω t) * (Bf t (St ω t) * kappa K j) := h1
      _ = D * (Bm2 t (St ω t) * Bf t (St ω t)) * kappa K j := by ring
  · exact ((integrable_env henv hγ t ht).const_mul D).mul_const _
  · filter_upwards [hA3.2.1 t ht, hcont] with ω hfc hQc
    simp_rw [inner_transfer]
    have := isFiniteMeasure_comap (M.kZ t (St ω t))
    have := tendsto_local c ((M.kZ t (St ω t)).comap Real.toEReal) hK
      ((hA3.1 t ht (St ω t)).1 c) (sand_of_density c _ _ (hA3.1 t ht (St ω t)).2 hfc)
      (fun x => Qf (St ω t) x) (hQm.comp (measurable_const.prodMk measurable_coe_real_ereal)) hQc h hpos hlim side j
    convert this using 2
end General
section Weights
variable {c : ℝ}
lemma G_bound {K : ℝ → ℝ} (hK : KernelOK K) {C : ℝ} (hC : ∀ u, K u ≤ C) {h : ℝ} (hh : 0 < h)
    (side : Bool) (j : ℕ) (z : EReal) :
    |Kh K h c z * sideInd side c z * ((z.toReal - c) / h) ^ j| ≤ C / h := by
  have hC0 : 0 ≤ C := (hK.2.1 0).trans (hC 0)
  by_cases hz : z = ⊥
  · subst hz; rw [Kh_bot]; simp; positivity
  by_cases hu : 1 < |z.toReal - c| / h
  · have : Kh K h c z = 0 := by
      rw [show Kh K h c z = K (|z.toReal - c| / h) / h by simp [Kh, kw, hz],
        hK.2.2.1 _ (by rwa [abs_of_nonneg (by positivity)]), zero_div]
    rw [this]; simp; positivity
  rw [not_lt] at hu
  have hKz : Kh K h c z = K (|z.toReal - c| / h) / h := by simp [Kh, kw, hz]
  have hsi : |sideInd side c z| ≤ 1 := by
    unfold sideInd indGe; split_ifs <;> simp
  have hU : |((z.toReal - c) / h) ^ j| ≤ 1 := by
    rw [abs_pow]; refine pow_le_one₀ (abs_nonneg _) ?_
    rwa [abs_div, abs_of_pos hh]
  rw [abs_mul, abs_mul, hKz, abs_div, abs_of_pos hh, abs_of_nonneg (hK.2.1 _)]
  calc K (|z.toReal - c| / h) / h * |sideInd side c z| * |((z.toReal - c) / h) ^ j|
      ≤ C / h * 1 * 1 := by
        gcongr
        · exact hC _
      _ = C / h := by ring
lemma measurable_G {K : ℝ → ℝ} (hK : KernelOK K) (h : ℝ) (side : Bool) (j : ℕ) :
    Measurable (fun z : EReal => Kh K h c z * sideInd side c z * ((z.toReal - c) / h) ^ j) :=
  ((measurable_Kh c hK.1.measurable h).mul (measurable_sideInd side)).mul
    ((measurable_ereal_toReal.sub measurable_const).div_const _ |>.pow_const j)
end Weights
section Tail
variable {M : Model} {γ c : ℝ}
lemma enorm_Gam_sub_le (hγ : 0 ≤ γ) (k t : ℕ) (R : Resp) (ω : ℕ → Obs) :
    ‖Gam γ k R ω t - retFrom ⊤ γ R t ω‖ₑ ≤
      ∑' i : ℕ, ENNReal.ofReal (γ ^ (i + (k - t + 1))) * ‖R.at ω (t + (i + (k - t + 1)))‖ₑ := by
  set N := k - t + 1 with hN
  set F : ℕ → ℝ := fun j => γ ^ j * R.at ω (t + j) with hF
  have hret : retFrom ⊤ γ R t ω = ∑' j, F j := by unfold retFrom; simp [hF]
  have hGam : Gam γ k R ω t = ∑ j ∈ Finset.range N, F j := rfl
  have hterm : ∀ i, ‖F (i + N)‖ₑ = ENNReal.ofReal (γ ^ (i + N)) * ‖R.at ω (t + (i + N))‖ₑ := by
    intro i
    rw [hF]; simp only
    rw [enorm_mul, Real.enorm_eq_ofReal_abs (γ ^ (i + N)), abs_of_nonneg (pow_nonneg hγ _)]
  by_cases hs : Summable F
  · rw [hret, hGam, ← hs.sum_add_tsum_nat_add N]
    rw [show ∑ j ∈ Finset.range N, F j - (∑ j ∈ Finset.range N, F j + ∑' i, F (i + N)) =
      -∑' i, F (i + N) by ring, enorm_neg]
    refine enorm_tsum_le_tsum_enorm.trans (le_of_eq ?_)
    exact tsum_congr hterm
  · suffices h : ∑' i : ℕ, ENNReal.ofReal (γ ^ (i + N)) * ‖R.at ω (t + (i + N))‖ₑ = ⊤ by
      rw [h]; exact le_top
    by_contra hne
    apply hs
    refine Summable.of_nnnorm (ENNReal.tsum_coe_ne_top_iff_summable.1 ?_)
    have h1 := (ENNReal.summable (f := fun i => ‖F (i + N)‖ₑ)).sum_add_tsum_nat_add'
      (f := fun j => ‖F j‖ₑ)
    change ∑' j, ‖F j‖ₑ ≠ ⊤
    rw [← h1]
    refine ENNReal.add_ne_top.2 ⟨ENNReal.sum_ne_top.2 fun j _ => enorm_ne_top, ?_⟩
    rwa [tsum_congr hterm]
lemma lintegral_tail_le (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {CR : ℝ}
    (hCR : ∀ (R : Resp) (t : ℕ), ∫⁻ ω, ‖R.at ω t‖ₑ ∂(law M c) ≤ ENNReal.ofReal CR)
    (N t : ℕ) (R : Resp) :
    ∫⁻ ω, ∑' i : ℕ, ENNReal.ofReal (γ ^ (i + N)) * ‖R.at ω (t + (i + N))‖ₑ ∂(law M c) ≤
      ENNReal.ofReal (γ ^ N * (1 - γ)⁻¹) * ENNReal.ofReal CR := by
  rw [lintegral_tsum (f := fun i ω => ENNReal.ofReal (γ ^ (i + N)) * ‖R.at ω (t + (i + N))‖ₑ)
    (fun i => (measurable_const.mul (measurable_Rat R _).enorm).aemeasurable)]
  calc ∑' i, ∫⁻ ω, ENNReal.ofReal (γ ^ (i + N)) * ‖R.at ω (t + (i + N))‖ₑ ∂(law M c)
      ≤ ∑' i, ENNReal.ofReal (γ ^ (i + N)) * ENNReal.ofReal CR := by
        refine ENNReal.tsum_le_tsum fun i => ?_
        rw [lintegral_const_mul _ (measurable_Rat R _).enorm]
        gcongr; exact hCR R _
    _ = (∑' i, ENNReal.ofReal (γ ^ (i + N))) * ENNReal.ofReal CR := ENNReal.tsum_mul_right
    _ = ENNReal.ofReal (γ ^ N * (1 - γ)⁻¹) * ENNReal.ofReal CR := by
        congr 1
        have hsum : Summable (fun i : ℕ => γ ^ (i + N)) := by
          simp_rw [pow_add]
          exact (summable_geometric_of_lt_one hγ0 hγ1).mul_right _
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => pow_nonneg hγ0 _) hsum]
        congr 1
        simp_rw [pow_add]
        rw [tsum_mul_right, tsum_geometric_of_lt_one hγ0 hγ1, mul_comm]
end Tail
section Rates
variable {γ : ℝ}
lemma rate1 {h : ℕ → ℝ} {Tn : ℕ → ℕ} (hpos : ∀ n, 0 < h n) (hlim : Tendsto h atTop (𝓝 0))
    (hrate : ∃ ε : ℕ, ε > 0 ∧ ∀ᶠ n in atTop, γ ^ Tn n ≤ h n ^ (1 + ε)) (hγ : 0 ≤ γ) :
    Tendsto (fun n => γ ^ Tn n / h n) atTop (𝓝 0) := by
  obtain ⟨ε, hε, hev⟩ := hrate
  have h2 : Tendsto (fun n => h n ^ ε) atTop (𝓝 0) := by
    have := hlim.pow ε
    rwa [zero_pow hε.ne'] at this
  refine squeeze_zero' (Eventually.of_forall fun n => div_nonneg (pow_nonneg hγ _) (hpos n).le) ?_ h2
  filter_upwards [hev] with n hn
  rw [div_le_iff₀ (hpos n)]
  calc γ ^ Tn n ≤ h n ^ (1 + ε) := hn
    _ = h n ^ ε * h n := by rw [pow_add, pow_one, mul_comm]
end Rates
section Bounds
variable {M : Model} {T : ℕ∞} {γ c : ℝ} {f : (t : ℕ) → PHist t → ℝ → ℝ} {K : ℝ → ℝ} {η : ℝ}
  {Bf Bm2 : (t : ℕ) → PHist t → ℝ}
lemma Kh_nonneg (hK : KernelOK K) {hn : ℝ} (hh : 0 < hn) (z : EReal) : 0 ≤ Kh K hn c z := by
  unfold Kh kw; split_ifs
  · simp
  · exact div_nonneg (hK.2.1 _) hh.le
lemma Kh_le_ind (hK : KernelOK K) {C : ℝ} (hC : ∀ u, K u ≤ C) {hn : ℝ} (hh : 0 < hn) (x : ℝ) :
    Kh K hn c (x : EReal) ≤ (Set.Icc (c - hn) (c + hn)).indicator (fun _ => C / hn) x := by
  rw [Kh_coe]
  by_cases hx : x ∈ Set.Icc (c - hn) (c + hn)
  · rw [Set.indicator_of_mem hx]; exact div_le_div_of_nonneg_right (hC _) hh.le
  · rw [Set.indicator_of_notMem hx, hK.2.2.1, zero_div]
    rw [abs_div, abs_abs, abs_of_pos hh, lt_div_iff₀ hh, one_mul]
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hx | hx
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
lemma Kh_le (hK : KernelOK K) {C : ℝ} (hC : ∀ u, K u ≤ C) {hn : ℝ} (hh : 0 < hn) (z : EReal) :
    Kh K hn c z ≤ C / hn := by
  have hC0 : 0 ≤ C := (hK.2.1 0).trans (hC 0)
  unfold Kh kw; split_ifs
  · simp; positivity
  · exact div_le_div_of_nonneg_right (hC _) hh.le
lemma lint_KhX_le (hA3 : Assumption3 M T γ c f) (henv : Assumption5Env M T γ c f K η Bf Bm2)
    (t : ℕ) (ht : (t : ℕ∞) ≤ T) {C : ℝ} (hC : ∀ u, K u ≤ C) {hn : ℝ} (hh : 0 < hn) (hhη : hn ≤ η)
    (X : (ℕ → Obs) → ℝ≥0∞) (hX : Measurable X) (W : PHist t → ℝ)
    (hW0 : ∀ᵐ ω ∂(law M c), 0 ≤ W (St ω t))
    (hV : ∀ᵐ ω ∂(law M c), ∀ x : ℝ, |x - c| ≤ η →
      ∫⁻ ω', X ω' ∂(forcedLaw M c t (St ω t) x (thr c x)) ≤ ENNReal.ofReal (W (St ω t))) :
    ∫⁻ ω, ENNReal.ofReal (Kh K hn c (Zt ω t)) * X ω ∂(law M c) ≤
      ENNReal.ofReal (2 * C) * ∫⁻ ω, ENNReal.ofReal (W (St ω t) * Bf t (St ω t)) ∂(law M c) := by
  have hK := henv.1
  have hC0 : 0 ≤ C := (hK.2.1 0).trans (hC 0)
  rw [lintegral_law_prod M c t (fun _ z => ENNReal.ofReal (Kh K hn c z)) X
    (ENNReal.measurable_ofReal.comp ((measurable_Kh c hK.1.measurable hn).comp measurable_snd)) hX]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [env_ae henv t ht, hV, hW0] with ω hω hVω hWω
  rw [lintegral_EReal_eq (M.kZ t (St ω t)) (M.noTop t _) _ (by simp [Kh_bot])]
  have := isFiniteMeasure_comap (M.kZ t (St ω t))
  have hband := band_of_density c (M.kZ t (St ω t)) (f t (St ω t)) (hA3.1 t ht (St ω t)).2
    (fun x hx => (hω.2.2 x hx).1)
  calc ∫⁻ x : ℝ, ENNReal.ofReal (Kh K hn c (x : EReal)) *
          ∫⁻ ω', X ω' ∂(forcedLaw M c t (St ω t) (x : EReal) (thr c (x : EReal)))
          ∂((M.kZ t (St ω t)).comap Real.toEReal)
      ≤ ∫⁻ x : ℝ, (Set.Icc (c - hn) (c + hn)).indicator
          (fun _ => ENNReal.ofReal (C / hn) * ENNReal.ofReal (W (St ω t))) x
          ∂((M.kZ t (St ω t)).comap Real.toEReal) := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ Set.Icc (c - hn) (c + hn)
        · rw [Set.indicator_of_mem hx]
          gcongr
          · exact Kh_le hK hC hh _
          · exact hVω x (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
        · rw [Set.indicator_of_notMem hx]
          have h1 := Kh_le_ind (c := c) hK hC hh x
          rw [Set.indicator_of_notMem hx] at h1
          rw [ENNReal.ofReal_of_nonpos h1, zero_mul]
    _ = ENNReal.ofReal (C / hn) * ENNReal.ofReal (W (St ω t)) *
          ((M.kZ t (St ω t)).comap Real.toEReal) (Set.Icc (c - hn) (c + hn)) :=
        lintegral_indicator_const measurableSet_Icc _
    _ ≤ ENNReal.ofReal (C / hn) * ENNReal.ofReal (W (St ω t)) *
          (ENNReal.ofReal (Bf t (St ω t)) * volume (Set.Icc (c - hn) (c + hn))) := by
        gcongr
        exact hband _ measurableSet_Icc (Set.Icc_subset_Icc (by linarith) (by linarith))
    _ = ENNReal.ofReal (2 * C) * ENNReal.ofReal (W (St ω t) * Bf t (St ω t)) := by
        have hB : 0 ≤ Bf t (St ω t) := by linarith [hω.2.1]
        rw [Real.volume_Icc, ← ENNReal.ofReal_mul (div_nonneg hC0 hh.le),
          ← ENNReal.ofReal_mul hB, ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg hC0 hh.le) hWω),
          ← ENNReal.ofReal_mul (by linarith)]
        congr 1
        field_simp
        ring
end Bounds
section Misc
lemma two_mul_le_sq_add_sq (x y : ℝ≥0∞) : 2 * (x * y) ≤ x ^ 2 + y ^ 2 := by
  rcases eq_or_ne x ⊤ with rfl | hx
  · simp
  rcases eq_or_ne y ⊤ with rfl | hy
  · simp
  lift x to NNReal using hx
  lift y to NNReal using hy
  have : (2 : NNReal) * (x * y) ≤ x ^ 2 + y ^ 2 := by
    rw [← NNReal.coe_le_coe]; push_cast; nlinarith [sq_nonneg ((x : ℝ) - y)]
  exact_mod_cast this
lemma ennreal_cs (a x : ℕ → ℝ≥0∞) :
    (∑' i, a i * x i) ^ 2 ≤ (∑' i, a i) * ∑' i, a i * x i ^ 2 := by
  have e1 : 2 * (∑' i, a i * x i) ^ 2 = ∑' i, ∑' j, (a i * a j) * (2 * (x i * x j)) := by
    calc 2 * (∑' i, a i * x i) ^ 2 = 2 * ∑' i, a i * x i * ∑' j, a j * x j := by
          rw [sq, ENNReal.tsum_mul_right]
      _ = 2 * ∑' i, ∑' j, a i * x i * (a j * x j) := by
          congr 1; congr 1; funext i; rw [ENNReal.tsum_mul_left]
      _ = ∑' i, ∑' j, 2 * (a i * x i * (a j * x j)) := by
          rw [← ENNReal.tsum_mul_left]; congr 1; funext i; rw [← ENNReal.tsum_mul_left]
      _ = _ := by congr 1; funext i; congr 1; funext j; ring
  have e2 : (∑' i, a i) * ∑' i, a i * x i ^ 2 = ∑' i, ∑' j, (a i * a j) * x j ^ 2 := by
    rw [← ENNReal.tsum_mul_right]
    congr 1; funext i
    rw [← ENNReal.tsum_mul_left]
    congr 1; funext j; ring
  have e3 : (∑' i, a i) * ∑' i, a i * x i ^ 2 = ∑' i, ∑' j, (a i * a j) * x i ^ 2 := by
    rw [mul_comm, ← ENNReal.tsum_mul_right]
    congr 1; funext i
    rw [← ENNReal.tsum_mul_left]
    congr 1; funext j; ring
  have key : 2 * (∑' i, a i * x i) ^ 2 ≤ 2 * ((∑' i, a i) * ∑' i, a i * x i ^ 2) := by
    rw [e1, two_mul ((∑' i, a i) * _)]
    nth_rewrite 1 [e3]
    rw [e2, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun i => ?_
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun j => ?_
    rw [← mul_add]
    gcongr
    exact two_mul_le_sq_add_sq _ _
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 key
lemma tsum_geo_tail {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (N : ℕ) :
    ∑' i : ℕ, ENNReal.ofReal (γ ^ (i + N)) = ENNReal.ofReal (γ ^ N * (1 - γ)⁻¹) := by
  have hsum : Summable (fun i : ℕ => γ ^ (i + N)) := by
    simp_rw [pow_add]
    exact (summable_geometric_of_lt_one hγ0 hγ1).mul_right _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => pow_nonneg hγ0 _) hsum]
  congr 1
  simp_rw [pow_add]
  rw [tsum_mul_right, tsum_geometric_of_lt_one hγ0 hγ1, mul_comm]
lemma sum_Ioc_le_tail (g : ℕ → ℝ) (hg0 : ∀ t, 0 ≤ g t) (hs : Summable g) (t0 m : ℕ) :
    ∑ t ∈ Finset.Ioc t0 m, g t ≤ ∑' t, g t - ∑ t ∈ Finset.range (t0 + 1), g t := by
  have hdisj : Disjoint (Finset.range (t0 + 1)) (Finset.Ioc t0 m) :=
    Finset.disjoint_left.2 fun a h1 h2 => by
      rw [Finset.mem_range] at h1; rw [Finset.mem_Ioc] at h2; omega
  have := hs.sum_le_tsum (Finset.range (t0 + 1) ∪ Finset.Ioc t0 m) (fun t _ => hg0 t)
  rw [Finset.sum_union hdisj] at this
  linarith
lemma rate2 {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {h : ℕ → ℝ} {Tn : ℕ → ℕ} (hpos : ∀ n, 0 < h n)
    (hlim : Tendsto h atTop (𝓝 0)) (hTn : Tendsto Tn atTop atTop)
    (hrate : ∃ ε : ℕ, ε > 0 ∧ ∀ᶠ n in atTop, γ ^ Tn n ≤ h n ^ (1 + ε)) :
    Tendsto (fun n => ((Tn n : ℝ) + 1) * γ ^ Tn n / h n) atTop (𝓝 0) := by
  obtain ⟨ε, hε, hev⟩ := hrate
  set ρ := Real.sqrt γ with hρ
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ1 : ρ < 1 := by rw [hρ, Real.sqrt_lt' one_pos]; simpa using hγ1
  have hρsq : ρ ^ 2 = γ := Real.sq_sqrt hγ0.le
  have hlimit : Tendsto (fun m : ℕ => ((m : ℝ) + 1) * ρ ^ m) atTop (𝓝 0) := by
    have h1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 (r := ρ) (by rwa [abs_of_nonneg hρ0])
    have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1
    have := h1.add h2
    simp only [pow_one, add_zero] at this
    refine this.congr fun m => by ring
  refine squeeze_zero' ?_ ?_ (hlimit.comp hTn)
  · exact Eventually.of_forall fun n => div_nonneg (mul_nonneg (by positivity) (pow_nonneg hγ0.le _))
      (hpos n).le
  filter_upwards [hev, (tendsto_order.1 hlim).2 1 one_pos] with n hn hn1
  have hh := hpos n
  have hrho : ρ ^ Tn n ≤ h n := by
    have h1 : (ρ ^ Tn n) ^ 2 ≤ h n ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul, hρsq]
      refine hn.trans ?_
      exact pow_le_pow_of_le_one hh.le hn1.le (by omega)
    exact (pow_le_pow_iff_left₀ (pow_nonneg hρ0 _) hh.le two_ne_zero).1 h1
  simp only [Function.comp]
  rw [div_le_iff₀ hh]
  have hγT : γ ^ Tn n = ρ ^ Tn n * ρ ^ Tn n := by rw [← mul_pow, ← sq, hρsq]
  rw [hγT]
  have hm : (0 : ℝ) ≤ (Tn n : ℝ) + 1 := by positivity
  calc ((Tn n : ℝ) + 1) * (ρ ^ Tn n * ρ ^ Tn n) = ((Tn n : ℝ) + 1) * ρ ^ Tn n * ρ ^ Tn n := by ring
    _ ≤ ((Tn n : ℝ) + 1) * ρ ^ Tn n * h n :=
        mul_le_mul_of_nonneg_left hrho (mul_nonneg hm (pow_nonneg hρ0 _))
end Misc
section Pop
variable {M : Model} {T : ℕ∞} {γ c : ℝ} {f : (t : ℕ) → PHist t → ℝ → ℝ} {K : ℝ → ℝ} {η : ℝ}
  {Bf Bm2 : (t : ℕ) → PHist t → ℝ}
def envE (M : Model) (c : ℝ) (Bf Bm2 : (t : ℕ) → PHist t → ℝ) (t : ℕ) : ℝ :=
  ∫ ω, Bm2 t (St ω t) * Bf t (St ω t) ∂(law M c)
lemma envE_nonneg (henv : Assumption5Env M T γ c f K η Bf Bm2) (t : ℕ) (ht : (t : ℕ∞) ≤ T) :
    0 ≤ envE M c Bf Bm2 t :=
  integral_nonneg_of_ae (by
    filter_upwards [env_ae henv t ht] with ω hω
    simp only [Pi.zero_apply]; nlinarith [hω.1, hω.2.1])
lemma summable_envE (henv : Assumption5Env M T γ c f K η Bf Bm2) (hγ : 0 < γ) :
    Summable (fun t : ℕ => if (t : ℕ∞) ≤ T then γ ^ t * envE M c Bf Bm2 t else 0) := by
  have h := env_tsum_lt_top henv hγ.le
  refine (ENNReal.summable_toReal h.ne).congr fun t => ?_
  split_ifs with ht
  · have hI : envE M c Bf Bm2 t =
        (∫⁻ ω, ENNReal.ofReal (Bm2 t (St ω t) * Bf t (St ω t)) ∂(law M c)).toReal :=
      integral_eq_lintegral_of_nonneg_ae (by
        filter_upwards [env_ae henv t ht] with ω hω
        simp only [Pi.zero_apply]; nlinarith [hω.1, hω.2.1]) (integrable_env henv hγ t ht).1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hγ.le t), hI]
  · simp
lemma abs_Qf_le (hdisc : DiscountOK T γ) (hA3 : Assumption3 M T γ c f)
    (henv : Assumption5Env M T γ c f K η Bf Bm2) {BA : ℝ} (hBA0 : 0 ≤ BA)
    (hBA : ∀ t : ℕ, ∑' j : ℕ, (if ((t + j : ℕ) : ℕ∞) ≤ T then ENNReal.ofReal (γ ^ j) else 0) ≤
      ENNReal.ofReal BA) (t : ℕ) (ht : (t : ℕ∞) ≤ T) :
    ∀ᵐ ω ∂(law M c), ∀ (R : Resp) (a : Bool),
      |Q M T γ c R t (St ω t) (c : EReal) a * f t (St ω t) c| ≤
        (2 + BA) * (Bm2 t (St ω t) * Bf t (St ω t)) := by
  filter_upwards [env_ae henv t ht] with ω hω R a
  have hη : |c - c| ≤ η := by simp [henv.2.2.1.le]
  have hf0 : 0 ≤ f t (St ω t) c := (hA3.1 t ht (St ω t)).1 c
  have hfB := (hω.2.2 c hη).1
  have hQ : |Q M T γ c R t (St ω t) (c : EReal) a| ≤ (2 + BA) * Bm2 t (St ω t) := by
    cases R
    · have := abs_Q_le_of_m2 (M := M) (γ := γ) (c := c) t T .Y (St ω t) (c : EReal) a
          (by linarith [hω.1]) ((hω.2.2 c hη).2 a)
      nlinarith [hω.1]
    · have := abs_Q_A_le (M := M) (c := c) hdisc.1.le hBA0 hBA t (St ω t) (c : EReal) a
      nlinarith [hω.1]
  rw [abs_mul, abs_of_nonneg hf0]
  calc |Q M T γ c R t (St ω t) (c : EReal) a| * f t (St ω t) c
      ≤ (2 + BA) * Bm2 t (St ω t) * f t (St ω t) c := mul_le_mul_of_nonneg_right hQ hf0
    _ ≤ (2 + BA) * Bm2 t (St ω t) * Bf t (St ω t) :=
        mul_le_mul_of_nonneg_left hfB (by nlinarith [hω.1])
    _ = _ := by ring
lemma fc_le (hA3 : Assumption3 M T γ c f) (henv : Assumption5Env M T γ c f K η Bf Bm2) (t : ℕ)
    (ht : (t : ℕ∞) ≤ T) :
    ∀ᵐ ω ∂(law M c), 0 ≤ f t (St ω t) c ∧ f t (St ω t) c ≤ Bm2 t (St ω t) * Bf t (St ω t) := by
  filter_upwards [env_ae henv t ht] with ω hω
  have hη : |c - c| ≤ η := by simp [henv.2.2.1.le]
  have hfB := (hω.2.2 c hη).1
  refine ⟨(hA3.1 t ht (St ω t)).1 c, ?_⟩
  nlinarith [hω.1, hω.2.1]
lemma integrable_fc (hdisc : DiscountOK T γ) (hA3 : Assumption3 M T γ c f)
    (henv : Assumption5Env M T γ c f K η Bf Bm2) (t : ℕ) (ht : (t : ℕ∞) ≤ T) :
    Integrable (fun ω => f t (St ω t) c) (law M c) := by
  refine Integrable.mono' (integrable_env henv hdisc.1 t ht) (aemeas_f hA3 t ht).aestronglyMeasurable ?_
  filter_upwards [fc_le hA3 henv t ht] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg hω.1]; exact hω.2
lemma integrable_Qf (hdisc : DiscountOK T γ) (hA3 : Assumption3 M T γ c f)
    (henv : Assumption5Env M T γ c f K η Bf Bm2) {BA : ℝ} (hBA0 : 0 ≤ BA)
    (hBA : ∀ t : ℕ, ∑' j : ℕ, (if ((t + j : ℕ) : ℕ∞) ≤ T then ENNReal.ofReal (γ ^ j) else 0) ≤
      ENNReal.ofReal BA) (t : ℕ) (ht : (t : ℕ∞) ≤ T) (R : Resp) (a : Bool) :
    Integrable (fun ω => Q M T γ c R t (St ω t) (c : EReal) a * f t (St ω t) c) (law M c) := by
  refine Integrable.mono' ((integrable_env henv hdisc.1 t ht).const_mul (2 + BA)) ?_ ?_
  · refine AEMeasurable.aestronglyMeasurable (AEMeasurable.mul ?_ (aemeas_f hA3 t ht))
    have h1 := measurable_Q M c T γ R t
    have h2 : Measurable (fun ω : ℕ → Obs => ((St ω t, (c : EReal), a) : PHist t × EReal × Bool)) :=
      (measurable_St t).prodMk (measurable_const.prodMk measurable_const)
    exact (Measurable.comp (g := fun p : PHist t × EReal × Bool => Q M T γ c R t p.1 p.2.1 p.2.2)
      (f := fun ω : ℕ → Obs => ((St ω t, (c : EReal), a) : PHist t × EReal × Bool)) h1 h2).aemeasurable
  · filter_upwards [abs_Qf_le hdisc hA3 henv hBA0 hBA t ht] with ω hω
    rw [Real.norm_eq_abs]; exact hω R a
def gterm (M : Model) (T : ℕ∞) (γ c : ℝ) (f : (t : ℕ) → PHist t → ℝ → ℝ) (t : ℕ)
    (ω : ℕ → Obs) : ℝ :=
  if (t : ℕ∞) ≤ T then γ ^ t * (dQ M T γ c .A t (St ω t) * f t (St ω t) c) else 0
lemma envE_eq (henv : Assumption5Env M T γ c f K η Bf Bm2) (hγ : 0 < γ) (t : ℕ)
    (ht : (t : ℕ∞) ≤ T) : envE M c Bf Bm2 t =
      (∫⁻ ω, ENNReal.ofReal (Bm2 t (St ω t) * Bf t (St ω t)) ∂(law M c)).toReal :=
  integral_eq_lintegral_of_nonneg_ae (by
    filter_upwards [env_ae henv t ht] with ω hω
    simp only [Pi.zero_apply]; nlinarith [hω.1, hω.2.1]) (integrable_env henv hγ t ht).1
lemma lint_envE (henv : Assumption5Env M T γ c f K η Bf Bm2) (hγ : 0 < γ) (t : ℕ)
    (ht : (t : ℕ∞) ≤ T) : ∫⁻ ω, ENNReal.ofReal (Bm2 t (St ω t) * Bf t (St ω t)) ∂(law M c) =
      ENNReal.ofReal (envE M c Bf Bm2 t) := by
  rw [envE_eq henv hγ t ht, ENNReal.ofReal_toReal (lintegral_env_lt_top henv hγ t ht).ne]
lemma int_KhV (hK : KernelOK K) {hn : ℝ} (hh : 0 < hn) (t : ℕ) (V : (ℕ → Obs) → ℝ)
    (hV : Measurable V) (hV0 : ∀ ω, 0 ≤ V ω) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∫⁻ ω, ENNReal.ofReal (Kh K hn c (Zt ω t)) * ENNReal.ofReal (V ω) ∂(law M c) ≤
      ENNReal.ofReal B) :
    Integrable (fun ω => Kh K hn c (Zt ω t) * V ω) (law M c) ∧
      ∫ ω, Kh K hn c (Zt ω t) * V ω ∂(law M c) ≤ B := by
  have hm : Measurable (fun ω => Kh K hn c (Zt ω t) * V ω) :=
    ((measurable_Kh c hK.1.measurable hn).comp (measurable_Zt t)).mul hV
  have hnn : ∀ ω, 0 ≤ Kh K hn c (Zt ω t) * V ω := fun ω => mul_nonneg (Kh_nonneg hK hh _) (hV0 ω)
  have he : ∀ ω, ENNReal.ofReal (Kh K hn c (Zt ω t) * V ω) =
      ENNReal.ofReal (Kh K hn c (Zt ω t)) * ENNReal.ofReal (V ω) :=
    fun ω => ENNReal.ofReal_mul (Kh_nonneg hK hh _)
  have he' : ∀ ω, ‖Kh K hn c (Zt ω t) * V ω‖ₑ =
      ENNReal.ofReal (Kh K hn c (Zt ω t)) * ENNReal.ofReal (V ω) := fun ω => by
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hnn ω), he ω]
  refine ⟨⟨hm.aestronglyMeasurable, ?_⟩, ?_⟩
  · show (∫⁻ ω, ‖Kh K hn c (Zt ω t) * V ω‖ₑ ∂(law M c)) < ⊤
    rw [lintegral_congr he']
    exact lt_of_le_of_lt hB ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hm.aestronglyMeasurable,
      lintegral_congr he]
    exact ENNReal.toReal_le_of_le_ofReal hB0 hB
lemma int_Kh_le (hA3 : Assumption3 M T γ c f) (henv : Assumption5Env M T γ c f K η Bf Bm2)
    (hγ : 0 < γ) (t : ℕ) (ht : (t : ℕ∞) ≤ T) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ u, K u ≤ C)
    {hn : ℝ} (hh : 0 < hn) (hhη : hn ≤ η) :
    ∫ ω, Kh K hn c (Zt ω t) ∂(law M c) ≤ 2 * C * envE M c Bf Bm2 t := by
  have hK := henv.1
  have hX := lint_KhX_le hA3 henv t ht hC hh hhη (fun _ => 1) measurable_const (Bm2 t)
    (by filter_upwards [env_ae henv t ht] with ω hω; linarith [hω.1])
    (by
      filter_upwards [env_ae henv t ht] with ω hω x _
      simp only [lintegral_const, measure_univ, one_mul]
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hω.1)
  simp only [mul_one] at hX
  rw [lint_envE henv hγ t ht, ← ENNReal.ofReal_mul (by linarith)] at hX
  have h2 := (int_KhV (M := M) hK hh t (fun _ => 1) measurable_const (fun _ => zero_le_one)
    (B := 2 * C * envE M c Bf Bm2 t) (mul_nonneg (by linarith) (envE_nonneg henv t ht))
    (by simpa using hX)).2
  simpa using h2
lemma lint_enorm_ret_le (t : ℕ) (T' : ℕ∞) (R : Resp) (s : PHist t) (z : EReal) (a : Bool) :
    ∫⁻ ω, ‖retFrom T' γ R t ω‖ₑ ∂(forcedLaw M c t s z a) ≤ 1 + m2 M T' γ c R t s z a := by
  unfold m2
  calc ∫⁻ ω, ‖retFrom T' γ R t ω‖ₑ ∂(forcedLaw M c t s z a)
      ≤ ∫⁻ ω, (1 + ENNReal.ofReal (retFrom T' γ R t ω ^ 2)) ∂(forcedLaw M c t s z a) := by
        refine lintegral_mono fun ω => (enorm_le_one_add_sq _).trans ?_
        rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    _ = 1 + ∫⁻ ω, ENNReal.ofReal (retFrom T' γ R t ω ^ 2) ∂(forcedLaw M c t s z a) := by
        rw [lintegral_add_left measurable_const]; simp
lemma lint_ret1 (hdisc : DiscountOK T γ) (hA3 : Assumption3 M T γ c f)
    (henv : Assumption5Env M T γ c f K η Bf Bm2) {BA : ℝ} (hBA0 : 0 ≤ BA)
    (hBA : ∀ t : ℕ, ∑' j : ℕ, (if ((t + j : ℕ) : ℕ∞) ≤ T then ENNReal.ofReal (γ ^ j) else 0) ≤
      ENNReal.ofReal BA) (t : ℕ) (ht : (t : ℕ∞) ≤ T) {C : ℝ} (hC : ∀ u, K u ≤ C)
    {hn : ℝ} (hh : 0 < hn) (hhη : hn ≤ η) (R : Resp) :
    ∫⁻ ω, ENNReal.ofReal (Kh K hn c (Zt ω t)) * ‖retFrom T γ R t ω‖ₑ ∂(law M c) ≤
      ENNReal.ofReal (2 * C) * (ENNReal.ofReal (2 + BA) *
        ∫⁻ ω, ENNReal.ofReal (Bm2 t (St ω t) * Bf t (St ω t)) ∂(law M c)) := by
  refine (lint_KhX_le hA3 henv t ht hC hh hhη (fun ω => ‖retFrom T γ R t ω‖ₑ)
    (measurable_retFrom T γ R t).enorm (fun s => 1 + Bm2 t s + BA) ?_ ?_).trans ?_
  · filter_upwards [env_ae henv t ht] with ω hω; linarith [hω.1]
  · filter_upwards [env_ae henv t ht] with ω hω x hx
    cases R
    · calc _ ≤ 1 + m2 M T γ c .Y t (St ω t) x (thr c x) := lint_enorm_ret_le t T .Y _ _ _
        _ ≤ 1 + ENNReal.ofReal (Bm2 t (St ω t)) := by gcongr; exact (hω.2.2 x hx).2 _
        _ = ENNReal.ofReal (1 + Bm2 t (St ω t)) := by
            rw [ENNReal.ofReal_add zero_le_one (by linarith [hω.1]), ENNReal.ofReal_one]
        _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
    · calc _ ≤ ∫⁻ _ω', ENNReal.ofReal BA ∂(forcedLaw M c t (St ω t) x (thr c x)) :=
            lintegral_mono fun ω' => (enorm_retFrom_le hdisc.1.le _ t ω').trans
              (absRetFrom_A_le hBA t ω')
        _ = ENNReal.ofReal BA := by simp
        _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith [hω.1])
  · gcongr _ * ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [env_ae henv t ht] with ω hω
    rw [← ENNReal.ofReal_mul (by linarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 1 + Bm2 t (St ω t) + BA ≤ (2 + BA) * Bm2 t (St ω t) := by nlinarith [hω.1]
    have h2 : 0 ≤ Bf t (St ω t) := by linarith [hω.2.1]
    calc (1 + Bm2 t (St ω t) + BA) * Bf t (St ω t) ≤ (2 + BA) * Bm2 t (St ω t) * Bf t (St ω t) :=
          mul_le_mul_of_nonneg_right h1 h2
      _ = _ := by ring
lemma lint_ret2 (hdisc : DiscountOK T γ) (hA3 : Assumption3 M T γ c f)
    (henv : Assumption5Env M T γ c f K η Bf Bm2) {BA : ℝ} (hBA0 : 0 ≤ BA)
    (hBA : ∀ t : ℕ, ∑' j : ℕ, (if ((t + j : ℕ) : ℕ∞) ≤ T then ENNReal.ofReal (γ ^ j) else 0) ≤
      ENNReal.ofReal BA) (t : ℕ) (ht : (t : ℕ∞) ≤ T) {C : ℝ} (hC : ∀ u, K u ≤ C)
    {hn : ℝ} (hh : 0 < hn) (hhη : hn ≤ η) (R : Resp) :
    ∫⁻ ω, ENNReal.ofReal (Kh K hn c (Zt ω t)) * ENNReal.ofReal (retFrom T γ R t ω ^ 2) ∂(law M c) ≤
      ENNReal.ofReal (2 * C) * (ENNReal.ofReal (1 + BA ^ 2) *
        ∫⁻ ω, ENNReal.ofReal (Bm2 t (St ω t) * Bf t (St ω t)) ∂(law M c)) := by
  refine (lint_KhX_le hA3 henv t ht hC hh hhη (fun ω => ENNReal.ofReal (retFrom T γ R t ω ^ 2))
    (ENNReal.measurable_ofReal.comp ((measurable_retFrom T γ R t).pow_const 2))
    (fun s => Bm2 t s + BA ^ 2) ?_ ?_).trans ?_
  · filter_upwards [env_ae henv t ht] with ω hω; nlinarith [hω.1]
  · filter_upwards [env_ae henv t ht] with ω hω x hx
    cases R
    · exact ((hω.2.2 x hx).2 _).trans (ENNReal.ofReal_le_ofReal (by nlinarith))
    · calc _ ≤ ∫⁻ _ω', ENNReal.ofReal (BA ^ 2) ∂(forcedLaw M c t (St ω t) x (thr c x)) := by
            refine lintegral_mono fun ω' => ENNReal.ofReal_le_ofReal ?_
            have h1 := (enorm_retFrom_le hdisc.1.le Resp.A t ω').trans (absRetFrom_A_le hBA t ω')
            rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hBA0] at h1
            nlinarith [abs_nonneg (retFrom T γ .A t ω'), sq_abs (retFrom T γ .A t ω')]
        _ = ENNReal.ofReal (BA ^ 2) := by simp
        _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith [hω.1])
  · gcongr _ * ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [env_ae henv t ht] with ω hω
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : Bm2 t (St ω t) + BA ^ 2 ≤ (1 + BA ^ 2) * Bm2 t (St ω t) := by
      nlinarith [hω.1, sq_nonneg BA]
    have h2 : 0 ≤ Bf t (St ω t) := by linarith [hω.2.1]
    calc (Bm2 t (St ω t) + BA ^ 2) * Bf t (St ω t) ≤ (1 + BA ^ 2) * Bm2 t (St ω t) * Bf t (St ω t) :=
          mul_le_mul_of_nonneg_right h1 h2
      _ = _ := by ring
lemma lintegral_tail2_le (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {CR : ℝ}
    (hCR : ∀ (R : Resp) (t : ℕ), ∫⁻ ω, ‖R.at ω t‖ₑ ^ 2 ∂(law M c) ≤ ENNReal.ofReal CR)
    (N t : ℕ) (R : Resp) :
    ∫⁻ ω, ∑' i : ℕ, ENNReal.ofReal (γ ^ (i + N)) * ‖R.at ω (t + (i + N))‖ₑ ^ 2 ∂(law M c) ≤
      ENNReal.ofReal (γ ^ N * (1 - γ)⁻¹) * ENNReal.ofReal CR := by
  rw [lintegral_tsum (f := fun i ω => ENNReal.ofReal (γ ^ (i + N)) * ‖R.at ω (t + (i + N))‖ₑ ^ 2)
    (fun i => (measurable_const.mul ((measurable_Rat R _).enorm.pow_const 2)).aemeasurable)]
  calc ∑' i, ∫⁻ ω, ENNReal.ofReal (γ ^ (i + N)) * ‖R.at ω (t + (i + N))‖ₑ ^ 2 ∂(law M c)
      ≤ ∑' i, ENNReal.ofReal (γ ^ (i + N)) * ENNReal.ofReal CR := by
        refine ENNReal.tsum_le_tsum fun i => ?_
        rw [lintegral_const_mul _ ((measurable_Rat R _).enorm.pow_const 2)]
        gcongr; exact hCR R _
    _ = (∑' i, ENNReal.ofReal (γ ^ (i + N))) * ENNReal.ofReal CR := ENNReal.tsum_mul_right
    _ = _ := by rw [tsum_geo_tail hγ0 hγ1 N]
lemma lint_tail1 (hK : KernelOK K) {C : ℝ} (hC : ∀ u, K u ≤ C) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {CR : ℝ} (hCR : ∀ (R : Resp) (t : ℕ), ∫⁻ ω, ‖R.at ω t‖ₑ ∂(law M c) ≤ ENNReal.ofReal CR)
    {hn : ℝ} (hh : 0 < hn) (k t : ℕ) (R : Resp) :
    ∫⁻ ω, ENNReal.ofReal (Kh K hn c (Zt ω t)) * ‖Gam γ k R ω t - retFrom ⊤ γ R t ω‖ₑ ∂(law M c) ≤
      ENNReal.ofReal (C / hn) * (ENNReal.ofReal (γ ^ (k - t + 1) * (1 - γ)⁻¹) * ENNReal.ofReal CR) := by
  calc ∫⁻ ω, ENNReal.ofReal (Kh K hn c (Zt ω t)) * ‖Gam γ k R ω t - retFrom ⊤ γ R t ω‖ₑ ∂(law M c)
      ≤ ∫⁻ ω, ENNReal.ofReal (C / hn) * ∑' i : ℕ, ENNReal.ofReal (γ ^ (i + (k - t + 1))) *
          ‖R.at ω (t + (i + (k - t + 1)))‖ₑ ∂(law M c) := by
        refine lintegral_mono fun ω => ?_
        gcongr
        · exact Kh_le hK hC hh _
        · exact enorm_Gam_sub_le hγ0 k t R ω
    _ = ENNReal.ofReal (C / hn) * ∫⁻ ω, ∑' i : ℕ, ENNReal.ofReal (γ ^ (i + (k - t + 1))) *
          ‖R.at ω (t + (i + (k - t + 1)))‖ₑ ∂(law M c) := by
        rw [lintegral_const_mul]
        exact Measurable.tsum fun i => measurable_const.mul (measurable_Rat R _).enorm
    _ ≤ _ := by gcongr; exact lintegral_tail_le hγ0 hγ1 hCR _ t R
lemma lint_tail2 (hK : KernelOK K) {C : ℝ} (hC : ∀ u, K u ≤ C) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {CR : ℝ} (hCR : ∀ (R : Resp) (t : ℕ), ∫⁻ ω, ‖R.at ω t‖ₑ ^ 2 ∂(law M c) ≤ ENNReal.ofReal CR)
    {hn : ℝ} (hh : 0 < hn) (k t : ℕ) (R : Resp) :
    ∫⁻ ω, ENNReal.ofReal (Kh K hn c (Zt ω t)) * ‖Gam γ k R ω t - retFrom ⊤ γ R t ω‖ₑ ^ 2
        ∂(law M c) ≤
      ENNReal.ofReal (C / hn) * (ENNReal.ofReal (γ ^ (k - t + 1) * (1 - γ)⁻¹) *
        (ENNReal.ofReal (γ ^ (k - t + 1) * (1 - γ)⁻¹) * ENNReal.ofReal CR)) := by
  calc ∫⁻ ω, ENNReal.ofReal (Kh K hn c (Zt ω t)) * ‖Gam γ k R ω t - retFrom ⊤ γ R t ω‖ₑ ^ 2
        ∂(law M c)
      ≤ ∫⁻ ω, ENNReal.ofReal (C / hn) * ((∑' i : ℕ, ENNReal.ofReal (γ ^ (i + (k - t + 1)))) *
          ∑' i : ℕ, ENNReal.ofReal (γ ^ (i + (k - t + 1))) *
            ‖R.at ω (t + (i + (k - t + 1)))‖ₑ ^ 2) ∂(law M c) := by
        refine lintegral_mono fun ω => ?_
        gcongr
        · exact Kh_le hK hC hh _
        · calc ‖Gam γ k R ω t - retFrom ⊤ γ R t ω‖ₑ ^ 2
              ≤ (∑' i : ℕ, ENNReal.ofReal (γ ^ (i + (k - t + 1))) *
                  ‖R.at ω (t + (i + (k - t + 1)))‖ₑ) ^ 2 := by
                gcongr; exact enorm_Gam_sub_le hγ0 k t R ω
            _ ≤ _ := ennreal_cs (fun i => ENNReal.ofReal (γ ^ (i + (k - t + 1))))
                (fun i => ‖R.at ω (t + (i + (k - t + 1)))‖ₑ)
    _ = ENNReal.ofReal (C / hn) * ((∑' i : ℕ, ENNReal.ofReal (γ ^ (i + (k - t + 1)))) *
          ∫⁻ ω, ∑' i : ℕ, ENNReal.ofReal (γ ^ (i + (k - t + 1))) *
            ‖R.at ω (t + (i + (k - t + 1)))‖ₑ ^ 2 ∂(law M c)) := by
        rw [lintegral_const_mul, lintegral_const_mul]
        · exact Measurable.tsum fun i => measurable_const.mul ((measurable_Rat R _).enorm.pow_const 2)
        · exact measurable_const.mul
            (Measurable.tsum fun i => measurable_const.mul ((measurable_Rat R _).enorm.pow_const 2))
    _ ≤ _ := by
        rw [tsum_geo_tail hγ0 hγ1]
        gcongr
        exact lintegral_tail2_le hγ0 hγ1 hCR _ t R
lemma pow_N_le (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (k t : ℕ) (hk : t ≤ k) :
    γ ^ (k - t + 1) ≤ γ ^ k * (γ ^ t)⁻¹ := by
  have h1 : γ ^ (k - t + 1) ≤ γ ^ (k - t) := pow_le_pow_of_le_one hγ0.le hγ1 (by omega)
  have h2 : γ ^ (k - t) * γ ^ t = γ ^ k := by rw [← pow_add, Nat.sub_add_cancel hk]
  rw [← h2, mul_assoc, mul_inv_cancel₀ (pow_pos hγ0 t).ne', mul_one]
  exact h1
lemma tail1_arith (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hγ1' : γ < 1) {C CR hn : ℝ} (hC0 : 0 ≤ C)
    (hCR0 : 0 ≤ CR) (hh : 0 < hn) (k t : ℕ) (hk : t ≤ k) :
    C / hn * (γ ^ (k - t + 1) * (1 - γ)⁻¹ * CR) ≤ (γ ^ t)⁻¹ * (C * CR * (1 - γ)⁻¹ * (γ ^ k / hn)) := by
  have h0 : 0 ≤ C * CR * (1 - γ)⁻¹ / hn :=
    div_nonneg (mul_nonneg (mul_nonneg hC0 hCR0) (inv_nonneg.2 (by linarith))) hh.le
  calc C / hn * (γ ^ (k - t + 1) * (1 - γ)⁻¹ * CR)
      = (C * CR * (1 - γ)⁻¹ / hn) * γ ^ (k - t + 1) := by ring
    _ ≤ (C * CR * (1 - γ)⁻¹ / hn) * (γ ^ k * (γ ^ t)⁻¹) :=
        mul_le_mul_of_nonneg_left (pow_N_le hγ0 hγ1 k t hk) h0
    _ = _ := by ring
lemma tail2_arith (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hγ1' : γ < 1) {C CR hn : ℝ} (hC0 : 0 ≤ C)
    (hCR0 : 0 ≤ CR) (hh : 0 < hn) (k t : ℕ) (hk : t ≤ k) :
    C / hn * (γ ^ (k - t + 1) * (1 - γ)⁻¹ * (γ ^ (k - t + 1) * (1 - γ)⁻¹ * CR)) ≤
      C * ((1 - γ)⁻¹ * (γ ^ t)⁻¹) ^ 2 * CR * (γ ^ k / hn) := by
  have h0 : 0 ≤ C * CR * (1 - γ)⁻¹ ^ 2 / hn :=
    div_nonneg (mul_nonneg (mul_nonneg hC0 hCR0) (pow_nonneg (inv_nonneg.2 (by linarith)) 2)) hh.le
  have hN := pow_N_le hγ0 hγ1 k t hk
  have ha : 0 ≤ γ ^ (k - t + 1) := pow_nonneg hγ0.le _
  have hk1 : γ ^ k ≤ 1 := pow_le_one₀ hγ0.le hγ1
  have hti : 0 ≤ (γ ^ t)⁻¹ ^ 2 * γ ^ k := mul_nonneg (pow_nonneg (inv_nonneg.2 (pow_nonneg hγ0.le t)) 2)
    (pow_nonneg hγ0.le k)
  calc C / hn * (γ ^ (k - t + 1) * (1 - γ)⁻¹ * (γ ^ (k - t + 1) * (1 - γ)⁻¹ * CR))
      = (C * CR * (1 - γ)⁻¹ ^ 2 / hn) * (γ ^ (k - t + 1) * γ ^ (k - t + 1)) := by ring
    _ ≤ (C * CR * (1 - γ)⁻¹ ^ 2 / hn) * ((γ ^ k * (γ ^ t)⁻¹) * (γ ^ k * (γ ^ t)⁻¹)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hN hN ha (ha.trans hN)) h0
    _ = (C * CR * (1 - γ)⁻¹ ^ 2 / hn) * (((γ ^ t)⁻¹ ^ 2 * γ ^ k) * γ ^ k) := by ring
    _ ≤ (C * CR * (1 - γ)⁻¹ ^ 2 / hn) * (((γ ^ t)⁻¹ ^ 2 * γ ^ k) * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk1 hti) h0
    _ = _ := by ring
lemma sq_split (x y : ℝ) :
    ENNReal.ofReal (x ^ 2) ≤ 2 * ENNReal.ofReal (y ^ 2) + 2 * ‖x - y‖ₑ ^ 2 := by
  have e : ‖x - y‖ₑ ^ 2 = ENNReal.ofReal ((x - y) ^ 2) := by
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [e]
  calc ENNReal.ofReal (x ^ 2) ≤ ENNReal.ofReal (2 * y ^ 2 + 2 * (x - y) ^ 2) :=
        ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (x - 2 * y)])
    _ = _ := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
lemma Tn_le {Tn : ℕ → ℕ} (hobs : ObservedHorizon T Tn) (n t : ℕ) (ht : t ≤ Tn n) :
    (t : ℕ∞) ≤ T := by
  rcases eq_top_or_lt_top T with hT | hT
  · rw [hT]; exact le_top
  · obtain ⟨k, rfl⟩ := ENat.ne_top_iff_exists.1 hT.ne
    have := hobs.1 k rfl n
    exact_mod_cast (this ▸ ht)
lemma exists_tail_le (g : ℕ → ℝ) (hg0 : ∀ t, 0 ≤ g t) (hs : Summable g) (ε : ℝ) (hε : 0 < ε) :
    ∃ t0 : ℕ, ∀ m : ℕ, ∑ t ∈ Finset.Ioc t0 m, g t ≤ ε := by
  have h1 := hs.hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun n => ∑' t, g t - ∑ t ∈ Finset.range n, g t) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := ∑' t, g t)).sub h1
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 h2).2 ε hε)
  exact ⟨N, fun m => (sum_Ioc_le_tail g hg0 hs N m).trans (hN (N + 1) (by omega)).le⟩
end Pop
section Theorems
variable {M : Model} {T : ℕ∞} {γ c : ℝ} {f : (t : ℕ) → PHist t → ℝ → ℝ} {K : ℝ → ℝ}
  {h : ℕ → ℝ} {Tn : ℕ → ℕ}
def Gw (K : ℝ → ℝ) (hn c : ℝ) (side : Bool) (j : ℕ) (z : EReal) : ℝ :=
  Kh K hn c z * sideInd side c z * ((z.toReal - c) / hn) ^ j
lemma integral_Gw_one (t : ℕ) (hK : KernelOK K) {hn : ℝ} (hh : 0 < hn) (side : Bool) (j : ℕ) :
    ∫ ω, Gw K hn c side j (Zt ω t) ∂(law M c) =
      ∫ ω, ∫ z, Gw K hn c side j z * (fun (_ : PHist t) (_ : EReal) => (1 : ℝ)) (St ω t) z
        ∂(M.kZ t (St ω t)) ∂(law M c) := by
  obtain ⟨C, -, hC⟩ := kernel_bdd hK
  have hint : Integrable (fun ω => (fun (_ : PHist t) (z : EReal) => Gw K hn c side j z)
      (St ω t) (Zt ω t) * (fun _ => (1 : ℝ)) ω) (law M c) := by
    refine Integrable.of_bound (((measurable_G hK hn side j).comp (measurable_Zt t)).mul
      measurable_const).aestronglyMeasurable (C / hn) (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, mul_one]; exact G_bound hK hC hh side j _
  have h1 := integral_law_prod M c t (fun (_ : PHist t) (z : EReal) => Gw K hn c side j z)
    (fun _ => (1 : ℝ)) hint
  have h2 : ∀ ω, (fun ω => (fun (_ : PHist t) (z : EReal) => Gw K hn c side j z)
      (St ω t) (Zt ω t) * (fun _ => (1 : ℝ)) ω) ω = Gw K hn c side j (Zt ω t) := fun ω => mul_one _
  simp only [h2] at h1
  rw [h1]
  refine integral_congr_ae (Eventually.of_forall fun ω => integral_congr_ae
    (Eventually.of_forall fun z => ?_))
  simp only [integral_const, probReal_univ, one_smul]
theorem loc_run (hcond : Thm4Conditions M T γ c f K h Tn) (t : ℕ) (ht : (t : ℕ∞) ≤ T) (j : ℕ)
    (side : Bool) :
    Tendsto (fun n => ∫ ω, Kh K (h n) c (Zt ω t) * sideInd side c (Zt ω t) * Ut (h n) c ω t ^ j
        ∂(law M c)) atTop (𝓝 (sideSign side j * kappa K j * pt M c f t)) := by
  obtain ⟨hdisc, hA3, -, ⟨η, Bf, Bm2, henv⟩, -, hpos, hlim, -, -⟩ := hcond
  have hK := henv.1
  have key : ∀ n, ∫ ω, Kh K (h n) c (Zt ω t) * sideInd side c (Zt ω t) * Ut (h n) c ω t ^ j
      ∂(law M c) = ∫ ω, ∫ z, Kh K (h n) c z * sideInd side c z * ((z.toReal - c) / h n) ^ j *
        (fun (_ : PHist t) (_ : EReal) => (1 : ℝ)) (St ω t) z ∂(M.kZ t (St ω t)) ∂(law M c) :=
    fun n => integral_Gw_one t hK (hpos n) side j
  simp_rw [key]
  have := loc_general hA3 henv hpos hlim hdisc.1 t ht side j (fun _ _ => (1 : ℝ)) measurable_const
    zero_le_one (by
      filter_upwards [env_ae henv t ht] with ω hω x _
      simp only [abs_one, one_mul]; exact hω.1) (Eventually.of_forall fun _ => continuousAt_const)
  simpa [pt] using this
lemma Gw_mul_thr {hn : ℝ} (side : Bool) (j : ℕ) (z : EReal) (F : Bool → ℝ) :
    Gw K hn c side j z * F (thr c z) = Gw K hn c side j z * F side := by
  by_cases hcz : (c : EReal) ≤ z
  · cases side
    · simp [Gw, sideInd, indGe, hcz]
    · simp [thr, hcz]
  · cases side
    · simp [thr, hcz]
    · simp [Gw, sideInd, indGe, hcz]
lemma integral_Gw_ret (hγ : 0 ≤ γ) {BA CR : ℝ}
    (hBA : ∀ t : ℕ, ∑' j : ℕ, (if ((t + j : ℕ) : ℕ∞) ≤ T then ENNReal.ofReal (γ ^ j) else 0) ≤
      ENNReal.ofReal BA)
    (hCR : ∀ (R : Resp) (t : ℕ), (t : ℕ∞) ≤ T → ∫⁻ ω, ‖R.at ω t‖ₑ ∂(law M c) ≤ ENNReal.ofReal CR)
    (t : ℕ) (hK : KernelOK K) {hn : ℝ} (hh : 0 < hn) (side : Bool) (j : ℕ) (R : Resp) :
    ∫ ω, Gw K hn c side j (Zt ω t) * retFrom T γ R t ω ∂(law M c) =
      ∫ ω, ∫ z, Kh K hn c z * sideInd side c z * ((z.toReal - c) / hn) ^ j *
        Q M T γ c R t (St ω t) z side ∂(M.kZ t (St ω t)) ∂(law M c) := by
  obtain ⟨C, -, hC⟩ := kernel_bdd hK
  have hint : Integrable (fun ω => (fun (_ : PHist t) (z : EReal) => Gw K hn c side j z)
      (St ω t) (Zt ω t) * retFrom T γ R t ω) (law M c) :=
    (integrable_retFrom' hγ hBA hCR R t).bdd_mul
      ((measurable_G hK hn side j).comp (measurable_Zt t)).aestronglyMeasurable
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact G_bound hK hC hh side j _)
  refine (integral_law_prod M c t (fun _ z => Gw K hn c side j z) (retFrom T γ R t) hint).trans ?_
  refine integral_congr_ae (Eventually.of_forall fun ω => integral_congr_ae
    (Eventually.of_forall fun z => ?_))
  show Gw K hn c side j z * Q M T γ c R t (St ω t) z (thr c z) =
    Gw K hn c side j z * Q M T γ c R t (St ω t) z side
  exact Gw_mul_thr side j z (fun a => Q M T γ c R t (St ω t) z a)
lemma diff_top (hγ : 0 < γ) (hγ1 : γ < 1) (hγ1' : γ ≤ 1) (hK : KernelOK K) {BA CR : ℝ}
    (hBA : ∀ t : ℕ, ∑' j : ℕ, (if ((t + j : ℕ) : ℕ∞) ≤ (⊤ : ℕ∞) then ENNReal.ofReal (γ ^ j) else 0) ≤
      ENNReal.ofReal BA)
    (hCR : ∀ (R : Resp) (t : ℕ), ∫⁻ ω, ‖R.at ω t‖ₑ ∂(law M c) ≤ ENNReal.ofReal CR) (hCR0 : 0 ≤ CR)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ u, K u ≤ C)
    (t : ℕ) (side : Bool) (j : ℕ) (R : Resp) {hn : ℝ} (hh : 0 < hn) (k : ℕ) (hk : t ≤ k) :
    |(∫ ω, Gw K hn c side j (Zt ω t) * Gam γ k R ω t ∂(law M c)) -
        ∫ ω, Gw K hn c side j (Zt ω t) * retFrom ⊤ γ R t ω ∂(law M c)| ≤
      C * CR * ((1 - γ)⁻¹ * (γ ^ t)⁻¹) * (γ ^ k / hn) := by
  have hCR' : ∀ (R : Resp) (t : ℕ), (t : ℕ∞) ≤ (⊤ : ℕ∞) →
      ∫⁻ ω, ‖R.at ω t‖ₑ ∂(law M c) ≤ ENNReal.ofReal CR := fun R t _ => hCR R t
  have hintG : Integrable (fun ω => Gw K hn c side j (Zt ω t) * Gam γ k R ω t) (law M c) :=
    (integrable_Gam' hCR' k le_top R t le_top).bdd_mul
      ((measurable_G hK hn side j).comp (measurable_Zt t)).aestronglyMeasurable
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact G_bound hK hC hh side j _)
  have hintR : Integrable (fun ω => Gw K hn c side j (Zt ω t) * retFrom ⊤ γ R t ω) (law M c) :=
    (integrable_retFrom' hγ.le hBA hCR' R t).bdd_mul
      ((measurable_G hK hn side j).comp (measurable_Zt t)).aestronglyMeasurable
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact G_bound hK hC hh side j _)
  rw [← integral_sub hintG hintR]
  have hIJ : ∀ ω, Gw K hn c side j (Zt ω t) * Gam γ k R ω t -
      Gw K hn c side j (Zt ω t) * retFrom ⊤ γ R t ω =
      Gw K hn c side j (Zt ω t) * (Gam γ k R ω t - retFrom ⊤ γ R t ω) := fun ω => by ring
  simp_rw [hIJ]
  set N := k - t + 1
  have hE : ‖∫ ω, Gw K hn c side j (Zt ω t) * (Gam γ k R ω t - retFrom ⊤ γ R t ω) ∂(law M c)‖ₑ ≤
      ENNReal.ofReal (C / hn) * (ENNReal.ofReal (γ ^ N * (1 - γ)⁻¹) * ENNReal.ofReal CR) := by
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    calc ∫⁻ ω, ‖Gw K hn c side j (Zt ω t) * (Gam γ k R ω t - retFrom ⊤ γ R t ω)‖ₑ ∂(law M c)
        ≤ ∫⁻ ω, ENNReal.ofReal (C / hn) * ∑' i : ℕ, ENNReal.ofReal (γ ^ (i + N)) *
            ‖R.at ω (t + (i + N))‖ₑ ∂(law M c) := by
          refine lintegral_mono fun ω => ?_
          rw [enorm_mul]
          gcongr
          · rw [Real.enorm_eq_ofReal_abs]
            exact ENNReal.ofReal_le_ofReal (G_bound hK hC hh side j _)
          · exact enorm_Gam_sub_le hγ.le k t R ω
      _ = ENNReal.ofReal (C / hn) * ∫⁻ ω, ∑' i : ℕ, ENNReal.ofReal (γ ^ (i + N)) *
            ‖R.at ω (t + (i + N))‖ₑ ∂(law M c) := by
          rw [lintegral_const_mul]
          exact Measurable.tsum fun i => measurable_const.mul (measurable_Rat R _).enorm
      _ ≤ _ := by
          gcongr
          exact lintegral_tail_le hγ.le hγ1 hCR N t R
  have hN : γ ^ N ≤ γ ^ k * (γ ^ t)⁻¹ := by
    have h1 : γ ^ N ≤ γ ^ (k - t) := pow_le_pow_of_le_one hγ.le hγ1' (by omega)
    have h2 : γ ^ (k - t) * γ ^ t = γ ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hk]
    rw [← h2, mul_assoc, mul_inv_cancel₀ (pow_pos hγ t).ne', mul_one]
    exact h1
  have hg1 : 0 < (1 - γ)⁻¹ := inv_pos.2 (by linarith)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    Real.enorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hE
  refine hE.trans ?_
  calc C / hn * (γ ^ N * (1 - γ)⁻¹ * CR)
      ≤ C / hn * (γ ^ k * (γ ^ t)⁻¹ * (1 - γ)⁻¹ * CR) := by gcongr
    _ = C * CR * ((1 - γ)⁻¹ * (γ ^ t)⁻¹) * (γ ^ k / hn) := by ring
theorem loc_resp (hcond : Thm4Conditions M T γ c f K h Tn) (t : ℕ) (ht : (t : ℕ∞) ≤ T) (j : ℕ)
    (side : Bool) (R : Resp) :
    Tendsto (fun n => ∫ ω, Kh K (h n) c (Zt ω t) * sideInd side c (Zt ω t) * Ut (h n) c ω t ^ j *
        Gam γ (Tn n) R ω t ∂(law M c)) atTop
      (𝓝 (sideSign side j * kappa K j * qt M T γ c f R t side)) := by
  obtain ⟨hdisc, hA3, hA4, ⟨η, Bf, Bm2, henv⟩, hobs, hpos, hlim, -, hTinf⟩ := hcond
  have hK := henv.1
  obtain ⟨C, hC0, hC⟩ := kernel_bdd hK
  obtain ⟨BA, hBA0, hBA⟩ := BA_bound hdisc
  obtain ⟨CR, hCR1, hCR⟩ := moment_bounds henv
  have hCR1' : ∀ (R : Resp) (t : ℕ), (t : ℕ∞) ≤ T → ∫⁻ ω, ‖R.at ω t‖ₑ ∂(law M c) ≤ ENNReal.ofReal CR :=
    fun R t ht => (hCR R t ht).1
  have hγ := hdisc.1
  have hJ : Tendsto (fun n => ∫ ω, Gw K (h n) c side j (Zt ω t) * retFrom T γ R t ω ∂(law M c))
      atTop (𝓝 (sideSign side j * kappa K j * qt M T γ c f R t side)) := by
    have hJ' : (fun n => ∫ ω, Gw K (h n) c side j (Zt ω t) * retFrom T γ R t ω ∂(law M c)) =
        fun n => ∫ ω, ∫ z, Kh K (h n) c z * sideInd side c z * ((z.toReal - c) / h n) ^ j *
          (fun s z => Q M T γ c R t s z side) (St ω t) z ∂(M.kZ t (St ω t)) ∂(law M c) :=
      funext fun n => integral_Gw_ret hγ.le hBA hCR1' t hK (hpos n) side j R
    rw [hJ']
    have hQm : Measurable (fun p : PHist t × EReal => (fun s z => Q M T γ c R t s z side) p.1 p.2) := by
      have h1 := measurable_Q M c T γ R t
      have h2 : Measurable (fun p : PHist t × EReal => ((p.1, p.2, side) : PHist t × EReal × Bool)) :=
        measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
      exact Measurable.comp (g := fun p : PHist t × EReal × Bool => Q M T γ c R t p.1 p.2.1 p.2.2)
        (f := fun p : PHist t × EReal => ((p.1, p.2, side) : PHist t × EReal × Bool)) h1 h2
    have hb : ∀ᵐ ω ∂(law M c), ∀ x : ℝ, |x - c| ≤ η →
        |(fun s z => Q M T γ c R t s z side) (St ω t) (x : EReal)| ≤ (2 + BA) * Bm2 t (St ω t) := by
      filter_upwards [env_ae henv t ht] with ω hω x hx
      cases R
      · have := abs_Q_le_of_m2 (M := M) (γ := γ) (c := c) t T .Y (St ω t) (x : EReal) side
          (by linarith [hω.1]) ((hω.2.2 x hx).2 side)
        nlinarith [hω.1]
      · have := abs_Q_A_le (M := M) (c := c) hγ.le hBA0 hBA t (St ω t) (x : EReal) side
        nlinarith [hω.1]
    have hc : ∀ᵐ ω ∂(law M c), ContinuousAt (fun x : ℝ =>
        (fun s z => Q M T γ c R t s z side) (St ω t) (x : EReal)) c := by
      filter_upwards [hA4.1 t ht] with ω hω; exact hω R side
    have := loc_general hA3 henv hpos hlim hγ t ht side j (fun s z => Q M T γ c R t s z side) hQm
      (D := 2 + BA) (by positivity) hb hc
    convert this using 2
    unfold qt
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)
  have hdiff : Tendsto (fun n => (∫ ω, Kh K (h n) c (Zt ω t) * sideInd side c (Zt ω t) *
      Ut (h n) c ω t ^ j * Gam γ (Tn n) R ω t ∂(law M c)) -
      ∫ ω, Gw K (h n) c side j (Zt ω t) * retFrom T γ R t ω ∂(law M c)) atTop (𝓝 0) := by
    rcases eq_top_or_lt_top T with hT | hT
    · subst hT
      have hTn : Tendsto Tn atTop atTop := hobs.2 rfl
      have hr := rate1 hpos hlim (hTinf rfl) hγ.le
      refine squeeze_zero_norm' (a := fun n => C * CR * ((1 - γ)⁻¹ * (γ ^ t)⁻¹) * (γ ^ Tn n / h n))
        ?_ (by simpa using hr.const_mul (C * CR * ((1 - γ)⁻¹ * (γ ^ t)⁻¹)))
      filter_upwards [hTn.eventually_ge_atTop t] with n hn
      rw [Real.norm_eq_abs]
      exact diff_top hγ (hdisc.2.2 rfl) hdisc.2.1 hK hBA (fun R t => hCR1' R t le_top)
        (by linarith) hC0 hC t side j R (hpos n) (Tn n) hn
    · obtain ⟨k, rfl⟩ := ENat.ne_top_iff_exists.1 hT.ne
      have hTnk : ∀ n, Tn n = k := hobs.1 k rfl
      have htk : t ≤ k := by exact_mod_cast ht
      refine tendsto_const_nhds.congr fun n => ?_
      rw [eq_comm, sub_eq_zero]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      show Gw K (h n) c side j (Zt ω t) * Gam γ (Tn n) R ω t = _
      rw [hTnk n, Gam_eq_retFrom k R ω t htk]
  have := hJ.add hdiff
  rw [add_zero] at this
  exact this.congr fun n => by ring
theorem summable_pt (hcond : Thm4Conditions M T γ c f K h Tn) :
    Summable (fun t : ℕ => if (t : ℕ∞) ≤ T then γ ^ t * pt M c f t else 0) := by
  obtain ⟨hdisc, hA3, -, ⟨η, Bf, Bm2, henv⟩, -⟩ := hcond
  have hγ := hdisc.1
  refine Summable.of_nonneg_of_le (fun t => ?_) (fun t => ?_) (summable_envE henv hγ)
  · split_ifs with ht
    · exact mul_nonneg (pow_nonneg hγ.le t) (integral_nonneg_of_ae (by
        filter_upwards [fc_le hA3 henv t ht] with ω hω; exact hω.1))
    · exact le_rfl
  · split_ifs with ht
    · refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hγ.le t)
      exact integral_mono_of_nonneg (by filter_upwards [fc_le hA3 henv t ht] with ω hω; exact hω.1)
        (integrable_env henv hγ t ht) (by filter_upwards [fc_le hA3 henv t ht] with ω hω; exact hω.2)
    · exact le_rfl
theorem summable_qt (hcond : Thm4Conditions M T γ c f K h Tn) (R : Resp) (a : Bool) :
    Summable (fun t : ℕ => if (t : ℕ∞) ≤ T then γ ^ t * qt M T γ c f R t a else 0) := by
  obtain ⟨hdisc, hA3, -, ⟨η, Bf, Bm2, henv⟩, -⟩ := hcond
  have hγ := hdisc.1
  obtain ⟨BA, hBA0, hBA⟩ := BA_bound hdisc
  refine Summable.of_norm_bounded ((summable_envE henv hγ).mul_left (2 + BA)) fun t => ?_
  split_ifs with ht
  · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hγ.le t)]
    have h1 : ‖qt M T γ c f R t a‖ ≤ (2 + BA) * envE M c Bf Bm2 t := by
      unfold qt envE
      rw [← integral_const_mul]
      refine norm_integral_le_of_norm_le ((integrable_env henv hγ t ht).const_mul _) ?_
      filter_upwards [abs_Qf_le hdisc hA3 henv hBA0 hBA t ht] with ω hω
      rw [Real.norm_eq_abs]; exact hω R a
    rw [Real.norm_eq_abs] at h1
    calc γ ^ t * |qt M T γ c f R t a| ≤ γ ^ t * ((2 + BA) * envE M c Bf Bm2 t) :=
          mul_le_mul_of_nonneg_left h1 (pow_nonneg hγ.le t)
      _ = _ := by ring
  · simp
theorem Fdens_pos (hcond : Thm4Conditions M T γ c f K h Tn) : 0 < Fdens M T γ c f c := by
  have hsum : Summable (fun t : ℕ => if (t : ℕ∞) ≤ T then
      γ ^ t * ∫ ω, f t (St ω t) c ∂(law M c) else 0) := summable_pt hcond
  obtain ⟨hdisc, hA3, -, ⟨η, Bf, Bm2, henv⟩, -⟩ := hcond
  have hγ := hdisc.1
  have hnn : ∀ t : ℕ, 0 ≤ (if (t : ℕ∞) ≤ T then γ ^ t * ∫ ω, f t (St ω t) c ∂(law M c) else 0) := by
    intro t
    split_ifs with ht
    · exact mul_nonneg (pow_nonneg hγ.le t) (integral_nonneg_of_ae (by
        filter_upwards [fc_le hA3 henv t ht] with ω hω; exact hω.1))
    · exact le_rfl
  have key : ENNReal.ofReal (Fdens M T γ c f c) = ∫⁻ ω, ∑' t : ℕ, (if (t : ℕ∞) ≤ T then
      ENNReal.ofReal (γ ^ t * f t (St ω t) c) else 0) ∂(law M c) := by
    rw [lintegral_tsum (fun t => by
      split_ifs with ht
      · exact ENNReal.measurable_ofReal.comp_aemeasurable ((aemeas_f hA3 t ht).const_mul _)
      · exact aemeasurable_const)]
    unfold Fdens dsum
    rw [ENNReal.ofReal_tsum_of_nonneg hnn hsum]
    refine tsum_congr fun t => ?_
    split_ifs with ht
    · rw [← integral_const_mul]
      refine ofReal_integral_eq_lintegral_ofReal ((integrable_fc hdisc hA3 henv t ht).const_mul _) ?_
      filter_upwards [fc_le hA3 henv t ht] with ω hω
      exact mul_nonneg (pow_nonneg hγ.le t) hω.1
    · simp
  have h3 := hA3.2.2
  rw [← key] at h3
  exact ENNReal.ofReal_pos.1 h3
theorem gradSum_eq (hcond : Thm4Conditions M T γ c f K h Tn) (R : Resp) :
    gradSum M T γ c f R =
      dsum T γ (fun t => qt M T γ c f R t true) - dsum T γ (fun t => qt M T γ c f R t false) := by
  have h1 := summable_qt hcond R true
  have h0 := summable_qt hcond R false
  obtain ⟨hdisc, hA3, -, ⟨η, Bf, Bm2, henv⟩, -⟩ := hcond
  obtain ⟨BA, hBA0, hBA⟩ := BA_bound hdisc
  rw [show dsum T γ (fun t => qt M T γ c f R t true) - dsum T γ (fun t => qt M T γ c f R t false) =
    ∑' t : ℕ, ((if (t : ℕ∞) ≤ T then γ ^ t * qt M T γ c f R t true else 0) -
      (if (t : ℕ∞) ≤ T then γ ^ t * qt M T γ c f R t false else 0)) from (h1.tsum_sub h0).symm]
  unfold gradSum dsum
  refine tsum_congr fun t => ?_
  split_ifs with ht
  · rw [← mul_sub]
    congr 1
    unfold qt dQ
    rw [← integral_sub (integrable_Qf hdisc hA3 henv hBA0 hBA t ht R true)
      (integrable_Qf hdisc hA3 henv hBA0 hBA t ht R false)]
    beta_reduce
    exact integral_congr_ae (Eventually.of_forall fun ω => by ring)
  · simp
theorem tauR_eq (hcond : Thm4Conditions M T γ c f K h Tn) (R : Resp) :
    tauR M T γ c f R = gradSum M T γ c f R / Fdens M T γ c f c := by
  rw [gradSum_eq hcond R, sub_div]; rfl
theorem gradSum_A_pos (hcond : Thm4Conditions M T γ c f K h Tn) : 0 < gradSum M T γ c f .A := by
  obtain ⟨hdisc, hA3, hA4, ⟨η, Bf, Bm2, henv⟩, -⟩ := hcond
  obtain ⟨BA, hBA0, hBA⟩ := BA_bound hdisc
  have hγ := hdisc.1
  have hint : ∀ t, Integrable (gterm M T γ c f t) (law M c) := by
    intro t
    unfold gterm
    split_ifs with ht
    · refine Integrable.const_mul ?_ _
      unfold dQ
      simp_rw [sub_mul]
      exact (integrable_Qf hdisc hA3 henv hBA0 hBA t ht .A true).sub
        (integrable_Qf hdisc hA3 henv hBA0 hBA t ht .A false)
    · exact integrable_const _
  have hbd : ∀ t, ∫ ω, ‖gterm M T γ c f t ω‖ ∂(law M c) ≤
      2 * (2 + BA) * (if (t : ℕ∞) ≤ T then γ ^ t * envE M c Bf Bm2 t else 0) := by
    intro t
    unfold gterm
    split_ifs with ht
    · calc ∫ ω, ‖γ ^ t * (dQ M T γ c .A t (St ω t) * f t (St ω t) c)‖ ∂(law M c)
          ≤ ∫ ω, (2 * (2 + BA) * γ ^ t) * (Bm2 t (St ω t) * Bf t (St ω t)) ∂(law M c) := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun ω => norm_nonneg _)
              ((integrable_env henv hγ t ht).const_mul _) ?_
            filter_upwards [abs_Qf_le hdisc hA3 henv hBA0 hBA t ht] with ω hω
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ.le t)]
            unfold dQ
            rw [sub_mul]
            calc γ ^ t * |Q M T γ c .A t (St ω t) (c : EReal) true * f t (St ω t) c -
                  Q M T γ c .A t (St ω t) (c : EReal) false * f t (St ω t) c|
                ≤ γ ^ t * (|Q M T γ c .A t (St ω t) (c : EReal) true * f t (St ω t) c| +
                  |Q M T γ c .A t (St ω t) (c : EReal) false * f t (St ω t) c|) := by
                  gcongr; exact abs_sub _ _
              _ ≤ γ ^ t * ((2 + BA) * (Bm2 t (St ω t) * Bf t (St ω t)) +
                  (2 + BA) * (Bm2 t (St ω t) * Bf t (St ω t))) := by
                  gcongr
                  · exact hω .A true
                  · exact hω .A false
              _ = _ := by ring
        _ = 2 * (2 + BA) * (γ ^ t * envE M c Bf Bm2 t) := by
            rw [integral_const_mul]; unfold envE; ring
    · simp
  have hsum : Summable (fun t => ∫ ω, ‖gterm M T γ c f t ω‖ ∂(law M c)) :=
    Summable.of_nonneg_of_le (fun t => integral_nonneg fun _ => norm_nonneg _) hbd
      ((summable_envE henv hγ).mul_left _)
  have h4 : 0 < ∫ ω, ∑' t, gterm M T γ c f t ω ∂(law M c) := hA4.2
  rw [← integral_tsum_of_summable_integral_norm hint hsum] at h4
  refine lt_of_lt_of_eq h4 ?_
  unfold gradSum dsum
  refine tsum_congr fun t => ?_
  unfold gterm
  split_ifs with ht
  · exact integral_const_mul _ _
  · simp
theorem loc_tail_run (hcond : Thm4Conditions M T γ c f K h Tn) :
    ∀ ε > 0, ∃ t0 : ℕ, ∀ᶠ n in atTop,
      ∑ t ∈ Ioc t0 (Tn n), γ ^ t * ∫ ω, Kh K (h n) c (Zt ω t) ∂(law M c) ≤ ε := by
  obtain ⟨hdisc, hA3, -, ⟨η, Bf, Bm2, henv⟩, hobs, hpos, hlim, -, -⟩ := hcond
  have hK := henv.1
  have hη := henv.2.2.1
  have hγ := hdisc.1
  obtain ⟨C, hC0, hC⟩ := kernel_bdd hK
  intro ε hε
  obtain ⟨t0, ht0⟩ := exists_tail_le
    (fun t => 2 * C * (if (t : ℕ∞) ≤ T then γ ^ t * envE M c Bf Bm2 t else 0))
    (fun t => mul_nonneg (by linarith) (by
      split_ifs with ht
      · exact mul_nonneg (pow_nonneg hγ.le t) (envE_nonneg henv t ht)
      · exact le_rfl)) ((summable_envE henv hγ).mul_left _) ε hε
  refine ⟨t0, ?_⟩
  filter_upwards [(tendsto_order.1 hlim).2 η hη] with n hn
  refine le_trans (Finset.sum_le_sum fun t htm => ?_) (ht0 (Tn n))
  have ht : (t : ℕ∞) ≤ T := Tn_le hobs n t (Finset.mem_Ioc.1 htm).2
  rw [if_pos ht]
  calc γ ^ t * ∫ ω, Kh K (h n) c (Zt ω t) ∂(law M c) ≤ γ ^ t * (2 * C * envE M c Bf Bm2 t) :=
        mul_le_mul_of_nonneg_left (int_Kh_le hA3 henv hγ t ht hC0 hC (hpos n) hn.le)
          (pow_nonneg hγ.le t)
    _ = 2 * C * (γ ^ t * envE M c Bf Bm2 t) := by ring
theorem loc_tail_resp (hcond : Thm4Conditions M T γ c f K h Tn) (R : Resp) :
    ∀ ε > 0, ∃ t0 : ℕ, ∀ᶠ n in atTop,
      (∀ t ∈ Ioc t0 (Tn n),
        Integrable (fun ω => Kh K (h n) c (Zt ω t) * |Gam γ (Tn n) R ω t|) (law M c)) ∧
      ∑ t ∈ Ioc t0 (Tn n), γ ^ t * ∫ ω, Kh K (h n) c (Zt ω t) * |Gam γ (Tn n) R ω t| ∂(law M c)
        ≤ ε := by
  obtain ⟨hdisc, hA3, -, ⟨η, Bf, Bm2, henv⟩, hobs, hpos, hlim, -, hTinf⟩ := hcond
  have hK := henv.1
  have hη := henv.2.2.1
  have hγ := hdisc.1
  obtain ⟨C, hC0, hC⟩ := kernel_bdd hK
  obtain ⟨BA, hBA0, hBA⟩ := BA_bound hdisc
  obtain ⟨CR, hCR1, hCR⟩ := moment_bounds henv
  obtain ⟨ρ, hρ0, hρlim, hρ⟩ : ∃ ρ : ℕ → ℝ, (∀ n, 0 ≤ ρ n) ∧
      Tendsto (fun n => ((Tn n : ℝ) + 1) * ρ n) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ t ≤ Tn n, ∫⁻ ω, ENNReal.ofReal (Kh K (h n) c (Zt ω t)) *
        ‖Gam γ (Tn n) R ω t - retFrom T γ R t ω‖ₑ ∂(law M c) ≤ ENNReal.ofReal ((γ ^ t)⁻¹ * ρ n) := by
    rcases eq_top_or_lt_top T with hT | hT
    · subst hT
      have hTn : Tendsto Tn atTop atTop := hobs.2 rfl
      have hγ1 := hdisc.2.2 rfl
      have hi : 0 ≤ (1 - γ)⁻¹ := inv_nonneg.2 (by linarith)
      refine ⟨fun n => C * CR * (1 - γ)⁻¹ * (γ ^ Tn n / h n), fun n => ?_, ?_, ?_⟩
      · exact mul_nonneg (mul_nonneg (mul_nonneg hC0 (by linarith)) hi)
          (div_nonneg (pow_nonneg hγ.le _) (hpos n).le)
      · have := (rate2 hγ hγ1 hpos hlim hTn (hTinf rfl)).const_mul (C * CR * (1 - γ)⁻¹)
        rw [mul_zero] at this
        exact this.congr fun n => by ring
      · refine Eventually.of_forall fun n t htn => ?_
        refine (lint_tail1 hK hC hγ.le hγ1 (fun R t => (hCR R t le_top).1) (hpos n) (Tn n) t R).trans ?_
        have hg0 : 0 ≤ γ ^ (Tn n - t + 1) * (1 - γ)⁻¹ := mul_nonneg (pow_nonneg hγ.le _) hi
        rw [← ENNReal.ofReal_mul hg0, ← ENNReal.ofReal_mul (div_nonneg hC0 (hpos n).le)]
        exact ENNReal.ofReal_le_ofReal
          (tail1_arith hγ hdisc.2.1 hγ1 hC0 (by linarith) (hpos n) (Tn n) t htn)
    · obtain ⟨k, rfl⟩ := ENat.ne_top_iff_exists.1 hT.ne
      refine ⟨fun _ => 0, fun _ => le_rfl, by simp, Eventually.of_forall fun n t htn => ?_⟩
      have htk : t ≤ k := by have := hobs.1 k rfl n; omega
      have h0 : ∀ ω, Gam γ (Tn n) R ω t - retFrom (k : ℕ∞) γ R t ω = 0 := fun ω => by
        rw [hobs.1 k rfl n, Gam_eq_retFrom k R ω t htk, sub_self]
      simp [h0]
  intro ε hε
  have hgnn : ∀ t : ℕ, 0 ≤ 2 * C * (2 + BA) *
      (if (t : ℕ∞) ≤ T then γ ^ t * envE M c Bf Bm2 t else 0) := fun t =>
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by
      split_ifs with ht
      · exact mul_nonneg (pow_nonneg hγ.le t) (envE_nonneg henv t ht)
      · exact le_rfl)
  obtain ⟨t0, ht0⟩ := exists_tail_le
    (fun t => 2 * C * (2 + BA) * (if (t : ℕ∞) ≤ T then γ ^ t * envE M c Bf Bm2 t else 0))
    hgnn ((summable_envE henv hγ).mul_left _) (ε / 2) (by linarith)
  refine ⟨t0, ?_⟩
  filter_upwards [(tendsto_order.1 hlim).2 η hη, hρ, (tendsto_order.1 hρlim).2 (ε / 2) (by linarith)]
    with n hn hρn hρε
  have hbd : ∀ t ∈ Ioc t0 (Tn n),
      Integrable (fun ω => Kh K (h n) c (Zt ω t) * |Gam γ (Tn n) R ω t|) (law M c) ∧
      ∫ ω, Kh K (h n) c (Zt ω t) * |Gam γ (Tn n) R ω t| ∂(law M c) ≤
        2 * C * (2 + BA) * envE M c Bf Bm2 t + (γ ^ t)⁻¹ * ρ n := by
    intro t htm
    have htn := (Finset.mem_Ioc.1 htm).2
    have ht : (t : ℕ∞) ≤ T := Tn_le hobs n t htn
    have hE0 := envE_nonneg henv t ht
    have hX0 : 0 ≤ 2 * C * ((2 + BA) * envE M c Bf Bm2 t) :=
      mul_nonneg (by linarith) (mul_nonneg (by linarith) hE0)
    have hr0 : 0 ≤ (γ ^ t)⁻¹ * ρ n := mul_nonneg (inv_nonneg.2 (pow_nonneg hγ.le t)) (hρ0 n)
    refine int_KhV hK (hpos n) t (fun ω => |Gam γ (Tn n) R ω t|)
      (continuous_abs.measurable.comp (measurable_Gam γ (Tn n) R t)) (fun ω => abs_nonneg _)
      (by nlinarith) ?_
    calc ∫⁻ ω, ENNReal.ofReal (Kh K (h n) c (Zt ω t)) * ENNReal.ofReal |Gam γ (Tn n) R ω t|
          ∂(law M c)
        ≤ ∫⁻ ω, (ENNReal.ofReal (Kh K (h n) c (Zt ω t)) * ‖retFrom T γ R t ω‖ₑ +
            ENNReal.ofReal (Kh K (h n) c (Zt ω t)) *
              ‖Gam γ (Tn n) R ω t - retFrom T γ R t ω‖ₑ) ∂(law M c) := by
          refine lintegral_mono fun ω => ?_
          rw [← mul_add, ← Real.enorm_eq_ofReal_abs]
          gcongr
          calc ‖Gam γ (Tn n) R ω t‖ₑ =
              ‖retFrom T γ R t ω + (Gam γ (Tn n) R ω t - retFrom T γ R t ω)‖ₑ := by
                rw [add_sub_cancel]
            _ ≤ _ := enorm_add_le _ _
      _ = ∫⁻ ω, ENNReal.ofReal (Kh K (h n) c (Zt ω t)) * ‖retFrom T γ R t ω‖ₑ ∂(law M c) +
            ∫⁻ ω, ENNReal.ofReal (Kh K (h n) c (Zt ω t)) *
              ‖Gam γ (Tn n) R ω t - retFrom T γ R t ω‖ₑ ∂(law M c) :=
          lintegral_add_left ((ENNReal.measurable_ofReal.comp
            ((measurable_Kh c hK.1.measurable (h n)).comp (measurable_Zt t))).mul
              (measurable_retFrom T γ R t).enorm) _
      _ ≤ ENNReal.ofReal (2 * C) * (ENNReal.ofReal (2 + BA) *
            ∫⁻ ω, ENNReal.ofReal (Bm2 t (St ω t) * Bf t (St ω t)) ∂(law M c)) +
            ENNReal.ofReal ((γ ^ t)⁻¹ * ρ n) :=
          add_le_add (lint_ret1 hdisc hA3 henv hBA0 hBA t ht hC (hpos n) hn.le R) (hρn t htn)
      _ = ENNReal.ofReal (2 * C * (2 + BA) * envE M c Bf Bm2 t + (γ ^ t)⁻¹ * ρ n) := by
          rw [lint_envE henv hγ t ht, ← ENNReal.ofReal_mul (by linarith),
            ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add hX0 hr0]
          congr 1; ring
  refine ⟨fun t ht => (hbd t ht).1, ?_⟩
  have hcard : ((Ioc t0 (Tn n)).card : ℝ) ≤ (Tn n : ℝ) + 1 := by
    have : (Ioc t0 (Tn n)).card ≤ Tn n + 1 := by rw [Nat.card_Ioc]; omega
    exact_mod_cast this
  calc ∑ t ∈ Ioc t0 (Tn n), γ ^ t * ∫ ω, Kh K (h n) c (Zt ω t) * |Gam γ (Tn n) R ω t| ∂(law M c)
      ≤ ∑ t ∈ Ioc t0 (Tn n), (2 * C * (2 + BA) *
          (if (t : ℕ∞) ≤ T then γ ^ t * envE M c Bf Bm2 t else 0) + ρ n) := by
        refine Finset.sum_le_sum fun t htm => ?_
        have ht : (t : ℕ∞) ≤ T := Tn_le hobs n t (Finset.mem_Ioc.1 htm).2
        rw [if_pos ht]
        calc γ ^ t * ∫ ω, Kh K (h n) c (Zt ω t) * |Gam γ (Tn n) R ω t| ∂(law M c)
            ≤ γ ^ t * (2 * C * (2 + BA) * envE M c Bf Bm2 t + (γ ^ t)⁻¹ * ρ n) :=
              mul_le_mul_of_nonneg_left (hbd t htm).2 (pow_nonneg hγ.le t)
          _ = 2 * C * (2 + BA) * (γ ^ t * envE M c Bf Bm2 t) + ρ n := by
              rw [mul_add, ← mul_assoc (γ ^ t) (γ ^ t)⁻¹, mul_inv_cancel₀ (pow_pos hγ t).ne', one_mul]
              ring
    _ = ∑ t ∈ Ioc t0 (Tn n), 2 * C * (2 + BA) *
          (if (t : ℕ∞) ≤ T then γ ^ t * envE M c Bf Bm2 t else 0) +
          ((Ioc t0 (Tn n)).card : ℝ) * ρ n := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ε / 2 + ((Tn n : ℝ) + 1) * ρ n :=
        add_le_add (ht0 (Tn n)) (mul_le_mul_of_nonneg_right hcard (hρ0 n))
    _ ≤ ε := by linarith
theorem loc_bdd (hcond : Thm4Conditions M T γ c f K h Tn) (t : ℕ) (ht : (t : ℕ∞) ≤ T)
    (R : Resp) :
    ∃ C : ℝ, ∀ᶠ n in atTop,
      Integrable (fun ω => Kh K (h n) c (Zt ω t) * Gam γ (Tn n) R ω t ^ 2) (law M c) ∧
      ∫ ω, Kh K (h n) c (Zt ω t) ∂(law M c) ≤ C ∧
      ∫ ω, Kh K (h n) c (Zt ω t) * Gam γ (Tn n) R ω t ^ 2 ∂(law M c) ≤ C := by
  obtain ⟨hdisc, hA3, -, ⟨η, Bf, Bm2, henv⟩, hobs, hpos, hlim, -, hTinf⟩ := hcond
  have hK := henv.1
  have hη := henv.2.2.1
  have hγ := hdisc.1
  obtain ⟨C, hC0, hC⟩ := kernel_bdd hK
  obtain ⟨BA, hBA0, hBA⟩ := BA_bound hdisc
  obtain ⟨CR, hCR1, hCR⟩ := moment_bounds henv
  have hE0 := envE_nonneg henv t ht
  have htail : ∀ᶠ n in atTop, ∫⁻ ω, ENNReal.ofReal (Kh K (h n) c (Zt ω t)) *
      ‖Gam γ (Tn n) R ω t - retFrom T γ R t ω‖ₑ ^ 2 ∂(law M c) ≤ 1 := by
    rcases eq_top_or_lt_top T with hT | hT
    · subst hT
      have hTn : Tendsto Tn atTop atTop := hobs.2 rfl
      have hγ1 := hdisc.2.2 rfl
      have hr := (rate1 hpos hlim (hTinf rfl) hγ.le).const_mul
        (C * ((1 - γ)⁻¹ * (γ ^ t)⁻¹) ^ 2 * CR)
      rw [mul_zero] at hr
      filter_upwards [hTn.eventually_ge_atTop t, (tendsto_order.1 hr).2 1 one_pos] with n hn hn1
      refine (lint_tail2 hK hC hγ.le hγ1 (fun R t => (hCR R t le_top).2) (hpos n) (Tn n) t R).trans ?_
      have hg0 : 0 ≤ γ ^ (Tn n - t + 1) * (1 - γ)⁻¹ :=
        mul_nonneg (pow_nonneg hγ.le _) (inv_nonneg.2 (by linarith))
      rw [← ENNReal.ofReal_mul hg0, ← ENNReal.ofReal_mul hg0,
        ← ENNReal.ofReal_mul (div_nonneg hC0 (hpos n).le)]
      exact ENNReal.ofReal_le_one.2
        ((tail2_arith hγ hdisc.2.1 hγ1 hC0 (by linarith) (hpos n) (Tn n) t hn).trans hn1.le)
    · obtain ⟨k, rfl⟩ := ENat.ne_top_iff_exists.1 hT.ne
      refine Eventually.of_forall fun n => ?_
      have htk : t ≤ k := by exact_mod_cast ht
      have h0 : ∀ ω, Gam γ (Tn n) R ω t - retFrom (k : ℕ∞) γ R t ω = 0 := fun ω => by
        rw [hobs.1 k rfl n, Gam_eq_retFrom k R ω t htk, sub_self]
      simp [h0]
  have hX0 : 0 ≤ 2 * C * ((1 + BA ^ 2) * envE M c Bf Bm2 t) :=
    mul_nonneg (by linarith) (mul_nonneg (by positivity) hE0)
  have hB0 : 0 ≤ 2 * (2 * C * ((1 + BA ^ 2) * envE M c Bf Bm2 t)) + 2 := by linarith
  refine ⟨2 * C * envE M c Bf Bm2 t + (2 * (2 * C * ((1 + BA ^ 2) * envE M c Bf Bm2 t)) + 2), ?_⟩
  filter_upwards [(tendsto_order.1 hlim).2 η hη, htail] with n hn htn
  have hKm : Measurable (fun ω => ENNReal.ofReal (Kh K (h n) c (Zt ω t))) :=
    ENNReal.measurable_ofReal.comp ((measurable_Kh c hK.1.measurable (h n)).comp (measurable_Zt t))
  have hmain := int_KhV hK (hpos n) t (fun ω => Gam γ (Tn n) R ω t ^ 2)
    ((measurable_Gam γ (Tn n) R t).pow_const 2) (fun ω => sq_nonneg _) hB0 (by
      calc ∫⁻ ω, ENNReal.ofReal (Kh K (h n) c (Zt ω t)) * ENNReal.ofReal (Gam γ (Tn n) R ω t ^ 2)
            ∂(law M c)
          ≤ ∫⁻ ω, (2 * (ENNReal.ofReal (Kh K (h n) c (Zt ω t)) *
                ENNReal.ofReal (retFrom T γ R t ω ^ 2)) +
              2 * (ENNReal.ofReal (Kh K (h n) c (Zt ω t)) *
                ‖Gam γ (Tn n) R ω t - retFrom T γ R t ω‖ₑ ^ 2)) ∂(law M c) := by
            refine lintegral_mono fun ω => ?_
            calc ENNReal.ofReal (Kh K (h n) c (Zt ω t)) * ENNReal.ofReal (Gam γ (Tn n) R ω t ^ 2)
                ≤ ENNReal.ofReal (Kh K (h n) c (Zt ω t)) *
                    (2 * ENNReal.ofReal (retFrom T γ R t ω ^ 2) +
                      2 * ‖Gam γ (Tn n) R ω t - retFrom T γ R t ω‖ₑ ^ 2) := by
                  gcongr; exact sq_split _ _
              _ = _ := by ring
        _ = 2 * ∫⁻ ω, ENNReal.ofReal (Kh K (h n) c (Zt ω t)) *
                ENNReal.ofReal (retFrom T γ R t ω ^ 2) ∂(law M c) +
              2 * ∫⁻ ω, ENNReal.ofReal (Kh K (h n) c (Zt ω t)) *
                ‖Gam γ (Tn n) R ω t - retFrom T γ R t ω‖ₑ ^ 2 ∂(law M c) := by
            have m1 : Measurable (fun ω => ENNReal.ofReal (Kh K (h n) c (Zt ω t)) *
                ENNReal.ofReal (retFrom T γ R t ω ^ 2)) :=
              hKm.mul (ENNReal.measurable_ofReal.comp ((measurable_retFrom T γ R t).pow_const 2))
            have m2' : Measurable (fun ω => ENNReal.ofReal (Kh K (h n) c (Zt ω t)) *
                ‖Gam γ (Tn n) R ω t - retFrom T γ R t ω‖ₑ ^ 2) :=
              hKm.mul (((measurable_Gam γ (Tn n) R t).sub (measurable_retFrom T γ R t)).enorm.pow_const 2)
            have m3 : Measurable (fun ω => 2 * (ENNReal.ofReal (Kh K (h n) c (Zt ω t)) *
                ENNReal.ofReal (retFrom T γ R t ω ^ 2))) := measurable_const.mul m1
            rw [lintegral_add_left m3, lintegral_const_mul _ m1, lintegral_const_mul _ m2']
        _ ≤ 2 * (ENNReal.ofReal (2 * C) * (ENNReal.ofReal (1 + BA ^ 2) *
              ∫⁻ ω, ENNReal.ofReal (Bm2 t (St ω t) * Bf t (St ω t)) ∂(law M c))) + 2 * 1 := by
            gcongr
            exact lint_ret2 hdisc hA3 henv hBA0 hBA t ht hC (hpos n) hn.le R
        _ = ENNReal.ofReal (2 * (2 * C * ((1 + BA ^ 2) * envE M c Bf Bm2 t)) + 2) := by
            have h1 : (0 : ℝ) ≤ 1 + BA ^ 2 := by positivity
            have h2 : (0 : ℝ) ≤ 2 * C := by linarith
            rw [lint_envE henv hγ t ht, ← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul h2,
              ENNReal.ofReal_add (mul_nonneg zero_le_two hX0) zero_le_two,
              ENNReal.ofReal_mul (zero_le_two : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat, mul_one])
  refine ⟨hmain.1, ?_, ?_⟩
  · have := int_Kh_le hA3 henv hγ t ht hC0 hC (hpos n) hn.le
    linarith
  · have := hmain.2
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * C) hE0]
end Theorems
end LOC
end G2
end DynThreshRD
end
end
end
end
section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology
noncomputable section
namespace DynThreshRD
namespace G2
theorem ae_At : type_of% @LOC.ae_At := @LOC.ae_At
section
variable {M : Model} {T : ℕ∞} {γ c : ℝ} {f : (t : ℕ) → PHist t → ℝ → ℝ} {K : ℝ → ℝ}
  {h : ℕ → ℝ} {Tn : ℕ → ℕ}
theorem loc_run : type_of% @LOC.loc_run := @LOC.loc_run
theorem loc_resp : type_of% @LOC.loc_resp := @LOC.loc_resp
theorem loc_bdd : type_of% @LOC.loc_bdd := @LOC.loc_bdd
theorem loc_tail_run : type_of% @LOC.loc_tail_run := @LOC.loc_tail_run
theorem loc_tail_resp : type_of% @LOC.loc_tail_resp := @LOC.loc_tail_resp
theorem summable_pt : type_of% @LOC.summable_pt := @LOC.summable_pt
theorem summable_qt : type_of% @LOC.summable_qt := @LOC.summable_qt
theorem Fdens_pos : type_of% @LOC.Fdens_pos := @LOC.Fdens_pos
theorem gradSum_eq : type_of% @LOC.gradSum_eq := @LOC.gradSum_eq
theorem tauR_eq : type_of% @LOC.tauR_eq := @LOC.tauR_eq
theorem gradSum_A_pos : type_of% @LOC.gradSum_A_pos := @LOC.gradSum_A_pos
end
end G2
end DynThreshRD
end
end
section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Finset Matrix Set
open scoped ENNReal Topology
noncomputable section
namespace DynThreshRD
namespace G2
namespace FWL
theorem kernel_bdd (K : ℝ → ℝ) (hK : KernelOK K) : ∃ Kmax : ℝ, 0 < Kmax ∧ ∀ u, K u ≤ Kmax := by
  obtain ⟨hc, hnn, hsupp, -⟩ := hK
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max B 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun u => ?_⟩
  by_cases hu : 1 < |u|
  · rw [hsupp u hu]; exact le_trans zero_le_one (le_max_right _ _)
  · have hmem : u ∈ Icc (-1 : ℝ) 1 := by
      push Not at hu; exact ⟨by linarith [neg_abs_le u], le_trans (le_abs_self u) hu⟩
    have := hB u hmem
    rw [Real.norm_eq_abs] at this
    exact le_trans (le_abs_self _) (le_trans this (le_max_left _ _))
lemma int_pos_of_lb (g : ℝ → ℝ) (hg : Continuous g) (hnn : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ g u)
    (p q ε : ℝ) (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ 1) (hε : 0 < ε)
    (hlb : ∀ u ∈ Icc p q, ε ≤ g u) : 0 < ∫ u in (0 : ℝ)..1, g u := by
  have h1 : (∫ u in p..q, g u) ≤ ∫ u in (0 : ℝ)..1, g u := by
    apply intervalIntegral.integral_mono_interval hp hpq.le hq
    · refine (ae_restrict_mem measurableSet_Ioc).mono fun u hu => ?_
      exact hnn u ⟨hu.1.le, hu.2⟩
    · exact hg.intervalIntegrable _ _
  have h2 : (∫ _u in p..q, ε) ≤ ∫ u in p..q, g u :=
    intervalIntegral.integral_mono_on hpq.le intervalIntegrable_const
      (hg.intervalIntegrable _ _) hlb
  have h3 : (∫ _u in p..q, ε) = (q - p) * ε := by simp
  have : 0 < (q - p) * ε := mul_pos (by linarith) hε
  linarith
lemma K_interval (K : ℝ → ℝ) (hK : KernelOK K) :
    ∃ p q δ : ℝ, 0 ≤ p ∧ p < q ∧ q ≤ 1 ∧ 0 < δ ∧ ∀ u ∈ Icc p q, δ ≤ K u := by
  obtain ⟨hc, hnn, -, u0, hu0, hne⟩ := hK
  have hpos : 0 < K u0 := lt_of_le_of_ne (hnn u0) (Ne.symm hne)
  obtain ⟨d, hd, hball⟩ := Metric.continuousAt_iff.mp hc.continuousAt (K u0 / 2) (by linarith)
  refine ⟨max 0 (u0 - d / 2), min 1 (u0 + d / 2), K u0 / 2, le_max_left _ _, ?_, min_le_left _ _,
    by linarith, ?_⟩
  · rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨one_pos, by linarith [hu0.1]⟩, by linarith [hu0.2], by linarith⟩
  · intro u hu
    have h1 : u0 - d / 2 ≤ u := le_trans (le_max_right _ _) hu.1
    have h2 : u ≤ u0 + d / 2 := le_trans hu.2 (min_le_right _ _)
    have hdist : dist u u0 < d := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    have := hball hdist
    rw [Real.dist_eq, abs_lt] at this
    linarith [this.1]
theorem kappa_pos (K : ℝ → ℝ) (hK : KernelOK K) :
    0 < kappa K 0 ∧ 0 < kappa K 0 * kappa K 2 - kappa K 1 ^ 2 := by
  obtain ⟨p, q, δ, hp, hpq, hq, hδ, hlb⟩ := K_interval K hK
  have hc := hK.1
  have hnn := hK.2.1
  have hk0 : 0 < kappa K 0 := by
    unfold kappa
    apply int_pos_of_lb (fun u => u ^ 0 * K u) (by fun_prop) (fun u _ => by simp [hnn u])
      p q δ hp hpq hq hδ (fun u hu => by simpa using hlb u hu)
  refine ⟨hk0, ?_⟩
  set m := kappa K 1 / kappa K 0 with hm
  have hint : (∫ u in (0 : ℝ)..1, (u - m) ^ 2 * K u) =
      kappa K 2 - 2 * m * kappa K 1 + m ^ 2 * kappa K 0 := by
    have e : ∀ u : ℝ, (u - m) ^ 2 * K u =
        (u ^ 2 * K u - 2 * m * (u ^ 1 * K u)) + m ^ 2 * (u ^ 0 * K u) := by
      intro u; ring
    simp_rw [e]
    unfold kappa
    rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hpos : 0 < ∫ u in (0 : ℝ)..1, (u - m) ^ 2 * K u := by
    set mid := (p + q) / 2
    set d := (q - p) / 4
    have hd : 0 < d := by simp only [d]; linarith
    by_cases hmm : m ≤ mid
    · apply int_pos_of_lb (fun u => (u - m) ^ 2 * K u) (by fun_prop)
        (fun u _ => mul_nonneg (sq_nonneg _) (hnn u)) (mid + d) q (d ^ 2 * δ)
        (by simp only [mid, d]; linarith) (by simp only [mid, d]; linarith) hq
        (by positivity)
      intro u hu
      have hu' : u ∈ Icc p q := ⟨by simp only [mid, d] at hu; linarith [hu.1], hu.2⟩
      have h1 : d ≤ u - m := by linarith [hu.1]
      have h2 : d ^ 2 ≤ (u - m) ^ 2 := by nlinarith
      have := hlb u hu'
      nlinarith [sq_nonneg d]
    · push Not at hmm
      apply int_pos_of_lb (fun u => (u - m) ^ 2 * K u) (by fun_prop)
        (fun u _ => mul_nonneg (sq_nonneg _) (hnn u)) p (mid - d) (d ^ 2 * δ)
        hp (by simp only [mid, d]; linarith) (by simp only [mid, d]; linarith)
        (by positivity)
      intro u hu
      have hu' : u ∈ Icc p q := ⟨hu.1, by simp only [mid, d] at hu; linarith [hu.2]⟩
      have h1 : d ≤ m - u := by linarith [hu.2]
      have h2 : d ^ 2 ≤ (u - m) ^ 2 := by nlinarith
      have := hlb u hu'
      nlinarith [sq_nonneg d]
  rw [hint] at hpos
  have : kappa K 0 * kappa K 2 - kappa K 1 ^ 2 =
      kappa K 0 * (kappa K 2 - 2 * m * kappa K 1 + m ^ 2 * kappa K 0) := by
    rw [hm]; field_simp; ring
  rw [this]; exact mul_pos hk0 hpos
theorem Mlim_det (K : ℝ → ℝ) (hK : KernelOK K) : IsUnit (Mlim K).det := by
  obtain ⟨h0, hD⟩ := kappa_pos K hK
  rw [isUnit_iff_ne_zero]
  have : (Mlim K).det = (kappa K 0 * kappa K 2 - kappa K 1 ^ 2) ^ 2 / (2 * kappa K 0) := by
    unfold Mlim
    rw [Matrix.det_fin_three]
    simp [Matrix.vecMulVec_apply]
    field_simp
    ring
  rw [this]; positivity
theorem Mlim_inv_w (K : ℝ → ℝ) (hK : KernelOK K) :
    (Mlim K)⁻¹ *ᵥ ![kappa K 0 / 2, kappa K 1, kappa K 1 / 2] = ![1, 0, 0] := by
  obtain ⟨h0, -⟩ := kappa_pos K hK
  have hw : ![kappa K 0 / 2, kappa K 1, kappa K 1 / 2] = Mlim K *ᵥ ![1, 0, 0] := by
    unfold Mlim
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.vecMulVec_apply] <;>
      field_simp <;> ring
  rw [hw, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (Mlim_det K hK), Matrix.one_mulVec]
section CoreSec
open Finset Matrix
section core
variable {I Tt : Type*} [Fintype I] [Fintype Tt]
lemma sum_sq_decomp (w a : I → ℝ) (d : ℝ) (ha : ∑ i, w i * a i = 0) :
    ∑ i, w i * (a i + d) ^ 2 = ∑ i, w i * a i ^ 2 + (∑ i, w i) * d ^ 2 := by
  have e : ∀ i, w i * (a i + d) ^ 2 = w i * a i ^ 2 + 2 * d * (w i * a i) + d ^ 2 * w i := by
    intro i; ring
  simp_rw [e, Finset.sum_add_distrib, ← Finset.mul_sum, ha]; ring
lemma sum3_swap (F : I → Tt → Fin 3 → ℝ) :
    ∑ i, ∑ t, ∑ k, F i t k = ∑ k, ∑ i, ∑ t, F i t k := by
  calc ∑ i, ∑ t, ∑ k, F i t k = ∑ i, ∑ k, ∑ t, F i t k := by
        congr 1; ext i; exact Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ t, F i t k := Finset.sum_comm
lemma wsum_center (w y : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∑ i, w i * (y i - (∑ j, w j * y j) / ∑ j, w j) = 0 := by
  by_cases hW : ∑ j, w j = 0
  · have hz : ∀ i, w i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hw j)).mp hW i (Finset.mem_univ i)
    simp [hz]
  · have e : ∀ i, w i * (y i - (∑ j, w j * y j) / ∑ j, w j) =
        w i * y i - ((∑ j, w j * y j) / ∑ j, w j) * w i := by intro i; ring
    simp_rw [e, Finset.sum_sub_distrib, ← Finset.mul_sum]
    field_simp; ring
lemma dot_center (w : I → ℝ) (X : I → Fin 3 → ℝ) (Xb : Fin 3 → ℝ)
    (hXb : ∀ k, ∑ i, w i * (X i k - Xb k) = 0) (ψ : Fin 3 → ℝ) :
    ∑ i, w i * (ψ ⬝ᵥ (X i - Xb)) = 0 := by
  have : ∀ i, w i * (ψ ⬝ᵥ (X i - Xb)) = ∑ k, ψ k * (w i * (X i k - Xb k)) := by
    intro i; simp only [dotProduct, Pi.sub_apply, Finset.mul_sum]; congr 1; ext k; ring
  rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_comm]
  simp [← Finset.mul_sum, hXb]
theorem wls_core (w : I → Tt → ℝ) (hw : ∀ i t, 0 ≤ w i t) (X : I → Tt → Fin 3 → ℝ)
    (Xb : Tt → Fin 3 → ℝ) (hXb : ∀ t k, ∑ i, w i t * (X i t k - Xb t k) = 0)
    (y : I → Tt → ℝ) (ψs : Fin 3 → ℝ)
    (hnorm : ∀ k, ∑ i, ∑ t, w i t * (X i t k - Xb t k) * (y i t - ψs ⬝ᵥ (X i t - Xb t)) = 0)
    (hpd : ∀ v : Fin 3 → ℝ, (∀ i t, w i t * (v ⬝ᵥ (X i t - Xb t)) = 0) → v = 0) :
    (∀ (ψ : Fin 3 → ℝ) (α α' : Tt → ℝ), (∀ t, (∑ i, w i t) ≠ 0 → α t = α' t) →
      ∑ i, ∑ t, w i t * (y i t - ψ ⬝ᵥ X i t - α t) ^ 2 =
        ∑ i, ∑ t, w i t * (y i t - ψ ⬝ᵥ X i t - α' t) ^ 2) ∧
    (∀ (ψ : Fin 3 → ℝ) (α : Tt → ℝ),
      ∑ i, ∑ t, w i t * (y i t - ψs ⬝ᵥ X i t -
          ((∑ j, w j t * y j t) / (∑ j, w j t) - ψs ⬝ᵥ Xb t)) ^ 2 ≤
        ∑ i, ∑ t, w i t * (y i t - ψ ⬝ᵥ X i t - α t) ^ 2) ∧
    (∀ (ψ : Fin 3 → ℝ) (α : Tt → ℝ),
      ∑ i, ∑ t, w i t * (y i t - ψ ⬝ᵥ X i t - α t) ^ 2 ≤
        ∑ i, ∑ t, w i t * (y i t - ψs ⬝ᵥ X i t -
          ((∑ j, w j t * y j t) / (∑ j, w j t) - ψs ⬝ᵥ Xb t)) ^ 2 →
      ψ = ψs ∧ ∀ t, (∑ i, w i t) ≠ 0 →
        α t = (∑ j, w j t * y j t) / (∑ j, w j t) - ψs ⬝ᵥ Xb t) := by
  set yb : Tt → ℝ := fun t => (∑ j, w j t * y j t) / (∑ j, w j t) with hyb
  set G : (Fin 3 → ℝ) → (Tt → ℝ) → ℝ :=
    fun ψ α => ∑ i, ∑ t, w i t * (y i t - ψ ⬝ᵥ X i t - α t) ^ 2 with hG
  set P : (Fin 3 → ℝ) → ℝ :=
    fun ψ => ∑ i, ∑ t, w i t * ((y i t - yb t) - ψ ⬝ᵥ (X i t - Xb t)) ^ 2 with hP
  have step1 : ∀ ψ α, G ψ α = P ψ + ∑ t, (∑ i, w i t) * (yb t - ψ ⬝ᵥ Xb t - α t) ^ 2 := by
    intro ψ α
    simp only [hG, hP]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun i t =>
      w i t * ((y i t - yb t) - ψ ⬝ᵥ (X i t - Xb t)) ^ 2), ← Finset.sum_add_distrib]
    congr 1; ext t
    have e : ∀ i, y i t - ψ ⬝ᵥ X i t - α t =
        ((y i t - yb t) - ψ ⬝ᵥ (X i t - Xb t)) + (yb t - ψ ⬝ᵥ Xb t - α t) := by
      intro i; rw [dotProduct_sub]; ring
    simp_rw [e]
    apply sum_sq_decomp
    have e2 : ∀ i, w i t * ((y i t - yb t) - ψ ⬝ᵥ (X i t - Xb t)) =
        w i t * (y i t - yb t) - w i t * (ψ ⬝ᵥ (X i t - Xb t)) := by intro i; ring
    simp_rw [e2, Finset.sum_sub_distrib]
    rw [dot_center (fun i => w i t) (fun i => X i t) (Xb t) (hXb t) ψ]
    simp only [hyb]
    rw [wsum_center (fun i => w i t) (fun i => y i t) (fun i => hw i t)]; ring
  have hck : ∀ k, ∑ i, ∑ t, w i t * (X i t k - Xb t k) *
      ((y i t - yb t) - ψs ⬝ᵥ (X i t - Xb t)) = 0 := by
    intro k
    have e : ∀ i t, w i t * (X i t k - Xb t k) * ((y i t - yb t) - ψs ⬝ᵥ (X i t - Xb t)) =
        w i t * (X i t k - Xb t k) * (y i t - ψs ⬝ᵥ (X i t - Xb t)) -
          yb t * (w i t * (X i t k - Xb t k)) := by intro i t; ring
    simp_rw [e, Finset.sum_sub_distrib, hnorm k]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, hXb]
  have step2 : ∀ ψ, P ψ = P ψs + ∑ i, ∑ t, w i t * ((ψ - ψs) ⬝ᵥ (X i t - Xb t)) ^ 2 := by
    intro ψ
    simp only [hP]
    set v := ψ - ψs
    have e : ∀ i t, w i t * ((y i t - yb t) - ψ ⬝ᵥ (X i t - Xb t)) ^ 2 =
        w i t * ((y i t - yb t) - ψs ⬝ᵥ (X i t - Xb t)) ^ 2 -
          2 * (w i t * ((y i t - yb t) - ψs ⬝ᵥ (X i t - Xb t)) * (v ⬝ᵥ (X i t - Xb t))) +
          w i t * (v ⬝ᵥ (X i t - Xb t)) ^ 2 := by
      intro i t
      have : ψ ⬝ᵥ (X i t - Xb t) = ψs ⬝ᵥ (X i t - Xb t) + v ⬝ᵥ (X i t - Xb t) := by
        simp only [v, sub_dotProduct]; ring
      rw [this]; ring
    simp_rw [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hcross : ∑ i, ∑ t, w i t * ((y i t - yb t) - ψs ⬝ᵥ (X i t - Xb t)) *
        (v ⬝ᵥ (X i t - Xb t)) = 0 := by
      have e3 : ∀ i t, w i t * ((y i t - yb t) - ψs ⬝ᵥ (X i t - Xb t)) *
          (v ⬝ᵥ (X i t - Xb t)) = ∑ k, v k * (w i t * (X i t k - Xb t k) *
            ((y i t - yb t) - ψs ⬝ᵥ (X i t - Xb t))) := by
        intro i t
        simp only [dotProduct, Pi.sub_apply]
        rw [Finset.mul_sum]; congr 1; ext k; ring
      simp_rw [e3]
      rw [sum3_swap (fun i t k => v k * (w i t * (X i t k - Xb t k) *
            ((y i t - yb t) - ψs ⬝ᵥ (X i t - Xb t))))]
      refine Finset.sum_eq_zero fun k _ => ?_
      simp_rw [← Finset.mul_sum]; rw [hck k, mul_zero]
    rw [hcross]; ring
  have Qnn : ∀ v : Fin 3 → ℝ, 0 ≤ ∑ i, ∑ t, w i t * (v ⬝ᵥ (X i t - Xb t)) ^ 2 :=
    fun v => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun t _ =>
      mul_nonneg (hw i t) (sq_nonneg _)
  have Snn : ∀ (ψ : Fin 3 → ℝ) (α : Tt → ℝ), 0 ≤ ∑ t, (∑ i, w i t) * (yb t - ψ ⬝ᵥ Xb t - α t) ^ 2 :=
    fun _ _ => Finset.sum_nonneg fun t _ =>
      mul_nonneg (Finset.sum_nonneg fun i _ => hw i t) (sq_nonneg _)
  have hmin : G ψs (fun t => yb t - ψs ⬝ᵥ Xb t) = P ψs := by
    rw [step1]; simp
  refine ⟨?_, ?_, ?_⟩
  · intro ψ α α' hαα'
    show G ψ α = G ψ α'
    rw [step1, step1]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hW : ∑ i, w i t = 0
    · rw [hW]; ring
    · rw [hαα' t hW]
  · intro ψ α
    show G ψs (fun t => yb t - ψs ⬝ᵥ Xb t) ≤ G ψ α
    rw [hmin, step1, step2 ψ]
    linarith [Qnn (ψ - ψs), Snn ψ α]
  · intro ψ α hle
    change G ψ α ≤ G ψs (fun t => yb t - ψs ⬝ᵥ Xb t) at hle
    rw [hmin, step1, step2 ψ] at hle
    have hQ := Qnn (ψ - ψs)
    have hS := Snn ψ α
    have hQ0 : ∑ i, ∑ t, w i t * ((ψ - ψs) ⬝ᵥ (X i t - Xb t)) ^ 2 = 0 := by linarith
    have hS0 : ∑ t, (∑ i, w i t) * (yb t - ψ ⬝ᵥ Xb t - α t) ^ 2 = 0 := by linarith
    have hv : ψ - ψs = 0 := by
      apply hpd
      intro i t
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun t _ =>
        mul_nonneg (hw i t) (sq_nonneg _))).mp hQ0 i (Finset.mem_univ i)
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ =>
        mul_nonneg (hw i t) (sq_nonneg _))).mp h1 t (Finset.mem_univ t)
      rcases mul_eq_zero.mp h2 with h | h
      · rw [h, zero_mul]
      · rw [pow_eq_zero_iff (by norm_num)] at h; rw [h, mul_zero]
    have hψ : ψ = ψs := sub_eq_zero.mp hv
    refine ⟨hψ, fun t hW => ?_⟩
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ =>
      mul_nonneg (Finset.sum_nonneg fun i _ => hw i t) (sq_nonneg _))).mp hS0 t
        (Finset.mem_univ t)
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h hW
    · rw [pow_eq_zero_iff (by norm_num), hψ] at h
      show α t = yb t - ψs ⬝ᵥ Xb t
      linarith
end core
section app
def wF (γ c : ℝ) (K : ℝ → ℝ) (h : ℝ) (Tn : ℕ) {n : ℕ} (D : Sample n) (i : Fin n)
    (t : Fin (Tn + 1)) : ℝ :=
  γ ^ (t : ℕ) * Kh K h c (Zt (D i) t)
lemma kw_nonneg (K : ℝ → ℝ) (hK : ∀ u, 0 ≤ K u) (h c : ℝ) (z : EReal) : 0 ≤ kw K h c z := by
  unfold kw; split_ifs
  · exact le_rfl
  · exact hK _
lemma Kh_nonneg (K : ℝ → ℝ) (hK : ∀ u, 0 ≤ K u) (h c : ℝ) (hh : 0 < h) (z : EReal) :
    0 ≤ Kh K h c z := div_nonneg (kw_nonneg K hK h c z) hh.le
lemma Memp_mulVec (γ c : ℝ) (K : ℝ → ℝ) (h : ℝ) (Tn n : ℕ) (D : Sample n) (u : Fin 3 → ℝ)
    (k : Fin 3) :
    (Memp γ c K h Tn D *ᵥ u) k = (1 / (n : ℝ)) * ∑ i, ∑ t : Fin (Tn + 1),
      wF γ c K h Tn D i t * (Xreg h c (D i) t k - Xbar c K h D t k) *
        (u ⬝ᵥ (Xreg h c (D i) t - Xbar c K h D t)) := by
  simp only [Matrix.mulVec, dotProduct, Memp, wF, Finset.sum_range, Pi.sub_apply]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [← sum3_swap]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ =>
    Finset.sum_congr rfl fun l _ => ?_
  ring
lemma vemp_eq (γ c : ℝ) (K : ℝ → ℝ) (h : ℝ) (Tn n : ℕ) (R : Resp) (D : Sample n) (k : Fin 3) :
    vemp γ c K h Tn R D k = (1 / (n : ℝ)) * ∑ i, ∑ t : Fin (Tn + 1),
      wF γ c K h Tn D i t * (Xreg h c (D i) t k - Xbar c K h D t k) * Gam γ Tn R (D i) t := by
  simp only [vemp, wF, Finset.sum_range]
lemma Xbar_center (γ c : ℝ) (K : ℝ → ℝ) (hK : ∀ u, 0 ≤ K u) (h : ℝ) (hh : 0 < h) (Tn n : ℕ)
    (D : Sample n) (t : Fin (Tn + 1)) (k : Fin 3) :
    ∑ i, wF γ c K h Tn D i t * (Xreg h c (D i) t k - Xbar c K h D t k) = 0 := by
  simp only [wF]
  have e : ∀ i, γ ^ (t : ℕ) * Kh K h c (Zt (D i) t) * (Xreg h c (D i) t k - Xbar c K h D t k) =
      γ ^ (t : ℕ) * (Kh K h c (Zt (D i) t) * Xreg h c (D i) t k -
        Xbar c K h D t k * Kh K h c (Zt (D i) t)) := by intro i; ring
  simp_rw [e, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  by_cases hS : ∑ i, Kh K h c (Zt (D i) t) = 0
  · have hz : ∀ i, Kh K h c (Zt (D i) t) = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Kh_nonneg K hK h c hh _)).mp hS i
        (Finset.mem_univ i)
    simp [hz]
  · have hn : (n : ℝ) ≠ 0 := by
      rintro hn0
      have : n = 0 := by exact_mod_cast hn0
      subst this; simp at hS
    simp only [Xbar]
    rw [mul_div_mul_left _ _ (one_div_ne_zero hn)]
    field_simp
    ring
theorem fwl_emp (γ c : ℝ) (K : ℝ → ℝ) (h : ℝ) (Tn n : ℕ) (R : Resp) (D : Sample n)
    (hγ : 0 < γ) (hh : 0 < h) (hK : ∀ u, 0 ≤ K u)
    (hdet : IsUnit (Memp γ c K h Tn D).det) :
    tauHat γ c K h Tn R D = ((Memp γ c K h Tn D)⁻¹ *ᵥ vemp γ c K h Tn R D) 0 := by
  set Mm := Memp γ c K h Tn D with hMm
  set ψs := Mm⁻¹ *ᵥ vemp γ c K h Tn R D with hψs
  have hn : (n : ℝ) ≠ 0 := by
    rintro hn0
    have : n = 0 := by exact_mod_cast hn0
    subst this
    have : Mm = 0 := by ext k l; simp [hMm, Memp]
    rw [this] at hdet
    simp at hdet
  have hn' : (0 : ℝ) < n := lt_of_le_of_ne (Nat.cast_nonneg n) (Ne.symm hn)
  set w := wF γ c K h Tn D with hwdef
  set X : Fin n → Fin (Tn + 1) → Fin 3 → ℝ := fun i t => Xreg h c (D i) t with hX
  set Xb : Fin (Tn + 1) → Fin 3 → ℝ := fun t => Xbar c K h D t with hXbd
  set y : Fin n → Fin (Tn + 1) → ℝ := fun i t => Gam γ Tn R (D i) t with hy
  have hw : ∀ i t, 0 ≤ w i t := fun i t =>
    mul_nonneg (pow_nonneg hγ.le _) (Kh_nonneg K hK h c hh _)
  have hXb : ∀ t k, ∑ i, w i t * (X i t k - Xb t k) = 0 := fun t k =>
    Xbar_center γ c K hK h hh Tn n D t k
  have hMψ : Mm *ᵥ ψs = vemp γ c K h Tn R D := by
    rw [hψs, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hnorm : ∀ k, ∑ i, ∑ t, w i t * (X i t k - Xb t k) * (y i t - ψs ⬝ᵥ (X i t - Xb t)) = 0 := by
    intro k
    have h1 := congrFun hMψ k
    rw [hMm, Memp_mulVec, vemp_eq] at h1
    have hS : (∑ i, ∑ t, w i t * (X i t k - Xb t k) * (ψs ⬝ᵥ (X i t - Xb t))) =
        ∑ i, ∑ t, w i t * (X i t k - Xb t k) * y i t :=
      mul_left_cancel₀ (one_div_ne_zero hn) h1
    have e : (∑ i, ∑ t, w i t * (X i t k - Xb t k) * (y i t - ψs ⬝ᵥ (X i t - Xb t))) =
        (∑ i, ∑ t, w i t * (X i t k - Xb t k) * y i t) -
          ∑ i, ∑ t, w i t * (X i t k - Xb t k) * (ψs ⬝ᵥ (X i t - Xb t)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      ring
    rw [e, hS, sub_self]
  have hpd : ∀ v : Fin 3 → ℝ, (∀ i t, w i t * (v ⬝ᵥ (X i t - Xb t)) = 0) → v = 0 := by
    intro v hv
    have hMv : Mm *ᵥ v = 0 := by
      ext k
      rw [hMm, Memp_mulVec]
      simp only [Pi.zero_apply]
      have : ∀ i t, wF γ c K h Tn D i t * (Xreg h c (D i) t k - Xbar c K h D t k) *
          (v ⬝ᵥ (Xreg h c (D i) t - Xbar c K h D t)) = 0 := by
        intro i t
        have := hv i t
        simp only [hwdef, hX, hXbd] at this
        rw [mul_comm (wF γ c K h Tn D i t) _, mul_assoc, this, mul_zero]
      rw [Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun t _ => this i t)), mul_zero]
    calc v = Mm⁻¹ *ᵥ (Mm *ᵥ v) := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      _ = 0 := by rw [hMv, Matrix.mulVec_zero]
  obtain ⟨hA, hB, hC⟩ := wls_core w hw X Xb hXb y ψs hnorm hpd
  set G : (Fin 3 → ℝ) → (Fin (Tn + 1) → ℝ) → ℝ :=
    fun ψ α => ∑ i, ∑ t, w i t * (y i t - ψ ⬝ᵥ X i t - α t) ^ 2 with hG
  set αs : Fin (Tn + 1) → ℝ := fun t => (∑ j, w j t * y j t) / (∑ j, w j t) - ψs ⬝ᵥ Xb t
  set ψof : LLRParam Tn → (Fin 3 → ℝ) := fun θ => ![θ.1, h * θ.2.2.1, h * θ.2.2.2] with hψof
  set F := llrObj γ c K h Tn R D with hF
  have hFG : ∀ θ, F θ = (h / n) * G (ψof θ) θ.2.1 := by
    intro θ
    simp only [hF, llrObj, hG, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_
    simp only [hwdef, wF, hy, hX, hψof, Kh, llrResid, Xreg, Ut, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    field_simp
    ring
  set α0 : Fin (Tn + 1) → ℝ := fun t => if (∑ i, w i t) ≠ 0 then αs t else 0 with hα0
  set θs : LLRParam Tn := (ψs 0, α0, ψs 1 / h, ψs 2 / h) with hθs
  have hψθs : ψof θs = ψs := by
    ext j; fin_cases j <;> simp [hψof, hθs] <;> field_simp
  have hGα0 : G ψs α0 = G ψs αs := by
    apply hA; intro t ht; simp [hα0, ht]
  have hhn : 0 < h / n := div_pos hh hn'
  have hminθs : IsMinOf F θs := by
    intro θ'
    rw [hFG, hFG, hψθs, hGα0]
    exact mul_le_mul_of_nonneg_left (hB _ _) hhn.le
  have hcharθ : ∀ θ', IsMinOf F θ' → ψof θ' = ψs ∧
      ∀ t, (∑ i, w i t) ≠ 0 → θ'.2.1 t = αs t := by
    intro θ' hθ'
    have h1 := hθ' θs
    rw [hFG, hFG, hψθs, hGα0] at h1
    exact hC _ _ (le_of_mul_le_mul_left h1 hhn)
  have hmem : θs ∈ minNormArgmin F := by
    refine ⟨hminθs, fun θ' hθ' => ?_⟩
    obtain ⟨hψ', hα'⟩ := hcharθ θ' hθ'
    have e0 : θ'.1 = ψs 0 := by
      have := congrFun hψ' 0; simpa [hψof] using this
    have e1 : θ'.2.2.1 = ψs 1 / h := by
      have := congrFun hψ' 1; simp [hψof] at this; rw [← this]; field_simp
    have e2 : θ'.2.2.2 = ψs 2 / h := by
      have := congrFun hψ' 2; simp [hψof] at this; rw [← this]; field_simp
    simp only [sqNorm, hθs, e0, e1, e2]
    have : ∑ t, α0 t ^ 2 ≤ ∑ t, θ'.2.1 t ^ 2 := by
      apply Finset.sum_le_sum; intro t _
      by_cases ht : (∑ i, w i t) ≠ 0
      · simp [hα0, ht, hα' t ht]
      · have h0 : α0 t = 0 := by simp only [hα0]; exact if_neg ht
        rw [h0]; nlinarith [sq_nonneg (θ'.2.1 t)]
    linarith
  have hne : (minNormArgmin F).Nonempty := ⟨θs, hmem⟩
  have hsel : selParam (minNormArgmin F) ∈ minNormArgmin F := by
    unfold selParam; rw [dif_pos hne]; exact hne.some_mem
  have := (hcharθ _ hsel.1).1
  show (selParam (minNormArgmin F)).1 = ψs 0
  have h0 := congrFun this 0
  simpa [hψof] using h0
end app
end CoreSec
end FWL
end G2
end DynThreshRD
end
end
section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Finset Matrix
open scoped ENNReal Topology
noncomputable section
namespace DynThreshRD
namespace G2
theorem fwl_emp : type_of% @FWL.fwl_emp := @FWL.fwl_emp
theorem kappa_pos : type_of% @FWL.kappa_pos := @FWL.kappa_pos
theorem Mlim_det : type_of% @FWL.Mlim_det := @FWL.Mlim_det
theorem Mlim_inv_w : type_of% @FWL.Mlim_inv_w := @FWL.Mlim_inv_w
theorem kernel_bdd : type_of% @FWL.kernel_bdd := @FWL.kernel_bdd
end G2
end DynThreshRD
end
end
section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology
noncomputable section
namespace DynThreshRD
namespace G2
namespace CONC
section generic
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
theorem cip_map {ι : Type*} [Fintype ι] (X : ι → ∀ n, Ω n → ℝ) (x : ι → ℝ)
    (hX : ∀ i, ConvInProb μ (X i) (x i)) (g : (ι → ℝ) → ℝ) (hg : ContinuousAt g x) :
    ConvInProb μ (fun n ω => g (fun i => X i n ω)) (g x) := by
  intro ε hε
  obtain ⟨δ, hδ, hδg⟩ := Metric.continuousAt_iff.1 hg ε hε
  have hsub : ∀ n, {ω | ε ≤ |g (fun i => X i n ω) - g x|} ⊆
      ⋃ i, {ω | δ / 2 ≤ |X i n ω - x i|} := by
    intro n ω hω
    by_contra hcon
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hcon
    have hd : dist (fun i => X i n ω) x < δ := by
      refine lt_of_le_of_lt ((dist_pi_le_iff (by linarith)).2 fun i => ?_) (by linarith : δ / 2 < δ)
      rw [Real.dist_eq]; exact (hcon i).le
    have := hδg hd
    rw [Real.dist_eq] at this
    exact absurd hω (by simp only [Set.mem_ofPred_eq, not_le]; exact this)
  have hlim : Tendsto (fun n => ∑ i, μ n {ω | δ / 2 ≤ |X i n ω - x i|}) atTop (𝓝 0) := by
    rw [show (0 : ℝ≥0∞) = ∑ _i : ι, 0 by simp]
    exact tendsto_finsetSum _ fun i _ => hX i (δ / 2) (by linarith)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le)
    fun n => (measure_mono (hsub n)).trans (measure_iUnion_fintype_le _ _)
theorem cip_const (x : ℝ) : ConvInProb μ (fun _ _ => x) x := by
  intro ε hε
  simp only [sub_self, abs_zero]
  simp [not_le.mpr hε]
theorem cip_congr {X Y : ∀ n, Ω n → ℝ} {x : ℝ} (hY : ConvInProb μ Y x)
    (hXY : Tendsto (fun n => μ n {ω | X n ω ≠ Y n ω}) atTop (𝓝 0)) : ConvInProb μ X x := by
  intro ε hε
  have hsub : ∀ n, {ω | ε ≤ |X n ω - x|} ⊆ {ω | X n ω ≠ Y n ω} ∪ {ω | ε ≤ |Y n ω - x|} := by
    intro n ω hω
    by_cases h : X n ω = Y n ω
    · right; simpa [Set.mem_ofPred_eq, ← h] using hω
    · left; exact h
  have := hXY.add (hY ε hε)
  rw [add_zero] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this (fun _ => bot_le)
    fun n => (measure_mono (hsub n)).trans (measure_union_le _ _)
theorem cip_of_abs_le {X Z : ∀ n, Ω n → ℝ} (hZ : ConvInProb μ Z 0)
    (hle : ∀ n ω, |X n ω| ≤ Z n ω) : ConvInProb μ X 0 := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hZ ε hε) (fun _ => bot_le)
    fun n => measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq, sub_zero] at hω ⊢
  exact hω.trans ((hle n ω).trans (le_abs_self _))
theorem cip_const_mul {X : ∀ n, Ω n → ℝ} {x : ℝ} (a : ℝ) (hX : ConvInProb μ X x) :
    ConvInProb μ (fun n ω => a * X n ω) (a * x) := by
  have := cip_map (ι := Unit) (fun _ => X) (fun _ => x) (fun _ => hX) (fun y => a * y ())
    ((continuous_const.mul (continuous_apply ())).continuousAt)
  simpa using this
theorem cip_add {X Y : ∀ n, Ω n → ℝ} {x y : ℝ} (hX : ConvInProb μ X x) (hY : ConvInProb μ Y y) :
    ConvInProb μ (fun n ω => X n ω + Y n ω) (x + y) := by
  have := cip_map (ι := Bool) (fun b => if b then X else Y) (fun b => if b then x else y)
    (fun b => by cases b <;> simpa) (fun v => v true + v false) (by fun_prop)
  simpa using this
theorem cip_finset_sum {ι : Type*} (s : Finset ι) (X : ι → ∀ n, Ω n → ℝ) (x : ι → ℝ)
    (hX : ∀ i ∈ s, ConvInProb μ (X i) (x i)) :
    ConvInProb μ (fun n ω => ∑ i ∈ s, X i n ω) (∑ i ∈ s, x i) := by
  have := cip_map (ι := s) (fun i => X i) (fun i => x i) (fun i => hX i i.2)
    (fun v => ∑ i : s, v i) (by fun_prop)
  have e1 : (fun n ω => ∑ i ∈ s, X i n ω) = (fun n ω => ∑ i : s, X i n ω) := by
    funext n ω; exact (Finset.sum_coe_sort s _).symm
  have e2 : ∑ i ∈ s, x i = ∑ i : s, x i := (Finset.sum_coe_sort s _).symm
  rw [e1, e2]; exact this
theorem cip_tsum (T : ℕ∞) (Tn : ℕ → ℕ) (hTn : ObservedHorizon T Tn)
    (a : ℕ → ∀ n, Ω n → ℝ) (b : ℕ → ℝ) (hb0 : ∀ t : ℕ, ¬ ((t : ℕ∞) ≤ T) → b t = 0)
    (hbs : Summable b) (hconv : ∀ t : ℕ, (t : ℕ∞) ≤ T → ConvInProb μ (a t) (b t))
    (htail : ∀ ε > 0, ∃ t0 : ℕ, ∀ᶠ n in atTop,
      μ n {ω | ε ≤ ∑ t ∈ Ioc t0 (Tn n), |a t n ω|} ≤ ENNReal.ofReal ε) :
    ConvInProb μ (fun n ω => ∑ t ∈ range (Tn n + 1), a t n ω) (∑' t, b t) := by
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  obtain ⟨η', hη'0, hη'ε, hη'η⟩ : ∃ η' : ℝ, 0 < η' ∧ η' ≤ ε / 3 ∧ ENNReal.ofReal η' ≤ η / 2 := by
    by_cases htop : η = ⊤
    · exact ⟨ε / 3, by linarith, le_rfl, by rw [htop, ENNReal.top_div_of_ne_top (by simp)]; exact le_top⟩
    · have h2 : 0 < (η / 2).toReal := ENNReal.toReal_pos (by simp [hη.ne']) (ENNReal.div_ne_top htop two_ne_zero)
      refine ⟨min (ε / 3) (η / 2).toReal, lt_min (by linarith) h2, min_le_left _ _, ?_⟩
      calc ENNReal.ofReal (min (ε / 3) (η / 2).toReal) ≤ ENNReal.ofReal (η / 2).toReal :=
            ENNReal.ofReal_le_ofReal (min_le_right _ _)
        _ = η / 2 := ENNReal.ofReal_toReal (ENNReal.div_ne_top htop two_ne_zero)
  obtain ⟨t0, ht0⟩ := htail η' hη'0
  have hps := hbs.hasSum.tendsto_sum_nat
  obtain ⟨t1, ht1⟩ := (Metric.tendsto_atTop.1 hps) (ε / 3) (by linarith)
  set t2 := max t0 (t1 + 1) with ht2
  set H := (range (t2 + 1)).filter (fun t : ℕ => ((t : ℕ∞) ≤ T)) with hH
  have hhead : ConvInProb μ (fun n ω => ∑ t ∈ H, (a t n ω - b t)) (∑ t ∈ H, (b t - b t)) := by
    apply cip_finset_sum
    intro t ht
    have := cip_add (hconv t (Finset.mem_filter.1 ht).2) (X := a t) (Y := fun _ _ => -b t)
      (y := -b t) (cip_const _)
    simpa [sub_eq_add_neg] using this
  simp only [sub_self, Finset.sum_const_zero] at hhead
  have hhead' := (ENNReal.tendsto_nhds_zero.1 (hhead (ε / 3) (by linarith))) (η / 2)
    (by simp [hη.ne'])
  have hsplit : ∀ᶠ n in atTop, ∀ t ≤ t2, (t ≤ Tn n ↔ (t : ℕ∞) ≤ T) := by
    rcases hTn with ⟨hfin, hinf⟩
    by_cases hT : T = ⊤
    · filter_upwards [(hinf hT).eventually_ge_atTop t2] with n hn t ht
      rw [hT]
      simp only [le_top, iff_true]
      omega
    · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 hT
      refine Eventually.of_forall fun n t _ => ?_
      rw [← hk, hfin k hk.symm n]
      exact (ENat.coe_le_coe).symm
  have hbH : |(∑' t, b t) - ∑ t ∈ H, b t| < ε / 3 := by
    have h1 := ht1 (t2 + 1) (by omega)
    rw [Real.dist_eq, abs_sub_comm] at h1
    have : ∑ t ∈ range (t2 + 1), b t = ∑ t ∈ H, b t := by
      rw [hH, Finset.sum_filter]
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs with h
      · rfl
      · exact (hb0 t h).symm ▸ rfl
    rwa [this] at h1
  filter_upwards [hsplit, ht0, hhead'] with n hn hn0 hnh
  have hdecomp : ∀ ω, ∑ t ∈ range (Tn n + 1), a t n ω =
      ∑ t ∈ H, a t n ω + ∑ t ∈ Ioc t2 (Tn n), a t n ω := by
    intro ω
    rw [← Finset.sum_union]
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext t
      simp only [Finset.mem_range, Finset.mem_union, hH, Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · intro ht
        by_cases h : t ≤ t2
        · left; exact ⟨by omega, (hn t h).1 (by omega)⟩
        · right; omega
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · have := (hn t (by omega)).2 h2; omega
        · omega
    · rw [Finset.disjoint_left]
      intro t h1 h2
      simp only [hH, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at h1 h2
      omega
  have hsub : {ω | ε ≤ |∑ t ∈ range (Tn n + 1), a t n ω - ∑' t, b t|} ⊆
      {ω | ε / 3 ≤ |∑ t ∈ H, (a t n ω - b t) - 0|} ∪
        {ω | η' ≤ ∑ t ∈ Ioc t0 (Tn n), |a t n ω|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union, sub_zero] at hω ⊢
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    have h3 : |∑ t ∈ Ioc t2 (Tn n), a t n ω| ≤ ∑ t ∈ Ioc t0 (Tn n), |a t n ω| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Ioc_subset_Ioc_left (le_max_left _ _)) fun _ _ _ => abs_nonneg _)
    rw [hdecomp ω, Finset.sum_sub_distrib] at *
    have : ∑ t ∈ H, a t n ω + ∑ t ∈ Ioc t2 (Tn n), a t n ω - ∑' t, b t =
        (∑ t ∈ H, a t n ω - ∑ t ∈ H, b t) + ∑ t ∈ Ioc t2 (Tn n), a t n ω -
          ((∑' t, b t) - ∑ t ∈ H, b t) := by ring
    rw [this] at hω
    linarith [abs_sub (∑ t ∈ H, a t n ω - ∑ t ∈ H, b t + ∑ t ∈ Ioc t2 (Tn n), a t n ω)
      ((∑' t, b t) - ∑ t ∈ H, b t),
      abs_add_le (∑ t ∈ H, a t n ω - ∑ t ∈ H, b t) (∑ t ∈ Ioc t2 (Tn n), a t n ω)]
  calc μ n _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ η / 2 + η / 2 := add_le_add hnh (hn0.trans hη'η)
    _ = η := ENNReal.add_halves η
end generic
section avg
variable {M : Model} {c : ℝ}
def avg {n : ℕ} (g : (ℕ → Obs) → ℝ) (D : Sample n) : ℝ := (1 / (n : ℝ)) * ∑ i, g (D i)
theorem integrable_avg {n : ℕ} (g : (ℕ → Obs) → ℝ) (hg : Integrable g (law M c)) :
    Integrable (avg g) (sampleLaw M c n) := by
  unfold avg sampleLaw
  exact (integrable_finset_sum _ fun i _ => integrable_comp_eval hg).const_mul _
theorem integral_avg {n : ℕ} (hn : 0 < n) (g : (ℕ → Obs) → ℝ) (hg : Integrable g (law M c)) :
    ∫ D, avg g D ∂(sampleLaw M c n) = ∫ ω, g ω ∂(law M c) := by
  unfold avg sampleLaw
  rw [integral_const_mul, integral_finset_sum _ (fun i _ => integrable_comp_eval hg)]
  rw [Finset.sum_congr rfl fun i _ =>
    integral_comp_eval (μ := fun _ : Fin n => law M c) (i := i) hg.aestronglyMeasurable]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
theorem markov_avg {n : ℕ} (hn : 0 < n) (g : (ℕ → Obs) → ℝ) (hg : Integrable g (law M c))
    (hg0 : ∀ ω, 0 ≤ g ω) (Y : Sample n → ℝ) (hY : ∀ D, Y D ≤ avg g D) {ε : ℝ} (hε : 0 < ε) :
    sampleLaw M c n {D | ε ≤ Y D} ≤ ENNReal.ofReal ((∫ ω, g ω ∂(law M c)) / ε) := by
  have h0 : 0 ≤ᵐ[sampleLaw M c n] avg g := Eventually.of_forall fun D => by
    unfold avg; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hg0 _)
  have := mul_meas_ge_le_integral_of_nonneg h0 (integrable_avg g hg) ε
  rw [integral_avg hn g hg, measureReal_def] at this
  calc sampleLaw M c n {D | ε ≤ Y D} ≤ sampleLaw M c n {D | ε ≤ avg g D} :=
        measure_mono fun D hD => le_trans hD (hY D)
    _ = ENNReal.ofReal ((sampleLaw M c n {D | ε ≤ avg g D}).toReal) :=
        (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by rw [le_div_iff₀ hε]; linarith)
theorem variance_avg {n : ℕ} (g : (ℕ → Obs) → ℝ) (hg : MemLp g 2 (law M c)) :
    variance (avg g) (sampleLaw M c n) = variance g (law M c) / n := by
  have e : avg g = fun D : Sample n => (1 / (n : ℝ)) * (∑ i : Fin n, fun ω : Sample n => g (ω i)) D := by
    ext D; simp [avg, Finset.sum_apply]
  rw [e, variance_const_mul]
  unfold sampleLaw
  rw [variance_sum_pi (fun _ => hg)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
theorem memLp_avg {n : ℕ} (g : (ℕ → Obs) → ℝ) (hg : MemLp g 2 (law M c)) :
    MemLp (avg g) 2 (sampleLaw M c n) := by
  unfold sampleLaw
  have hs : MemLp (fun D : Sample n => ∑ i, g (D i)) 2 (Measure.pi fun _ : Fin n => law M c) :=
    memLp_finsetSum _ fun i _ =>
      MemLp.comp_measurePreserving hg (measurePreserving_eval (fun _ : Fin n => law M c) i)
  exact hs.const_mul (1 / (n : ℝ))
theorem wlln_avg (g : ℕ → (ℕ → Obs) → ℝ) (L : ℝ) (r : ℕ → ℝ)
    (hm : ∀ n, Measurable (g n))
    (hL : Tendsto (fun n => ∫ ω, g n ω ∂(law M c)) atTop (𝓝 L))
    (hsq : ∀ᶠ n in atTop, Integrable (fun ω => g n ω ^ 2) (law M c) ∧
      ∫ ω, g n ω ^ 2 ∂(law M c) ≤ r n)
    (hr : Tendsto (fun n => r n / n) atTop (𝓝 0)) :
    ConvInProb (sampleLaw M c) (fun n D => avg (g n) D) L := by
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hL) (ε / 2) (by linarith)
  have hbound : ∀ᶠ n in atTop, sampleLaw M c n {D | ε ≤ |avg (g n) D - L|} ≤
      ENNReal.ofReal (r n / n / (ε / 2) ^ 2) := by
    filter_upwards [hsq, eventually_ge_atTop (max N 1)] with n ⟨hint, hle⟩ hn
    have hn1 : 0 < n := by omega
    have hmem : MemLp (g n) 2 (law M c) :=
      (memLp_two_iff_integrable_sq (hm n).aestronglyMeasurable).2 hint
    have hmemA := memLp_avg (n := n) (g n) hmem
    have hE : ∫ D, avg (g n) D ∂(sampleLaw M c n) = ∫ ω, g n ω ∂(law M c) :=
      integral_avg hn1 _ (hmem.integrable one_le_two)
    have hvle : variance (g n) (law M c) ≤ r n := by
      refine (variance_le_expectation_sq (hm n).aestronglyMeasurable).trans ?_
      simpa [Pi.pow_apply] using hle
    have hNn := hN n (le_trans (le_max_left _ _) hn)
    rw [Real.dist_eq] at hNn
    calc sampleLaw M c n {D | ε ≤ |avg (g n) D - L|}
        ≤ sampleLaw M c n {D | ε / 2 ≤ |avg (g n) D - ∫ D, avg (g n) D ∂(sampleLaw M c n)|} := by
          refine measure_mono fun D hD => ?_
          simp only [Set.mem_setOf_eq] at hD ⊢
          rw [hE]
          have := abs_sub_le (avg (g n) D) (∫ ω, g n ω ∂(law M c)) L
          linarith
      _ ≤ ENNReal.ofReal (variance (avg (g n)) (sampleLaw M c n) / (ε / 2) ^ 2) :=
          meas_ge_le_variance_div_sq hmemA (by linarith)
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [variance_avg _ hmem]
          gcongr
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (r n / n / (ε / 2) ^ 2)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    apply ENNReal.tendsto_ofReal
    simpa using hr.div_const ((ε / 2) ^ 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) hbound
end avg
section basic
theorem measurable_Zt (t : ℕ) : Measurable (fun ω : ℕ → Obs => Zt ω t) :=
  measurable_fst.comp (measurable_pi_apply (t + 1))
theorem measurable_kw (K : ℝ → ℝ) (h c : ℝ) (hK : Continuous K) : Measurable (kw K h c) := by
  unfold kw
  refine Measurable.ite (measurableSet_singleton ⊥) measurable_const ?_
  exact hK.measurable.comp (((measurable_ereal_toReal.sub_const c).abs).div_const h)
theorem measurable_Kh (K : ℝ → ℝ) (h c : ℝ) (hK : Continuous K) (t : ℕ) :
    Measurable (fun ω : ℕ → Obs => Kh K h c (Zt ω t)) :=
  ((measurable_kw K h c hK).div_const h).comp (measurable_Zt t)
theorem measurable_At (t : ℕ) : Measurable (fun ω : ℕ → Obs => At ω t) := by
  have h1 : Measurable (fun ω : ℕ → Obs => (ω (t + 1)).2.1) :=
    measurable_snd.fst.comp (measurable_pi_apply (t + 1))
  exact (Measurable.of_discrete (f := fun b : Bool => if b then (1 : ℝ) else 0)).comp h1
theorem measurable_Yt (t : ℕ) : Measurable (fun ω : ℕ → Obs => Yt ω t) :=
  measurable_snd.snd.comp (measurable_pi_apply (t + 1))
theorem measurable_Rat (R : Resp) (t : ℕ) : Measurable (fun ω : ℕ → Obs => R.at ω t) := by
  cases R
  · exact measurable_Yt t
  · exact measurable_At t
theorem measurable_Ut (h c : ℝ) (t : ℕ) : Measurable (fun ω : ℕ → Obs => Ut h c ω t) :=
  ((measurable_ereal_toReal.comp (measurable_Zt t)).sub_const c).div_const h
theorem measurable_indGe (c : ℝ) (t : ℕ) :
    Measurable (fun ω : ℕ → Obs => indGe c (Zt ω t)) := by
  unfold indGe
  exact (Measurable.ite measurableSet_Ici measurable_const measurable_const).comp (measurable_Zt t)
theorem measurable_sideInd (s : Bool) (c : ℝ) (t : ℕ) :
    Measurable (fun ω : ℕ → Obs => sideInd s c (Zt ω t)) := by
  unfold sideInd
  cases s
  · exact measurable_const.sub (measurable_indGe c t)
  · exact measurable_indGe c t
theorem measurable_Gam (γ : ℝ) (Tn : ℕ) (R : Resp) (t : ℕ) :
    Measurable (fun ω : ℕ → Obs => Gam γ Tn R ω t) := by
  unfold Gam
  exact Finset.measurable_sum _ fun s _ => measurable_const.mul (measurable_Rat R (t + s))
theorem measurable_Xreg (h c : ℝ) (t : ℕ) (k : Fin 3) :
    Measurable (fun ω : ℕ → Obs => Xreg h c ω t k) := by
  fin_cases k
  · exact measurable_At t
  · exact measurable_Ut h c t
  · exact (measurable_At t).mul (measurable_Ut h c t)
variable {K : ℝ → ℝ} {Kmax : ℝ} (hK0 : ∀ u, 0 ≤ K u) (hKmax : ∀ u, K u ≤ Kmax)
  (hKs : ∀ u, 1 < |u| → K u = 0) {h : ℝ} (hh : 0 < h) (c : ℝ)
include hK0 hh in
theorem Kh_nonneg (z : EReal) : 0 ≤ Kh K h c z := by
  unfold Kh kw
  split_ifs
  · simp
  · exact div_nonneg (hK0 _) hh.le
include hK0 hKmax hh in
theorem Kh_le (z : EReal) : Kh K h c z ≤ Kmax / h := by
  unfold Kh kw
  split_ifs
  · simp only [zero_div]; exact div_nonneg ((hK0 0).trans (hKmax 0)) hh.le
  · exact div_le_div_of_nonneg_right (hKmax _) hh.le
include hKs hh in
theorem Ut_le_of_Kh_ne (ω : ℕ → Obs) (t : ℕ) (hne : Kh K h c (Zt ω t) ≠ 0) :
    |Ut h c ω t| ≤ 1 := by
  unfold Kh kw at hne
  split_ifs at hne with hb
  · simp at hne
  · have hK : K (|(Zt ω t).toReal - c| / h) ≠ 0 := by
      intro h0; apply hne; rw [h0, zero_div]
    have : ¬ 1 < |(|(Zt ω t).toReal - c| / h)| := fun h1 => hK (hKs _ h1)
    push Not at this
    unfold Ut zc
    rw [abs_div, abs_of_pos hh] at this ⊢
    rwa [abs_abs] at this
theorem At_cases (ω : ℕ → Obs) (t : ℕ) : At ω t = 0 ∨ At ω t = 1 := by
  unfold At; split_ifs <;> simp
theorem abs_At_le (ω : ℕ → Obs) (t : ℕ) : |At ω t| ≤ 1 := by
  rcases At_cases ω t with h0 | h0 <;> rw [h0] <;> simp
include hKs hh in
theorem Xreg_le_of_Kh_ne (ω : ℕ → Obs) (t : ℕ) (hne : Kh K h c (Zt ω t) ≠ 0) (k : Fin 3) :
    |Xreg h c ω t k| ≤ 1 := by
  have hU := Ut_le_of_Kh_ne hKs hh c ω t hne
  have hA := abs_At_le ω t
  fin_cases k
  · simpa [Xreg] using hA
  · simpa [Xreg] using hU
  · simp only [Xreg, Fin.reduceFinMk, Matrix.cons_val, abs_mul]
    exact mul_le_one₀ hA (abs_nonneg _) hU
include hK0 hKs hh in
theorem abs_KhX_le (ω : ℕ → Obs) (t : ℕ) (k : Fin 3) (G : ℝ) :
    |Kh K h c (Zt ω t) * Xreg h c ω t k * G| ≤ Kh K h c (Zt ω t) * |G| := by
  by_cases h0 : Kh K h c (Zt ω t) = 0
  · simp [h0]
  · rw [abs_mul, abs_mul, abs_of_nonneg (Kh_nonneg hK0 hh c _)]
    have := Xreg_le_of_Kh_ne hKs hh c ω t h0 k
    have h1 := Kh_nonneg hK0 hh c (Zt ω t)
    calc Kh K h c (Zt ω t) * |Xreg h c ω t k| * |G| ≤ Kh K h c (Zt ω t) * 1 * |G| := by gcongr
      _ = _ := by ring
include hK0 hKs hh in
theorem abs_KhXX_le (ω : ℕ → Obs) (t : ℕ) (k l : Fin 3) :
    |Kh K h c (Zt ω t) * Xreg h c ω t k * Xreg h c ω t l| ≤ Kh K h c (Zt ω t) := by
  by_cases h0 : Kh K h c (Zt ω t) = 0
  · simp [h0]
  · have := abs_KhX_le hK0 hKs hh c ω t k (Xreg h c ω t l)
    have h2 := Xreg_le_of_Kh_ne hKs hh c ω t h0 l
    have h1 := Kh_nonneg hK0 hh c (Zt ω t)
    calc _ ≤ Kh K h c (Zt ω t) * |Xreg h c ω t l| := this
      _ ≤ Kh K h c (Zt ω t) * 1 := by gcongr
      _ = _ := mul_one _
include hK0 hKs hh in
theorem abs_KhX1_le (ω : ℕ → Obs) (t : ℕ) (k : Fin 3) :
    |Kh K h c (Zt ω t) * Xreg h c ω t k| ≤ Kh K h c (Zt ω t) := by
  have := abs_KhX_le hK0 hKs hh c ω t k 1
  simpa using this
include hK0 hKs hh in
theorem abs_Kh_side_U_le (ω : ℕ → Obs) (t : ℕ) (s : Bool) (j : ℕ) (G : ℝ) :
    |Kh K h c (Zt ω t) * sideInd s c (Zt ω t) * Ut h c ω t ^ j * G| ≤
      Kh K h c (Zt ω t) * |G| := by
  by_cases h0 : Kh K h c (Zt ω t) = 0
  · simp [h0]
  · have hU := Ut_le_of_Kh_ne hKs hh c ω t h0
    have hs : |sideInd s c (Zt ω t)| ≤ 1 := by
      unfold sideInd indGe; cases s <;> split_ifs <;> simp
    have h1 := Kh_nonneg hK0 hh c (Zt ω t)
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg h1, abs_pow]
    have hUj : |Ut h c ω t| ^ j ≤ 1 := pow_le_one₀ (abs_nonneg _) hU
    calc Kh K h c (Zt ω t) * |sideInd s c (Zt ω t)| * |Ut h c ω t| ^ j * |G|
        ≤ Kh K h c (Zt ω t) * 1 * 1 * |G| := by gcongr
      _ = _ := by ring
end basic
section means
variable {K : ℝ → ℝ}
def alpha (s : Bool) (k : Fin 3) : ℝ := ![if s then 1 else 0, 1, if s then 1 else 0] k
def ex (k : Fin 3) : ℕ := ![0, 1, 1] k
def KMat (K : ℝ → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![kappa K 0, kappa K 1, kappa K 1;
     kappa K 1, 2 * kappa K 2, kappa K 2;
     kappa K 1, kappa K 2, kappa K 2]
def vK (K : ℝ → ℝ) : Fin 3 → ℝ := ![kappa K 0, 0, kappa K 1]
def wK (K : ℝ → ℝ) : Fin 3 → ℝ := ![kappa K 0 / 2, kappa K 1, kappa K 1 / 2]
theorem Mlim_eq (K : ℝ → ℝ) (k l : Fin 3) :
    Mlim K k l = KMat K k l - 1 / (2 * kappa K 0) * (vK K k * vK K l) := by
  simp only [Mlim, KMat, vK, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]
theorem sideSign_zero (s : Bool) : sideSign s 0 = 1 := by cases s <;> simp [sideSign]
theorem pw_XXG (h c : ℝ) (ω : ℕ → Obs) (t : ℕ) (hA : At ω t = indGe c (Zt ω t))
    (k l : Fin 3) (G : ℝ) :
    Kh K h c (Zt ω t) * Xreg h c ω t k * Xreg h c ω t l * G =
      alpha true k * alpha true l *
          (Kh K h c (Zt ω t) * sideInd true c (Zt ω t) * Ut h c ω t ^ (ex k + ex l) * G) +
        alpha false k * alpha false l *
          (Kh K h c (Zt ω t) * sideInd false c (Zt ω t) * Ut h c ω t ^ (ex k + ex l) * G) := by
  simp only [sideInd, if_true, Bool.false_eq_true, if_false, Xreg, hA]
  unfold indGe
  split_ifs <;> fin_cases k <;> fin_cases l <;> simp [alpha, ex] <;> (ring_nf; try simp)
theorem pw_XG (h c : ℝ) (ω : ℕ → Obs) (t : ℕ) (hA : At ω t = indGe c (Zt ω t))
    (k : Fin 3) (G : ℝ) :
    Kh K h c (Zt ω t) * Xreg h c ω t k * G =
      alpha true k * (Kh K h c (Zt ω t) * sideInd true c (Zt ω t) * Ut h c ω t ^ ex k * G) +
        alpha false k *
          (Kh K h c (Zt ω t) * sideInd false c (Zt ω t) * Ut h c ω t ^ ex k * G) := by
  simp only [sideInd, if_true, Bool.false_eq_true, if_false, Xreg, hA]
  unfold indGe
  split_ifs <;> fin_cases k <;> simp [alpha, ex] <;> (ring_nf; try simp)
theorem pw_G (h c : ℝ) (ω : ℕ → Obs) (t : ℕ) (G : ℝ) :
    Kh K h c (Zt ω t) * G =
      Kh K h c (Zt ω t) * sideInd true c (Zt ω t) * Ut h c ω t ^ 0 * G +
        Kh K h c (Zt ω t) * sideInd false c (Zt ω t) * Ut h c ω t ^ 0 * G := by
  simp only [sideInd, if_true, Bool.false_eq_true, if_false]; ring
variable {M : Model} {T : ℕ∞} {γ c : ℝ} {f : (t : ℕ) → PHist t → ℝ → ℝ}
  {h : ℕ → ℝ} {Tn : ℕ → ℕ}
theorem hc_K (hcond : Thm4Conditions M T γ c f K h Tn) : KernelOK K := by
  obtain ⟨_, _, _, ⟨η, Bf, Bm2, hA5⟩, _⟩ := hcond
  exact hA5.1
theorem hc_h (hcond : Thm4Conditions M T γ c f K h Tn) : ∀ n, 0 < h n := hcond.2.2.2.2.2.1
theorem hc_nh (hcond : Thm4Conditions M T γ c f K h Tn) :
    Tendsto (fun n : ℕ => (n : ℝ) * h n) atTop atTop := hcond.2.2.2.2.2.2.2.1
theorem hc_Tn (hcond : Thm4Conditions M T γ c f K h Tn) : ObservedHorizon T Tn :=
  hcond.2.2.2.2.1
theorem hc_γ (hcond : Thm4Conditions M T γ c f K h Tn) : 0 < γ := hcond.1.1
theorem integrable_of_le_Kh (hK : KernelOK K) {hh : ℝ} (hpos : 0 < hh) (t : ℕ)
    (F : (ℕ → Obs) → ℝ) (hF : Measurable F) (hFb : ∀ ω, |F ω| ≤ Kh K hh c (Zt ω t)) :
    Integrable F (law M c) := by
  obtain ⟨Kmax, -, hKmax⟩ := kernel_bdd K hK
  refine (integrable_const (Kmax / hh)).mono' hF.aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact (hFb ω).trans (Kh_le hK.2.1 hKmax hpos c _)
theorem abs_le_one_add_sq (G : ℝ) : |G| ≤ 1 + G ^ 2 := by
  nlinarith [abs_nonneg G, sq_abs G]
theorem integrable_of_le_KhG (hK : KernelOK K) {hh : ℝ} (hpos : 0 < hh) (t : ℕ)
    (G : (ℕ → Obs) → ℝ) (hGm : Measurable G)
    (hG2 : Integrable (fun ω => Kh K hh c (Zt ω t) * G ω ^ 2) (law M c))
    (F : (ℕ → Obs) → ℝ) (hF : Measurable F) (hFb : ∀ ω, |F ω| ≤ Kh K hh c (Zt ω t) * |G ω|) :
    Integrable F (law M c) := by
  have h1 : Integrable (fun ω => Kh K hh c (Zt ω t)) (law M c) :=
    integrable_of_le_Kh hK hpos t _ (measurable_Kh K hh c hK.1 t) fun ω => by
      rw [abs_of_nonneg (Kh_nonneg hK.2.1 hpos c _)]
  refine (h1.add hG2).mono' hF.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  refine (hFb ω).trans ?_
  have := Kh_nonneg hK.2.1 hpos c (Zt ω t)
  have h2 := abs_le_one_add_sq (G ω)
  calc Kh K hh c (Zt ω t) * |G ω| ≤ Kh K hh c (Zt ω t) * (1 + G ω ^ 2) := by gcongr
    _ = _ := by simp only [Pi.add_apply]; ring
theorem integrable_run (hK : KernelOK K) {hh : ℝ} (hpos : 0 < hh) (t : ℕ) (s : Bool) (j : ℕ) :
    Integrable (fun ω => Kh K hh c (Zt ω t) * sideInd s c (Zt ω t) * Ut hh c ω t ^ j)
      (law M c) := by
  refine integrable_of_le_Kh hK hpos t _ ?_ fun ω => ?_
  · exact ((measurable_Kh K hh c hK.1 t).mul (measurable_sideInd s c t)).mul
      ((measurable_Ut hh c t).pow_const j)
  · simpa using abs_Kh_side_U_le hK.2.1 hK.2.2.1 hpos c ω t s j 1
theorem integrable_resp (hK : KernelOK K) {hh : ℝ} (hpos : 0 < hh) (t : ℕ) (Tn' : ℕ) (R : Resp)
    (hG2 : Integrable (fun ω => Kh K hh c (Zt ω t) * Gam γ Tn' R ω t ^ 2) (law M c))
    (s : Bool) (j : ℕ) :
    Integrable (fun ω => Kh K hh c (Zt ω t) * sideInd s c (Zt ω t) * Ut hh c ω t ^ j *
      Gam γ Tn' R ω t) (law M c) := by
  refine integrable_of_le_KhG hK hpos t _ (measurable_Gam γ Tn' R t) hG2 _ ?_ fun ω => ?_
  · exact (((measurable_Kh K hh c hK.1 t).mul (measurable_sideInd s c t)).mul
      ((measurable_Ut hh c t).pow_const j)).mul (measurable_Gam γ Tn' R t)
  · exact abs_Kh_side_U_le hK.2.1 hK.2.2.1 hpos c ω t s j _
theorem mean_XX (hcond : Thm4Conditions M T γ c f K h Tn) (t : ℕ) (ht : (t : ℕ∞) ≤ T)
    (k l : Fin 3) :
    Tendsto (fun n => ∫ ω, Kh K (h n) c (Zt ω t) * Xreg (h n) c ω t k * Xreg (h n) c ω t l
      ∂(law M c)) atTop (𝓝 (pt M c f t * KMat K k l)) := by
  have hK := hc_K hcond
  have e : ∀ n, ∫ ω, Kh K (h n) c (Zt ω t) * Xreg (h n) c ω t k * Xreg (h n) c ω t l
      ∂(law M c) = alpha true k * alpha true l * ∫ ω, Kh K (h n) c (Zt ω t) *
          sideInd true c (Zt ω t) * Ut (h n) c ω t ^ (ex k + ex l) ∂(law M c) +
        alpha false k * alpha false l * ∫ ω, Kh K (h n) c (Zt ω t) *
          sideInd false c (Zt ω t) * Ut (h n) c ω t ^ (ex k + ex l) ∂(law M c) := by
    intro n
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((integrable_run hK (hc_h hcond n) t true _).const_mul _)
        ((integrable_run hK (hc_h hcond n) t false _).const_mul _)]
    refine integral_congr_ae ((ae_At M c).mono fun ω hω => ?_)
    have := pw_XXG (K := K) (h n) c ω t (hω t) k l 1
    simpa using this
  have hlim := ((loc_run hcond t ht (ex k + ex l) true).const_mul (alpha true k * alpha true l)).add
    ((loc_run hcond t ht (ex k + ex l) false).const_mul (alpha false k * alpha false l))
  have hval : alpha true k * alpha true l *
        (sideSign true (ex k + ex l) * kappa K (ex k + ex l) * pt M c f t) +
      alpha false k * alpha false l *
        (sideSign false (ex k + ex l) * kappa K (ex k + ex l) * pt M c f t) =
      pt M c f t * KMat K k l := by
    fin_cases k <;> fin_cases l <;> simp [alpha, ex, sideSign, KMat] <;> ring
  rw [hval] at hlim
  exact hlim.congr fun n => (e n).symm
theorem mean_X (hcond : Thm4Conditions M T γ c f K h Tn) (t : ℕ) (ht : (t : ℕ∞) ≤ T)
    (k : Fin 3) :
    Tendsto (fun n => ∫ ω, Kh K (h n) c (Zt ω t) * Xreg (h n) c ω t k
      ∂(law M c)) atTop (𝓝 (pt M c f t * vK K k)) := by
  have hK := hc_K hcond
  have e : ∀ n, ∫ ω, Kh K (h n) c (Zt ω t) * Xreg (h n) c ω t k
      ∂(law M c) = alpha true k * ∫ ω, Kh K (h n) c (Zt ω t) *
          sideInd true c (Zt ω t) * Ut (h n) c ω t ^ ex k ∂(law M c) +
        alpha false k * ∫ ω, Kh K (h n) c (Zt ω t) *
          sideInd false c (Zt ω t) * Ut (h n) c ω t ^ ex k ∂(law M c) := by
    intro n
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((integrable_run hK (hc_h hcond n) t true _).const_mul _)
        ((integrable_run hK (hc_h hcond n) t false _).const_mul _)]
    refine integral_congr_ae ((ae_At M c).mono fun ω hω => ?_)
    have := pw_XG (K := K) (h n) c ω t (hω t) k 1
    simpa using this
  have hlim := ((loc_run hcond t ht (ex k) true).const_mul (alpha true k)).add
    ((loc_run hcond t ht (ex k) false).const_mul (alpha false k))
  have hval : alpha true k * (sideSign true (ex k) * kappa K (ex k) * pt M c f t) +
      alpha false k * (sideSign false (ex k) * kappa K (ex k) * pt M c f t) =
      pt M c f t * vK K k := by
    fin_cases k <;> simp [alpha, ex, sideSign, vK] <;> ring
  rw [hval] at hlim
  exact hlim.congr fun n => (e n).symm
theorem mean_one (hcond : Thm4Conditions M T γ c f K h Tn) (t : ℕ) (ht : (t : ℕ∞) ≤ T) :
    Tendsto (fun n => ∫ ω, Kh K (h n) c (Zt ω t) ∂(law M c)) atTop
      (𝓝 (2 * kappa K 0 * pt M c f t)) := by
  have hK := hc_K hcond
  have e : ∀ n, ∫ ω, Kh K (h n) c (Zt ω t) ∂(law M c) =
      ∫ ω, Kh K (h n) c (Zt ω t) * sideInd true c (Zt ω t) * Ut (h n) c ω t ^ 0 ∂(law M c) +
        ∫ ω, Kh K (h n) c (Zt ω t) * sideInd false c (Zt ω t) * Ut (h n) c ω t ^ 0
          ∂(law M c) := by
    intro n
    rw [← integral_add (integrable_run hK (hc_h hcond n) t true _)
        (integrable_run hK (hc_h hcond n) t false _)]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    have := pw_G (K := K) (h n) c ω t 1
    simpa using this
  have hlim := (loc_run hcond t ht 0 true).add (loc_run hcond t ht 0 false)
  have hval : sideSign true 0 * kappa K 0 * pt M c f t +
      sideSign false 0 * kappa K 0 * pt M c f t = 2 * kappa K 0 * pt M c f t := by
    simp [sideSign]; ring
  rw [hval] at hlim
  exact hlim.congr fun n => (e n).symm
def dV (M : Model) (T : ℕ∞) (γ c : ℝ) (f : (t : ℕ) → PHist t → ℝ → ℝ) (K : ℝ → ℝ) (R : Resp)
    (t : ℕ) : Fin 3 → ℝ :=
  ![kappa K 0 * qt M T γ c f R t true,
    kappa K 1 * (qt M T γ c f R t true - qt M T γ c f R t false),
    kappa K 1 * qt M T γ c f R t true]
theorem mean_XG (hcond : Thm4Conditions M T γ c f K h Tn) (t : ℕ) (ht : (t : ℕ∞) ≤ T)
    (R : Resp) (k : Fin 3) :
    Tendsto (fun n => ∫ ω, Kh K (h n) c (Zt ω t) * Xreg (h n) c ω t k * Gam γ (Tn n) R ω t
      ∂(law M c)) atTop (𝓝 (dV M T γ c f K R t k)) := by
  have hK := hc_K hcond
  obtain ⟨C, hC⟩ := loc_bdd hcond t ht R
  have e : ∀ᶠ n in atTop, alpha true k * ∫ ω, Kh K (h n) c (Zt ω t) *
          sideInd true c (Zt ω t) * Ut (h n) c ω t ^ ex k * Gam γ (Tn n) R ω t ∂(law M c) +
        alpha false k * ∫ ω, Kh K (h n) c (Zt ω t) *
          sideInd false c (Zt ω t) * Ut (h n) c ω t ^ ex k * Gam γ (Tn n) R ω t ∂(law M c) =
      ∫ ω, Kh K (h n) c (Zt ω t) * Xreg (h n) c ω t k * Gam γ (Tn n) R ω t ∂(law M c) := by
    filter_upwards [hC] with n hn
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((integrable_resp hK (hc_h hcond n) t _ R hn.1 true _).const_mul _)
        ((integrable_resp hK (hc_h hcond n) t _ R hn.1 false _).const_mul _)]
    refine integral_congr_ae ((ae_At M c).mono fun ω hω => ?_)
    exact (pw_XG (K := K) (h n) c ω t (hω t) k _).symm
  have hlim := ((loc_resp hcond t ht (ex k) true R).const_mul (alpha true k)).add
    ((loc_resp hcond t ht (ex k) false R).const_mul (alpha false k))
  have hval : alpha true k * (sideSign true (ex k) * kappa K (ex k) * qt M T γ c f R t true) +
      alpha false k * (sideSign false (ex k) * kappa K (ex k) * qt M T γ c f R t false) =
      dV M T γ c f K R t k := by
    fin_cases k <;> simp [alpha, ex, sideSign, dV] <;> ring
  rw [hval] at hlim
  exact hlim.congr' e
theorem mean_G (hcond : Thm4Conditions M T γ c f K h Tn) (t : ℕ) (ht : (t : ℕ∞) ≤ T)
    (R : Resp) :
    Tendsto (fun n => ∫ ω, Kh K (h n) c (Zt ω t) * Gam γ (Tn n) R ω t ∂(law M c)) atTop
      (𝓝 (kappa K 0 * (qt M T γ c f R t true + qt M T γ c f R t false))) := by
  have hK := hc_K hcond
  obtain ⟨C, hC⟩ := loc_bdd hcond t ht R
  have e : ∀ᶠ n in atTop, ∫ ω, Kh K (h n) c (Zt ω t) *
          sideInd true c (Zt ω t) * Ut (h n) c ω t ^ 0 * Gam γ (Tn n) R ω t ∂(law M c) +
        ∫ ω, Kh K (h n) c (Zt ω t) *
          sideInd false c (Zt ω t) * Ut (h n) c ω t ^ 0 * Gam γ (Tn n) R ω t ∂(law M c) =
      ∫ ω, Kh K (h n) c (Zt ω t) * Gam γ (Tn n) R ω t ∂(law M c) := by
    filter_upwards [hC] with n hn
    rw [← integral_add (integrable_resp hK (hc_h hcond n) t _ R hn.1 true _)
        (integrable_resp hK (hc_h hcond n) t _ R hn.1 false _)]
    exact integral_congr_ae (Eventually.of_forall fun ω => (pw_G (K := K) (h n) c ω t _).symm)
  have hlim := (loc_resp hcond t ht 0 true R).add (loc_resp hcond t ht 0 false R)
  have hval : sideSign true 0 * kappa K 0 * qt M T γ c f R t true +
      sideSign false 0 * kappa K 0 * qt M T γ c f R t false =
      kappa K 0 * (qt M T γ c f R t true + qt M T γ c f R t false) := by
    simp [sideSign]; ring
  rw [hval] at hlim
  exact hlim.congr' e
theorem mean_absG_zero (hcond : Thm4Conditions M T γ c f K h Tn) (t : ℕ) (ht : (t : ℕ∞) ≤ T)
    (R : Resp) (hp : pt M c f t = 0) :
    Tendsto (fun n => ∫ ω, Kh K (h n) c (Zt ω t) * |Gam γ (Tn n) R ω t| ∂(law M c)) atTop
      (𝓝 0) := by
  have hK := hc_K hcond
  obtain ⟨C, hC⟩ := loc_bdd hcond t ht R
  have h1 := mean_one hcond t ht
  rw [hp, mul_zero] at h1
  rw [Metric.tendsto_atTop]
  intro δ hδ
  set lam := (|C| + 1) / δ with hlam
  have hlam0 : 0 < lam := by positivity
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 h1) (δ / lam) (by positivity)
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 hC
  refine ⟨max N N1, fun n hn => ?_⟩
  obtain ⟨hint, -, hCn⟩ := hN1 n (le_of_max_le_right hn)
  have hn' := hN n (le_of_max_le_left hn)
  rw [Real.dist_eq, sub_zero] at hn'
  have hpos := hc_h hcond n
  have hKint : Integrable (fun ω => Kh K (h n) c (Zt ω t)) (law M c) :=
    integrable_of_le_Kh hK hpos t _ (measurable_Kh K (h n) c hK.1 t) fun ω => by
      rw [abs_of_nonneg (Kh_nonneg hK.2.1 hpos c _)]
  have hAint : Integrable (fun ω => Kh K (h n) c (Zt ω t) * |Gam γ (Tn n) R ω t|) (law M c) :=
    integrable_of_le_KhG hK hpos t _ (measurable_Gam γ (Tn n) R t) hint _
      ((measurable_Kh K (h n) c hK.1 t).mul (measurable_Gam γ (Tn n) R t).abs) fun ω => by
        rw [abs_mul, abs_abs, abs_of_nonneg (Kh_nonneg hK.2.1 hpos c _)]
  have hI0 : 0 ≤ ∫ ω, Kh K (h n) c (Zt ω t) * |Gam γ (Tn n) R ω t| ∂(law M c) :=
    integral_nonneg fun ω => mul_nonneg (Kh_nonneg hK.2.1 hpos c _) (abs_nonneg _)
  have hle : ∫ ω, Kh K (h n) c (Zt ω t) * |Gam γ (Tn n) R ω t| ∂(law M c) ≤
      ∫ ω, (lam / 2 * Kh K (h n) c (Zt ω t) +
        1 / (2 * lam) * (Kh K (h n) c (Zt ω t) * Gam γ (Tn n) R ω t ^ 2)) ∂(law M c) := by
    refine integral_mono hAint ((hKint.const_mul _).add (hint.const_mul _)) fun ω => ?_
    have hk := Kh_nonneg hK.2.1 hpos c (Zt ω t)
    set G := Gam γ (Tn n) R ω t
    have h2 : 2 * lam * |G| ≤ lam ^ 2 + G ^ 2 := by nlinarith [sq_nonneg (|G| - lam), sq_abs G]
    have key : |G| ≤ lam / 2 + G ^ 2 / (2 * lam) := by
      rw [show lam / 2 + G ^ 2 / (2 * lam) = (lam ^ 2 + G ^ 2) / (2 * lam) by field_simp,
        le_div_iff₀ (by positivity)]
      linarith
    calc Kh K (h n) c (Zt ω t) * |G| ≤ Kh K (h n) c (Zt ω t) * (lam / 2 + G ^ 2 / (2 * lam)) := by
          gcongr
      _ = _ := by ring
  rw [integral_add (hKint.const_mul _) (hint.const_mul _), integral_const_mul,
    integral_const_mul] at hle
  have ha : lam / 2 * ∫ ω, Kh K (h n) c (Zt ω t) ∂(law M c) < δ / 2 := by
    have h3 : ∫ ω, Kh K (h n) c (Zt ω t) ∂(law M c) < δ / lam := lt_of_abs_lt hn'
    calc lam / 2 * ∫ ω, Kh K (h n) c (Zt ω t) ∂(law M c) < lam / 2 * (δ / lam) := by gcongr
      _ = δ / 2 := by field_simp
  have hb : 1 / (2 * lam) * ∫ ω, Kh K (h n) c (Zt ω t) * Gam γ (Tn n) R ω t ^ 2 ∂(law M c)
      < δ / 2 := by
    calc 1 / (2 * lam) * ∫ ω, Kh K (h n) c (Zt ω t) * Gam γ (Tn n) R ω t ^ 2 ∂(law M c)
        ≤ 1 / (2 * lam) * |C| := by gcongr; exact hCn.trans (le_abs_self C)
      _ = δ / 2 * (|C| / (|C| + 1)) := by rw [hlam]; field_simp
      _ < δ / 2 * 1 := by
          gcongr
          rw [div_lt_one (by positivity)]; linarith
      _ = δ / 2 := mul_one _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hI0]
  linarith
end means
section generic2
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
theorem cip_sub_mul_div {X0 X1 X2 X3 : ∀ n, Ω n → ℝ} {x0 x1 x2 x3 : ℝ}
    (h0 : ConvInProb μ X0 x0) (h1 : ConvInProb μ X1 x1) (h2 : ConvInProb μ X2 x2)
    (h3 : ConvInProb μ X3 x3) (hx3 : x3 ≠ 0) :
    ConvInProb μ (fun n ω => X0 n ω - X1 n ω * X2 n ω / X3 n ω) (x0 - x1 * x2 / x3) := by
  have := cip_map (ι := Fin 4) ![X0, X1, X2, X3] ![x0, x1, x2, x3]
    (by intro i; fin_cases i <;> assumption) (fun v => v 0 - v 1 * v 2 / v 3)
    ((continuous_apply 0).continuousAt.sub (((continuous_apply 1).continuousAt.mul
      (continuous_apply 2).continuousAt).div (continuous_apply 3).continuousAt (by simpa using hx3)))
  simpa using this
theorem cip_div {X Y : ∀ n, Ω n → ℝ} {x y : ℝ} (hX : ConvInProb μ X x) (hY : ConvInProb μ Y y)
    (hy : y ≠ 0) : ConvInProb μ (fun n ω => X n ω / Y n ω) (x / y) := by
  have := cip_map (ι := Fin 2) ![X, Y] ![x, y]
    (by intro i; fin_cases i <;> assumption) (fun v => v 0 / v 1)
    ((continuous_apply 0).continuousAt.div (continuous_apply 1).continuousAt (by simpa using hy))
  simpa using this
end generic2
section avg2
variable {M : Model} {c : ℝ}
theorem abs_avg_le {n : ℕ} (g G : (ℕ → Obs) → ℝ) (hg : ∀ ω, |g ω| ≤ G ω) (D : Sample n) :
    |avg g D| ≤ avg G D := by
  unfold avg
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))]
  gcongr
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hg _)
theorem avg_nonneg {n : ℕ} (G : (ℕ → Obs) → ℝ) (hG : ∀ ω, 0 ≤ G ω) (D : Sample n) :
    0 ≤ avg G D := by
  unfold avg
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hG _)
theorem avg_sum {n : ℕ} {ι : Type*} (s : Finset ι) (F : ι → (ℕ → Obs) → ℝ) (D : Sample n) :
    avg (fun ω => ∑ t ∈ s, F t ω) D = ∑ t ∈ s, avg (F t) D := by
  unfold avg
  rw [Finset.sum_comm, Finset.mul_sum]
theorem avg_const_mul {n : ℕ} (a : ℝ) (F : (ℕ → Obs) → ℝ) (D : Sample n) :
    avg (fun ω => a * F ω) D = a * avg F D := by
  unfold avg
  rw [← Finset.mul_sum]; ring
end avg2
section stats
variable (K : ℝ → ℝ) (c : ℝ)
def cH (hh : ℝ) (t : ℕ) {n : ℕ} (D : Sample n) : ℝ := avg (fun ω => Kh K hh c (Zt ω t)) D
def bH (hh : ℝ) (t : ℕ) (k : Fin 3) {n : ℕ} (D : Sample n) : ℝ :=
  avg (fun ω => Kh K hh c (Zt ω t) * Xreg hh c ω t k) D
def AH (hh : ℝ) (t : ℕ) (k l : Fin 3) {n : ℕ} (D : Sample n) : ℝ :=
  avg (fun ω => Kh K hh c (Zt ω t) * Xreg hh c ω t k * Xreg hh c ω t l) D
def dH (γ : ℝ) (Tn' : ℕ) (R : Resp) (hh : ℝ) (t : ℕ) (k : Fin 3) {n : ℕ} (D : Sample n) : ℝ :=
  avg (fun ω => Kh K hh c (Zt ω t) * Xreg hh c ω t k * Gam γ Tn' R ω t) D
def eH (γ : ℝ) (Tn' : ℕ) (R : Resp) (hh : ℝ) (t : ℕ) {n : ℕ} (D : Sample n) : ℝ :=
  avg (fun ω => Kh K hh c (Zt ω t) * Gam γ Tn' R ω t) D
theorem alg_M (a g SXX Sk Sl S0 : ℝ) :
    a * (g * SXX - g * (a * Sl / (a * S0)) * Sk - g * (a * Sk / (a * S0)) * Sl +
      g * (a * Sk / (a * S0)) * (a * Sl / (a * S0)) * S0) =
      g * (a * SXX - a * Sk * (a * Sl) / (a * S0)) := by
  by_cases h : a * S0 = 0
  · simp [h]; ring
  · have ha : a ≠ 0 := left_ne_zero_of_mul h
    have hs : S0 ≠ 0 := right_ne_zero_of_mul h
    field_simp
    ring
theorem Memp_eq (γ hh : ℝ) (Tn' : ℕ) {n : ℕ} (D : Sample n) (k l : Fin 3) :
    Memp γ c K hh Tn' D k l = ∑ t ∈ range (Tn' + 1),
      γ ^ t * (AH K c hh t k l D - bH K c hh t k D * bH K c hh t l D / cH K c hh t D) := by
  unfold Memp
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hexp : ∀ xk xl : ℝ, ∑ i, γ ^ t * Kh K hh c (Zt (D i) t) * (Xreg hh c (D i) t k - xk) *
      (Xreg hh c (D i) t l - xl) =
      γ ^ t * (∑ i, Kh K hh c (Zt (D i) t) * Xreg hh c (D i) t k * Xreg hh c (D i) t l) -
        γ ^ t * xl * (∑ i, Kh K hh c (Zt (D i) t) * Xreg hh c (D i) t k) -
        γ ^ t * xk * (∑ i, Kh K hh c (Zt (D i) t) * Xreg hh c (D i) t l) +
        γ ^ t * xk * xl * (∑ i, Kh K hh c (Zt (D i) t)) := by
    intro xk xl
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hexp]
  simp only [Xbar, AH, bH, cH, avg]
  exact alg_M _ _ _ _ _ _
theorem vemp_eq (γ hh : ℝ) (Tn' : ℕ) (R : Resp) {n : ℕ} (D : Sample n) (k : Fin 3) :
    vemp γ c K hh Tn' R D k = ∑ t ∈ range (Tn' + 1),
      γ ^ t * (dH K c γ Tn' R hh t k D - bH K c hh t k D * eH K c γ Tn' R hh t D /
        cH K c hh t D) := by
  unfold vemp
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hexp : ∀ xk : ℝ, ∑ i, γ ^ t * Kh K hh c (Zt (D i) t) * (Xreg hh c (D i) t k - xk) *
      Gam γ Tn' R (D i) t =
      γ ^ t * (∑ i, Kh K hh c (Zt (D i) t) * Xreg hh c (D i) t k * Gam γ Tn' R (D i) t) -
        γ ^ t * xk * (∑ i, Kh K hh c (Zt (D i) t) * Gam γ Tn' R (D i) t) := by
    intro xk
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hexp]
  simp only [Xbar, dH, bH, eH, cH, avg]
  ring
end stats
section per
variable {M : Model} {T : ℕ∞} {γ c : ℝ} {f : (t : ℕ) → PHist t → ℝ → ℝ} {K : ℝ → ℝ}
  {h : ℕ → ℝ} {Tn : ℕ → ℕ}
theorem rate_zero (hcond : Thm4Conditions M T γ c f K h Tn) (A : ℝ) :
    Tendsto (fun n : ℕ => A / h n / n) atTop (𝓝 0) := by
  have := (tendsto_inv_atTop_zero.comp (hc_nh hcond)).const_mul A
  rw [mul_zero] at this
  refine this.congr fun n => ?_
  simp only [Function.comp]
  rw [div_div, div_eq_mul_inv, mul_comm (h n) (n : ℝ)]
theorem integrable_Kh (hK : KernelOK K) {hh : ℝ} (hpos : 0 < hh) (t : ℕ) :
    Integrable (fun ω => Kh K hh c (Zt ω t)) (law M c) :=
  integrable_of_le_Kh hK hpos t _ (measurable_Kh K hh c hK.1 t) fun ω => by
    rw [abs_of_nonneg (Kh_nonneg hK.2.1 hpos c _)]
theorem integrable_KhabsG (hK : KernelOK K) {hh : ℝ} (hpos : 0 < hh) (t : ℕ) (Tn' : ℕ)
    (R : Resp) (hG2 : Integrable (fun ω => Kh K hh c (Zt ω t) * Gam γ Tn' R ω t ^ 2) (law M c)) :
    Integrable (fun ω => Kh K hh c (Zt ω t) * |Gam γ Tn' R ω t|) (law M c) :=
  integrable_of_le_KhG hK hpos t _ (measurable_Gam γ Tn' R t) hG2 _
    ((measurable_Kh K hh c hK.1 t).mul (measurable_Gam γ Tn' R t).abs) fun ω => by
      rw [abs_mul, abs_abs, abs_of_nonneg (Kh_nonneg hK.2.1 hpos c _)]
theorem wlln_Kh (hcond : Thm4Conditions M T γ c f K h Tn) (t : ℕ) (ht : (t : ℕ∞) ≤ T)
    (g : ℕ → (ℕ → Obs) → ℝ) (L : ℝ)
    (hm : ∀ n, Measurable (g n)) (hL : Tendsto (fun n => ∫ ω, g n ω ∂(law M c)) atTop (𝓝 L))
    (hb : ∀ n ω, |g n ω| ≤ Kh K (h n) c (Zt ω t)) :
    ConvInProb (sampleLaw M c) (fun n D => avg (g n) D) L := by
  have hK := hc_K hcond
  obtain ⟨Kmax, hKpos, hKmax⟩ := kernel_bdd K hK
  obtain ⟨C, hC⟩ := loc_bdd hcond t ht .Y
  refine wlln_avg g L (fun n => Kmax / h n * C) hm hL ?_ ?_
  · filter_upwards [hC] with n hn
    obtain ⟨-, hCn, -⟩ := hn
    have hpos := hc_h hcond n
    have hKint := integrable_Kh (M := M) (c := c) hK hpos t
    have hpt : ∀ ω, g n ω ^ 2 ≤ Kmax / h n * Kh K (h n) c (Zt ω t) := by
      intro ω
      have h1 := hb n ω
      have h2 := Kh_nonneg hK.2.1 hpos c (Zt ω t)
      have h3 := Kh_le hK.2.1 hKmax hpos c (Zt ω t)
      calc g n ω ^ 2 = |g n ω| * |g n ω| := by rw [← sq_abs]; ring
        _ ≤ Kh K (h n) c (Zt ω t) * Kh K (h n) c (Zt ω t) := mul_le_mul h1 h1 (abs_nonneg _) h2
        _ ≤ Kmax / h n * Kh K (h n) c (Zt ω t) := mul_le_mul_of_nonneg_right h3 h2
    have hint : Integrable (fun ω => g n ω ^ 2) (law M c) :=
      (hKint.const_mul (Kmax / h n)).mono' ((hm n).pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt ω)
    refine ⟨hint, ?_⟩
    calc ∫ ω, g n ω ^ 2 ∂(law M c) ≤ ∫ ω, Kmax / h n * Kh K (h n) c (Zt ω t) ∂(law M c) :=
          integral_mono hint (hKint.const_mul _) hpt
      _ = Kmax / h n * ∫ ω, Kh K (h n) c (Zt ω t) ∂(law M c) := integral_const_mul _ _
      _ ≤ Kmax / h n * C := by gcongr
  · exact (rate_zero hcond (Kmax * C)).congr fun n => by ring
theorem wlln_KhG (hcond : Thm4Conditions M T γ c f K h Tn) (t : ℕ) (ht : (t : ℕ∞) ≤ T)
    (R : Resp) (g : ℕ → (ℕ → Obs) → ℝ) (L : ℝ)
    (hm : ∀ n, Measurable (g n)) (hL : Tendsto (fun n => ∫ ω, g n ω ∂(law M c)) atTop (𝓝 L))
    (hb : ∀ n ω, |g n ω| ≤ Kh K (h n) c (Zt ω t) * |Gam γ (Tn n) R ω t|) :
    ConvInProb (sampleLaw M c) (fun n D => avg (g n) D) L := by
  have hK := hc_K hcond
  obtain ⟨Kmax, hKpos, hKmax⟩ := kernel_bdd K hK
  obtain ⟨C, hC⟩ := loc_bdd hcond t ht R
  refine wlln_avg g L (fun n => Kmax / h n * C) hm hL ?_ ?_
  · filter_upwards [hC] with n hn
    obtain ⟨hG2, -, hCn⟩ := hn
    have hpos := hc_h hcond n
    have hpt : ∀ ω, g n ω ^ 2 ≤ Kmax / h n * (Kh K (h n) c (Zt ω t) * Gam γ (Tn n) R ω t ^ 2) := by
      intro ω
      have h1 := hb n ω
      have h2 := Kh_nonneg hK.2.1 hpos c (Zt ω t)
      have h3 := Kh_le hK.2.1 hKmax hpos c (Zt ω t)
      have h4 : 0 ≤ Kh K (h n) c (Zt ω t) * |Gam γ (Tn n) R ω t| := mul_nonneg h2 (abs_nonneg _)
      calc g n ω ^ 2 = |g n ω| * |g n ω| := by rw [← sq_abs]; ring
        _ ≤ (Kh K (h n) c (Zt ω t) * |Gam γ (Tn n) R ω t|) *
            (Kh K (h n) c (Zt ω t) * |Gam γ (Tn n) R ω t|) := mul_le_mul h1 h1 (abs_nonneg _) h4
        _ = Kh K (h n) c (Zt ω t) * (Kh K (h n) c (Zt ω t) * Gam γ (Tn n) R ω t ^ 2) := by
            rw [← sq_abs (Gam γ (Tn n) R ω t)]; ring
        _ ≤ Kmax / h n * (Kh K (h n) c (Zt ω t) * Gam γ (Tn n) R ω t ^ 2) :=
            mul_le_mul_of_nonneg_right h3 (mul_nonneg h2 (sq_nonneg _))
    have hint : Integrable (fun ω => g n ω ^ 2) (law M c) :=
      (hG2.const_mul (Kmax / h n)).mono' ((hm n).pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt ω)
    refine ⟨hint, ?_⟩
    calc ∫ ω, g n ω ^ 2 ∂(law M c) ≤ ∫ ω, Kmax / h n * (Kh K (h n) c (Zt ω t) *
          Gam γ (Tn n) R ω t ^ 2) ∂(law M c) :=
          integral_mono hint (hG2.const_mul _) hpt
      _ = Kmax / h n * ∫ ω, Kh K (h n) c (Zt ω t) * Gam γ (Tn n) R ω t ^ 2 ∂(law M c) :=
          integral_const_mul _ _
      _ ≤ Kmax / h n * C := by gcongr
  · exact (rate_zero hcond (Kmax * C)).congr fun n => by ring
theorem q_zero (hcond : Thm4Conditions M T γ c f K h Tn) (t : ℕ) (ht : (t : ℕ∞) ≤ T)
    (R : Resp) (s : Bool) (hp : pt M c f t = 0) : qt M T γ c f R t s = 0 := by
  have hK := hc_K hcond
  obtain ⟨C, hC⟩ := loc_bdd hcond t ht R
  have h1 := loc_resp hcond t ht 0 s R
  rw [sideSign_zero, one_mul] at h1
  have h0 := mean_absG_zero hcond t ht R hp
  have h2 : Tendsto (fun n => ∫ ω, Kh K (h n) c (Zt ω t) * sideInd s c (Zt ω t) *
      Ut (h n) c ω t ^ 0 * Gam γ (Tn n) R ω t ∂(law M c)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [hC] with n hn
    have hpos := hc_h hcond n
    refine norm_integral_le_of_norm_le (integrable_KhabsG hK hpos t _ R hn.1)
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    exact abs_Kh_side_U_le hK.2.1 hK.2.2.1 hpos c ω t s 0 _
  have := tendsto_nhds_unique h1 h2
  have hk0 := (kappa_pos K hK).1
  exact (mul_eq_zero.1 this).resolve_left hk0.ne'
theorem cip_cH (hcond : Thm4Conditions M T γ c f K h Tn) (t : ℕ) (ht : (t : ℕ∞) ≤ T) :
    ConvInProb (sampleLaw M c) (fun n D => cH K c (h n) t D) (2 * kappa K 0 * pt M c f t) := by
  have hK := hc_K hcond
  exact wlln_Kh hcond t ht _ _ (fun n => measurable_Kh K (h n) c hK.1 t) (mean_one hcond t ht)
    (fun n ω => by rw [abs_of_nonneg (Kh_nonneg hK.2.1 (hc_h hcond n) c _)])
theorem cip_bH (hcond : Thm4Conditions M T γ c f K h Tn) (t : ℕ) (ht : (t : ℕ∞) ≤ T)
    (k : Fin 3) :
    ConvInProb (sampleLaw M c) (fun n D => bH K c (h n) t k D) (pt M c f t * vK K k) := by
  have hK := hc_K hcond
  exact wlln_Kh hcond t ht _ _
    (fun n => (measurable_Kh K (h n) c hK.1 t).mul (measurable_Xreg (h n) c t k))
    (mean_X hcond t ht k) (fun n ω => abs_KhX1_le hK.2.1 hK.2.2.1 (hc_h hcond n) c ω t k)
theorem cip_perM (hcond : Thm4Conditions M T γ c f K h Tn) (t : ℕ) (ht : (t : ℕ∞) ≤ T)
    (k l : Fin 3) :
    ConvInProb (sampleLaw M c) (fun n D => AH K c (h n) t k l D -
      bH K c (h n) t k D * bH K c (h n) t l D / cH K c (h n) t D) (pt M c f t * Mlim K k l) := by
  have hK := hc_K hcond
  have hk0 := (kappa_pos K hK).1
  have hc := cip_cH hcond t ht
  by_cases hp : pt M c f t = 0
  · rw [hp, zero_mul]
    rw [hp, mul_zero] at hc
    have h2 := cip_const_mul 2 hc
    rw [mul_zero] at h2
    refine cip_of_abs_le h2 fun n D => ?_
    have hpos := hc_h hcond n
    have hA : |AH K c (h n) t k l D| ≤ cH K c (h n) t D :=
      abs_avg_le _ _ (fun ω => abs_KhXX_le hK.2.1 hK.2.2.1 hpos c ω t k l) D
    have hbk : |bH K c (h n) t k D| ≤ cH K c (h n) t D :=
      abs_avg_le _ _ (fun ω => abs_KhX1_le hK.2.1 hK.2.2.1 hpos c ω t k) D
    have hbl : |bH K c (h n) t l D| ≤ cH K c (h n) t D :=
      abs_avg_le _ _ (fun ω => abs_KhX1_le hK.2.1 hK.2.2.1 hpos c ω t l) D
    have hc0 : 0 ≤ cH K c (h n) t D := avg_nonneg _ (fun ω => Kh_nonneg hK.2.1 hpos c _) D
    have hq : |bH K c (h n) t k D * bH K c (h n) t l D / cH K c (h n) t D| ≤
        cH K c (h n) t D := by
      rcases hc0.eq_or_lt with h0 | h0
      · rw [← h0, div_zero, abs_zero]
      · rw [abs_div, abs_mul, abs_of_pos h0, div_le_iff₀ h0]
        exact mul_le_mul hbk hbl (abs_nonneg _) hc0
    calc _ ≤ |AH K c (h n) t k l D| +
          |bH K c (h n) t k D * bH K c (h n) t l D / cH K c (h n) t D| := abs_sub _ _
      _ ≤ cH K c (h n) t D + cH K c (h n) t D := add_le_add hA hq
      _ = 2 * cH K c (h n) t D := by ring
  · have hA : ConvInProb (sampleLaw M c) (fun n D => AH K c (h n) t k l D)
        (pt M c f t * KMat K k l) :=
      wlln_Kh hcond t ht _ _ (fun n => ((measurable_Kh K (h n) c hK.1 t).mul
        (measurable_Xreg (h n) c t k)).mul (measurable_Xreg (h n) c t l))
        (mean_XX hcond t ht k l) (fun n ω => abs_KhXX_le hK.2.1 hK.2.2.1 (hc_h hcond n) c ω t k l)
    have hx3 : 2 * kappa K 0 * pt M c f t ≠ 0 := mul_ne_zero (by positivity) hp
    have := cip_sub_mul_div hA (cip_bH hcond t ht k) (cip_bH hcond t ht l) hc hx3
    convert this using 1
    rw [Mlim_eq]
    field_simp
    try ring
theorem cip_perV (hcond : Thm4Conditions M T γ c f K h Tn) (t : ℕ) (ht : (t : ℕ∞) ≤ T)
    (R : Resp) (k : Fin 3) :
    ConvInProb (sampleLaw M c) (fun n D => dH K c γ (Tn n) R (h n) t k D -
      bH K c (h n) t k D * eH K c γ (Tn n) R (h n) t D / cH K c (h n) t D)
      ((qt M T γ c f R t true - qt M T γ c f R t false) * wK K k) := by
  have hK := hc_K hcond
  have hk0 := (kappa_pos K hK).1
  have hc := cip_cH hcond t ht
  by_cases hp : pt M c f t = 0
  · rw [q_zero hcond t ht R true hp, q_zero hcond t ht R false hp, sub_self, zero_mul]
    have hG : ConvInProb (sampleLaw M c)
        (fun n D => avg (fun ω => Kh K (h n) c (Zt ω t) * |Gam γ (Tn n) R ω t|) D) 0 :=
      wlln_KhG hcond t ht R _ 0
        (fun n => (measurable_Kh K (h n) c hK.1 t).mul (measurable_Gam γ (Tn n) R t).abs)
        (mean_absG_zero hcond t ht R hp) (fun n ω => by
          rw [abs_mul, abs_abs, abs_of_nonneg (Kh_nonneg hK.2.1 (hc_h hcond n) c _)])
    have h2 := cip_const_mul 2 hG
    rw [mul_zero] at h2
    refine cip_of_abs_le h2 fun n D => ?_
    have hpos := hc_h hcond n
    have hd : |dH K c γ (Tn n) R (h n) t k D| ≤
        avg (fun ω => Kh K (h n) c (Zt ω t) * |Gam γ (Tn n) R ω t|) D :=
      abs_avg_le _ _ (fun ω => abs_KhX_le hK.2.1 hK.2.2.1 hpos c ω t k _) D
    have he : |eH K c γ (Tn n) R (h n) t D| ≤
        avg (fun ω => Kh K (h n) c (Zt ω t) * |Gam γ (Tn n) R ω t|) D :=
      abs_avg_le _ _ (fun ω => by rw [abs_mul, abs_of_nonneg (Kh_nonneg hK.2.1 hpos c _)]) D
    have hbk : |bH K c (h n) t k D| ≤ cH K c (h n) t D :=
      abs_avg_le _ _ (fun ω => abs_KhX1_le hK.2.1 hK.2.2.1 hpos c ω t k) D
    have hc0 : 0 ≤ cH K c (h n) t D := avg_nonneg _ (fun ω => Kh_nonneg hK.2.1 hpos c _) D
    have hq : |bH K c (h n) t k D * eH K c γ (Tn n) R (h n) t D / cH K c (h n) t D| ≤
        |eH K c γ (Tn n) R (h n) t D| := by
      rcases hc0.eq_or_lt with h0 | h0
      · rw [← h0, div_zero, abs_zero]; exact abs_nonneg _
      · rw [abs_div, abs_mul, abs_of_pos h0, div_le_iff₀ h0]
        calc |bH K c (h n) t k D| * |eH K c γ (Tn n) R (h n) t D| ≤
            cH K c (h n) t D * |eH K c γ (Tn n) R (h n) t D| :=
              mul_le_mul_of_nonneg_right hbk (abs_nonneg _)
          _ = _ := mul_comm _ _
    calc _ ≤ |dH K c γ (Tn n) R (h n) t k D| +
          |bH K c (h n) t k D * eH K c γ (Tn n) R (h n) t D / cH K c (h n) t D| := abs_sub _ _
      _ ≤ _ := add_le_add hd (hq.trans he)
      _ = _ := by ring
  · have hd : ConvInProb (sampleLaw M c) (fun n D => dH K c γ (Tn n) R (h n) t k D)
        (dV M T γ c f K R t k) :=
      wlln_KhG hcond t ht R _ _ (fun n => ((measurable_Kh K (h n) c hK.1 t).mul
        (measurable_Xreg (h n) c t k)).mul (measurable_Gam γ (Tn n) R t))
        (mean_XG hcond t ht R k) (fun n ω => abs_KhX_le hK.2.1 hK.2.2.1 (hc_h hcond n) c ω t k _)
    have he : ConvInProb (sampleLaw M c) (fun n D => eH K c γ (Tn n) R (h n) t D)
        (kappa K 0 * (qt M T γ c f R t true + qt M T γ c f R t false)) :=
      wlln_KhG hcond t ht R _ _ (fun n => (measurable_Kh K (h n) c hK.1 t).mul
        (measurable_Gam γ (Tn n) R t))
        (mean_G hcond t ht R) (fun n ω => by
          rw [abs_mul, abs_of_nonneg (Kh_nonneg hK.2.1 (hc_h hcond n) c _)])
    have hx3 : 2 * kappa K 0 * pt M c f t ≠ 0 := mul_ne_zero (by positivity) hp
    have := cip_sub_mul_div hd (cip_bH hcond t ht k) he hc hx3
    convert this using 1
    fin_cases k <;> simp [dV, vK, wK] <;> field_simp <;> ring
end per
section sum
variable {M : Model} {T : ℕ∞} {γ c : ℝ} {f : (t : ℕ) → PHist t → ℝ → ℝ} {K : ℝ → ℝ}
  {h : ℕ → ℝ} {Tn : ℕ → ℕ}
theorem abs_perM_le (hK : KernelOK K) {hh : ℝ} (hpos : 0 < hh) (t : ℕ) (k l : Fin 3) {n : ℕ}
    (D : Sample n) :
    |AH K c hh t k l D - bH K c hh t k D * bH K c hh t l D / cH K c hh t D| ≤
      2 * cH K c hh t D := by
  have hA : |AH K c hh t k l D| ≤ cH K c hh t D :=
    abs_avg_le _ _ (fun ω => abs_KhXX_le hK.2.1 hK.2.2.1 hpos c ω t k l) D
  have hbk : |bH K c hh t k D| ≤ cH K c hh t D :=
    abs_avg_le _ _ (fun ω => abs_KhX1_le hK.2.1 hK.2.2.1 hpos c ω t k) D
  have hbl : |bH K c hh t l D| ≤ cH K c hh t D :=
    abs_avg_le _ _ (fun ω => abs_KhX1_le hK.2.1 hK.2.2.1 hpos c ω t l) D
  have hc0 : 0 ≤ cH K c hh t D := avg_nonneg _ (fun ω => Kh_nonneg hK.2.1 hpos c _) D
  have hq : |bH K c hh t k D * bH K c hh t l D / cH K c hh t D| ≤ cH K c hh t D := by
    rcases hc0.eq_or_lt with h0 | h0
    · rw [← h0, div_zero, abs_zero]
    · rw [abs_div, abs_mul, abs_of_pos h0, div_le_iff₀ h0]
      exact mul_le_mul hbk hbl (abs_nonneg _) hc0
  calc _ ≤ |AH K c hh t k l D| + |bH K c hh t k D * bH K c hh t l D / cH K c hh t D| :=
        abs_sub _ _
    _ ≤ cH K c hh t D + cH K c hh t D := add_le_add hA hq
    _ = 2 * cH K c hh t D := by ring
theorem abs_perV_le (hK : KernelOK K) {hh : ℝ} (hpos : 0 < hh) (Tn' : ℕ) (R : Resp) (t : ℕ)
    (k : Fin 3) {n : ℕ} (D : Sample n) :
    |dH K c γ Tn' R hh t k D - bH K c hh t k D * eH K c γ Tn' R hh t D / cH K c hh t D| ≤
      2 * avg (fun ω => Kh K hh c (Zt ω t) * |Gam γ Tn' R ω t|) D := by
  have hd : |dH K c γ Tn' R hh t k D| ≤ avg (fun ω => Kh K hh c (Zt ω t) * |Gam γ Tn' R ω t|) D :=
    abs_avg_le _ _ (fun ω => abs_KhX_le hK.2.1 hK.2.2.1 hpos c ω t k _) D
  have he : |eH K c γ Tn' R hh t D| ≤ avg (fun ω => Kh K hh c (Zt ω t) * |Gam γ Tn' R ω t|) D :=
    abs_avg_le _ _ (fun ω => by rw [abs_mul, abs_of_nonneg (Kh_nonneg hK.2.1 hpos c _)]) D
  have hbk : |bH K c hh t k D| ≤ cH K c hh t D :=
    abs_avg_le _ _ (fun ω => abs_KhX1_le hK.2.1 hK.2.2.1 hpos c ω t k) D
  have hc0 : 0 ≤ cH K c hh t D := avg_nonneg _ (fun ω => Kh_nonneg hK.2.1 hpos c _) D
  have hq : |bH K c hh t k D * eH K c γ Tn' R hh t D / cH K c hh t D| ≤
      |eH K c γ Tn' R hh t D| := by
    rcases hc0.eq_or_lt with h0 | h0
    · rw [← h0, div_zero, abs_zero]; exact abs_nonneg _
    · rw [abs_div, abs_mul, abs_of_pos h0, div_le_iff₀ h0]
      calc |bH K c hh t k D| * |eH K c γ Tn' R hh t D| ≤
          cH K c hh t D * |eH K c γ Tn' R hh t D| :=
            mul_le_mul_of_nonneg_right hbk (abs_nonneg _)
        _ = _ := mul_comm _ _
  calc _ ≤ |dH K c γ Tn' R hh t k D| +
        |bH K c hh t k D * eH K c γ Tn' R hh t D / cH K c hh t D| := abs_sub _ _
    _ ≤ _ := add_le_add hd (hq.trans he)
    _ = _ := by ring
theorem cip_Memp (hcond : Thm4Conditions M T γ c f K h Tn) (k l : Fin 3) :
    ConvInProb (sampleLaw M c) (fun n D => Memp γ c K (h n) (Tn n) D k l)
      (Fdens M T γ c f c * Mlim K k l) := by
  have hK := hc_K hcond
  have hγ := hc_γ hcond
  have hsum : Fdens M T γ c f c * Mlim K k l = ∑' t : ℕ,
      (if (t : ℕ∞) ≤ T then γ ^ t * pt M c f t * Mlim K k l else 0) := by
    show (∑' t : ℕ, if (t : ℕ∞) ≤ T then γ ^ t * pt M c f t else 0) * Mlim K k l = _
    rw [← tsum_mul_right]
    congr 1; ext t; split_ifs <;> simp
  rw [hsum]
  have e : (fun n (D : Sample n) => Memp γ c K (h n) (Tn n) D k l) = fun n D =>
      ∑ t ∈ range (Tn n + 1), γ ^ t * (AH K c (h n) t k l D -
        bH K c (h n) t k D * bH K c (h n) t l D / cH K c (h n) t D) := by
    funext n D; exact Memp_eq K c γ (h n) (Tn n) D k l
  rw [e]
  refine cip_tsum (μ := sampleLaw M c) T Tn (hc_Tn hcond)
    (fun t n D => γ ^ t * (AH K c (h n) t k l D -
        bH K c (h n) t k D * bH K c (h n) t l D / cH K c (h n) t D))
    (fun t => if (t : ℕ∞) ≤ T then γ ^ t * pt M c f t * Mlim K k l else 0)
    (fun t ht => if_neg ht) ?_ ?_ ?_
  · refine ((summable_pt hcond).mul_right (Mlim K k l)).congr fun t => ?_
    split_ifs <;> simp
  · intro t ht
    rw [if_pos ht, mul_assoc]
    exact cip_const_mul (γ ^ t) (cip_perM hcond t ht k l)
  · intro ε hε
    obtain ⟨t0, ht0⟩ := loc_tail_run hcond (ε ^ 2 / 2) (by positivity)
    refine ⟨t0, ?_⟩
    filter_upwards [ht0, eventually_ge_atTop 1] with n hn hn1
    have hpos := hc_h hcond n
    have hgint : Integrable (fun ω => ∑ t ∈ Ioc t0 (Tn n), 2 * γ ^ t * Kh K (h n) c (Zt ω t))
        (law M c) :=
      integrable_finset_sum _ fun t _ => (integrable_Kh hK hpos t).const_mul _
    have hg0 : ∀ ω, 0 ≤ ∑ t ∈ Ioc t0 (Tn n), 2 * γ ^ t * Kh K (h n) c (Zt ω t) := fun ω =>
      Finset.sum_nonneg fun t _ => mul_nonneg (by positivity) (Kh_nonneg hK.2.1 hpos c _)
    have hY : ∀ D : Sample n, ∑ t ∈ Ioc t0 (Tn n), |γ ^ t * (AH K c (h n) t k l D -
        bH K c (h n) t k D * bH K c (h n) t l D / cH K c (h n) t D)| ≤
        avg (fun ω => ∑ t ∈ Ioc t0 (Tn n), 2 * γ ^ t * Kh K (h n) c (Zt ω t)) D := by
      intro D
      rw [avg_sum]
      refine Finset.sum_le_sum fun t _ => ?_
      rw [avg_const_mul, abs_mul, abs_of_pos (pow_pos hγ t)]
      have := abs_perM_le (c := c) hK hpos t k l D
      have h2 : 0 < γ ^ t := pow_pos hγ t
      calc γ ^ t * |AH K c (h n) t k l D -
            bH K c (h n) t k D * bH K c (h n) t l D / cH K c (h n) t D| ≤
          γ ^ t * (2 * cH K c (h n) t D) := by gcongr
        _ = _ := by unfold cH; ring
    refine (markov_avg (by omega) _ hgint hg0 _ hY hε).trans ?_
    apply ENNReal.ofReal_le_ofReal
    rw [div_le_iff₀ hε]
    have : ∫ ω, ∑ t ∈ Ioc t0 (Tn n), 2 * γ ^ t * Kh K (h n) c (Zt ω t) ∂(law M c) =
        2 * ∑ t ∈ Ioc t0 (Tn n), γ ^ t * ∫ ω, Kh K (h n) c (Zt ω t) ∂(law M c) := by
      rw [integral_finset_sum _ (fun t _ => (integrable_Kh hK hpos t).const_mul _),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [integral_const_mul]; ring
    rw [this]
    nlinarith [hn]
theorem cip_vemp (hcond : Thm4Conditions M T γ c f K h Tn) (R : Resp) (k : Fin 3) :
    ConvInProb (sampleLaw M c) (fun n D => vemp γ c K (h n) (Tn n) R D k)
      (gradSum M T γ c f R * wK K k) := by
  have hK := hc_K hcond
  have hγ := hc_γ hcond
  have hsum : gradSum M T γ c f R * wK K k = ∑' t : ℕ,
      (if (t : ℕ∞) ≤ T then γ ^ t * (qt M T γ c f R t true - qt M T γ c f R t false) * wK K k
        else 0) := by
    rw [gradSum_eq hcond R]
    unfold dsum
    rw [← (summable_qt hcond R true).tsum_sub (summable_qt hcond R false), ← tsum_mul_right]
    congr 1; ext t; split_ifs <;> ring
  rw [hsum]
  have e : (fun n (D : Sample n) => vemp γ c K (h n) (Tn n) R D k) = fun n D =>
      ∑ t ∈ range (Tn n + 1), γ ^ t * (dH K c γ (Tn n) R (h n) t k D -
        bH K c (h n) t k D * eH K c γ (Tn n) R (h n) t D / cH K c (h n) t D) := by
    funext n D; exact vemp_eq K c γ (h n) (Tn n) R D k
  rw [e]
  refine cip_tsum (μ := sampleLaw M c) T Tn (hc_Tn hcond)
    (fun t n D => γ ^ t * (dH K c γ (Tn n) R (h n) t k D -
        bH K c (h n) t k D * eH K c γ (Tn n) R (h n) t D / cH K c (h n) t D))
    (fun t => if (t : ℕ∞) ≤ T then
      γ ^ t * (qt M T γ c f R t true - qt M T γ c f R t false) * wK K k else 0)
    (fun t ht => if_neg ht) ?_ ?_ ?_
  · refine (((summable_qt hcond R true).sub (summable_qt hcond R false)).mul_right
      (wK K k)).congr fun t => ?_
    split_ifs <;> ring
  · intro t ht
    rw [if_pos ht, mul_assoc]
    exact cip_const_mul (γ ^ t) (cip_perV hcond t ht R k)
  · intro ε hε
    obtain ⟨t0, ht0⟩ := loc_tail_resp hcond R (ε ^ 2 / 2) (by positivity)
    refine ⟨t0, ?_⟩
    filter_upwards [ht0, eventually_ge_atTop 1] with n hn hn1
    obtain ⟨hint, hn⟩ := hn
    have hpos := hc_h hcond n
    have hgint : Integrable (fun ω => ∑ t ∈ Ioc t0 (Tn n),
        2 * γ ^ t * (Kh K (h n) c (Zt ω t) * |Gam γ (Tn n) R ω t|)) (law M c) :=
      integrable_finset_sum _ fun t ht => (hint t ht).const_mul _
    have hg0 : ∀ ω, 0 ≤ ∑ t ∈ Ioc t0 (Tn n),
        2 * γ ^ t * (Kh K (h n) c (Zt ω t) * |Gam γ (Tn n) R ω t|) := fun ω =>
      Finset.sum_nonneg fun t _ => mul_nonneg (by positivity)
        (mul_nonneg (Kh_nonneg hK.2.1 hpos c _) (abs_nonneg _))
    have hY : ∀ D : Sample n, ∑ t ∈ Ioc t0 (Tn n), |γ ^ t * (dH K c γ (Tn n) R (h n) t k D -
        bH K c (h n) t k D * eH K c γ (Tn n) R (h n) t D / cH K c (h n) t D)| ≤
        avg (fun ω => ∑ t ∈ Ioc t0 (Tn n),
          2 * γ ^ t * (Kh K (h n) c (Zt ω t) * |Gam γ (Tn n) R ω t|)) D := by
      intro D
      rw [avg_sum]
      refine Finset.sum_le_sum fun t _ => ?_
      rw [avg_const_mul, abs_mul, abs_of_pos (pow_pos hγ t)]
      have := abs_perV_le (c := c) (γ := γ) hK hpos (Tn n) R t k D
      have h2 : 0 < γ ^ t := pow_pos hγ t
      calc _ ≤ γ ^ t * (2 * avg (fun ω => Kh K (h n) c (Zt ω t) * |Gam γ (Tn n) R ω t|) D) := by
            gcongr
        _ = _ := by ring
    refine (markov_avg (by omega) _ hgint hg0 _ hY hε).trans ?_
    apply ENNReal.ofReal_le_ofReal
    rw [div_le_iff₀ hε]
    have : ∫ ω, ∑ t ∈ Ioc t0 (Tn n),
        2 * γ ^ t * (Kh K (h n) c (Zt ω t) * |Gam γ (Tn n) R ω t|) ∂(law M c) =
        2 * ∑ t ∈ Ioc t0 (Tn n), γ ^ t *
          ∫ ω, Kh K (h n) c (Zt ω t) * |Gam γ (Tn n) R ω t| ∂(law M c) := by
      rw [integral_finset_sum _ (fun t ht => (hint t ht).const_mul _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [integral_const_mul]; ring
    rw [this]
    nlinarith [hn]
end sum
section final
open Matrix
def matOf (v : (Fin 3 × Fin 3) ⊕ Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun k l => v (Sum.inl (k, l))
def phiInv (v : (Fin 3 × Fin 3) ⊕ Fin 3 → ℝ) : ℝ :=
  ((matOf v)⁻¹ *ᵥ (fun k => v (Sum.inr k))) 0
def phiDet (v : (Fin 3 × Fin 3) ⊕ Fin 3 → ℝ) : ℝ := (matOf v).det
theorem continuous_matOf : Continuous matOf :=
  continuous_pi fun k => continuous_pi fun l => continuous_apply _
theorem phiInv_continuousAt (x : (Fin 3 × Fin 3) ⊕ Fin 3 → ℝ) (hx : (matOf x).det ≠ 0) :
    ContinuousAt phiInv x := by
  have hinv : ContinuousAt (fun v => (matOf v)⁻¹) x :=
    (continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hx)).comp
      continuous_matOf.continuousAt
  unfold phiInv
  simp only [Matrix.mulVec, dotProduct]
  exact tendsto_finsetSum _ fun j _ =>
    ((continuous_apply j).continuousAt.comp ((continuous_apply 0).continuousAt.comp hinv)).mul
      (continuous_apply _).continuousAt
theorem phiDet_continuous : Continuous phiDet := continuous_matOf.matrix_det
variable {M : Model} {T : ℕ∞} {γ c : ℝ} {f : (t : ℕ) → PHist t → ℝ → ℝ} {K : ℝ → ℝ}
  {h : ℕ → ℝ} {Tn : ℕ → ℕ}
theorem tauHat_consistent (hcond : Thm4Conditions M T γ c f K h Tn) (R : Resp) :
    ConvInProb (sampleLaw M c) (fun n D => tauHat γ c K (h n) (Tn n) R D) (tauR M T γ c f R) := by
  have hK := hc_K hcond
  have hF := Fdens_pos hcond
  have hγ := hc_γ hcond
  let X : (Fin 3 × Fin 3) ⊕ Fin 3 → ∀ n, Sample n → ℝ :=
    Sum.elim (fun kl n D => Memp γ c K (h n) (Tn n) D kl.1 kl.2)
      (fun k n D => vemp γ c K (h n) (Tn n) R D k)
  let x : (Fin 3 × Fin 3) ⊕ Fin 3 → ℝ :=
    Sum.elim (fun kl => Fdens M T γ c f c * Mlim K kl.1 kl.2)
      (fun k => gradSum M T γ c f R * wK K k)
  have hX : ∀ i, ConvInProb (sampleLaw M c) (X i) (x i) := by
    rintro (⟨k, l⟩ | k)
    · exact cip_Memp hcond k l
    · exact cip_vemp hcond R k
  have hAx : matOf x = Fdens M T γ c f c • Mlim K := by
    ext k l; simp [x, matOf]
  have hdetx : (matOf x).det ≠ 0 := by
    rw [hAx, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hF.ne') (Mlim_det K hK).ne_zero
  have h1 := cip_map X x hX phiInv (phiInv_continuousAt x hdetx)
  have h2 := cip_map X x hX phiDet phiDet_continuous.continuousAt
  have hval : phiInv x = tauR M T γ c f R := by
    unfold phiInv
    rw [hAx]
    have hv : (fun k => x (Sum.inr k)) = gradSum M T γ c f R • wK K := by ext k; simp [x]
    have hinv : (Fdens M T γ c f c • Mlim K)⁻¹ = (Fdens M T γ c f c)⁻¹ • (Mlim K)⁻¹ := by
      apply Matrix.inv_eq_left_inv
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.nonsing_inv_mul _ (Mlim_det K hK), smul_smul,
        inv_mul_cancel₀ hF.ne', one_smul]
    rw [hv, hinv, Matrix.smul_mulVec, Matrix.mulVec_smul]
    have hw := Mlim_inv_w K hK
    rw [show wK K = ![kappa K 0 / 2, kappa K 1, kappa K 1 / 2] from rfl, hw, tauR_eq hcond R]
    simp [div_eq_mul_inv, mul_comm]
  rw [← hval]
  refine cip_congr h1 ?_
  have hd : 0 < |phiDet x| := abs_pos.2 hdetx
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h2 _ hd)
    (fun _ => bot_le) fun n => measure_mono fun D hD => ?_
  simp only [Set.mem_setOf_eq] at hD ⊢
  by_contra hcon
  apply hD
  have hdet : (Memp γ c K (h n) (Tn n) D).det ≠ 0 := by
    intro h0
    apply hcon
    have : phiDet (fun i => X i n D) = (Memp γ c K (h n) (Tn n) D).det := rfl
    rw [this, h0, zero_sub, abs_neg]
  rw [fwl_emp γ c K (h n) (Tn n) n R D hγ (hc_h hcond n) hK.2.1 (isUnit_iff_ne_zero.2 hdet)]
  simp only [phiInv, matOf, X, Sum.elim_inl, Sum.elim_inr]
  rfl
theorem consistency_main (M : Model) (T : ℕ∞) (γ c : ℝ) (f : (t : ℕ) → PHist t → ℝ → ℝ)
    (K : ℝ → ℝ) (h : ℕ → ℝ) (Tn : ℕ → ℕ)
    (hcond : Thm4Conditions M T γ c f K h Tn) :
    ConvInProb (sampleLaw M c) (fun n D => tauHatRD γ c K (h n) (Tn n) D)
      (ratio9 M T γ c f) := by
  have hY := tauHat_consistent hcond .Y
  have hA := tauHat_consistent hcond .A
  have hF := Fdens_pos hcond
  have hA0 : tauR M T γ c f .A ≠ 0 := by
    rw [tauR_eq hcond]; exact (div_pos (gradSum_A_pos hcond) hF).ne'
  have := cip_div hY hA hA0
  have hv : tauR M T γ c f .Y / tauR M T γ c f .A = ratio9 M T γ c f := by
    rw [tauR_eq hcond, tauR_eq hcond]
    unfold ratio9
    field_simp
  rw [← hv]
  exact this
end final
end CONC
end G2
end DynThreshRD
end
end
section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Finset Matrix
open scoped ENNReal Topology
noncomputable section
namespace DynThreshRD
namespace G2
namespace C23
section alg
variable {Tt : Type*} [Fintype Tt]
theorem per_id (g D e Q B c α : ℝ) (hz : c = 0 → B = 0 ∧ e = 0) :
    g - 2 * D - 2 * α * e + Q + 2 * α * B + α ^ 2 * c =
      (g - e ^ 2 / c) + (Q - B ^ 2 / c) - 2 * (D - e / c * B) +
        c * (e / c - B / c - α) ^ 2 := by
  by_cases hc : c = 0
  · obtain ⟨hB, he⟩ := hz hc
    subst hc hB he; simp; ring
  · field_simp; ring
def Mof (w cc : Tt → ℝ) (b : Tt → Fin 3 → ℝ) (A : Tt → Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  fun k l => ∑ t, w t * (A t k l - b t k * b t l / cc t)
def vof (w cc : Tt → ℝ) (b d : Tt → Fin 3 → ℝ) (e : Tt → ℝ) : Fin 3 → ℝ :=
  fun k => ∑ t, w t * (d t k - b t k * e t / cc t)
def Fof (w cc : Tt → ℝ) (b d : Tt → Fin 3 → ℝ) (e g : Tt → ℝ)
    (A : Tt → Matrix (Fin 3) (Fin 3) ℝ) (ψ : Fin 3 → ℝ) (α : Tt → ℝ) : ℝ :=
  ∑ t, w t * (g t - 2 * (ψ ⬝ᵥ d t) - 2 * α t * e t + ψ ⬝ᵥ (A t *ᵥ ψ) +
    2 * α t * (ψ ⬝ᵥ b t) + α t ^ 2 * cc t)
theorem quad_Mof (w cc : Tt → ℝ) (b : Tt → Fin 3 → ℝ) (A : Tt → Matrix (Fin 3) (Fin 3) ℝ)
    (u : Fin 3 → ℝ) :
    u ⬝ᵥ (Mof w cc b A *ᵥ u) = ∑ t, w t * (u ⬝ᵥ (A t *ᵥ u) - (u ⬝ᵥ b t) ^ 2 / cc t) := by
  simp only [Mof, dotProduct, mulVec, Fin.sum_univ_three, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  ring
theorem dot_vof (w cc : Tt → ℝ) (b d : Tt → Fin 3 → ℝ) (e : Tt → ℝ) (u : Fin 3 → ℝ) :
    u ⬝ᵥ vof w cc b d e = ∑ t, w t * (u ⬝ᵥ d t - e t / cc t * (u ⬝ᵥ b t)) := by
  simp only [vof, dotProduct, Fin.sum_univ_three, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  ring
theorem Fof_eq (w cc : Tt → ℝ) (b d : Tt → Fin 3 → ℝ) (e g : Tt → ℝ)
    (A : Tt → Matrix (Fin 3) (Fin 3) ℝ) (hz : ∀ t, cc t = 0 → b t = 0 ∧ e t = 0)
    (ψ : Fin 3 → ℝ) (α : Tt → ℝ) :
    Fof w cc b d e g A ψ α = ∑ t, w t * (g t - e t ^ 2 / cc t) +
      (ψ ⬝ᵥ (Mof w cc b A *ᵥ ψ) - 2 * (ψ ⬝ᵥ vof w cc b d e)) +
      ∑ t, w t * (cc t * (e t / cc t - (ψ ⬝ᵥ b t) / cc t - α t) ^ 2) := by
  rw [quad_Mof, dot_vof, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  unfold Fof
  refine Finset.sum_congr rfl fun t _ => ?_
  have hz' : cc t = 0 → ψ ⬝ᵥ b t = 0 ∧ e t = 0 := fun h0 => by
    obtain ⟨h1, h2⟩ := hz t h0; exact ⟨by rw [h1, dotProduct_zero], h2⟩
  rw [per_id (g t) (ψ ⬝ᵥ d t) (e t) (ψ ⬝ᵥ (A t *ᵥ ψ)) (ψ ⬝ᵥ b t) (cc t) (α t) hz']
  ring
theorem Mof_symm (w cc : Tt → ℝ) (b : Tt → Fin 3 → ℝ) (A : Tt → Matrix (Fin 3) (Fin 3) ℝ)
    (hA : ∀ t k l, A t k l = A t l k) : (Mof w cc b A)ᵀ = Mof w cc b A := by
  ext k l
  simp only [Matrix.transpose_apply, Mof]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hA t l k, mul_comm (b t l)]
theorem alg_core (w cc : Tt → ℝ) (b d : Tt → Fin 3 → ℝ) (e g : Tt → ℝ)
    (A : Tt → Matrix (Fin 3) (Fin 3) ℝ) (hw : ∀ t, 0 < w t)
    (hz : ∀ t, cc t = 0 → b t = 0 ∧ e t = 0) (hc : ∀ t, 0 ≤ cc t)
    (hA : ∀ t k l, A t k l = A t l k)
    (hpsd : ∀ t (u : Fin 3 → ℝ) (a : ℝ), 0 ≤ u ⬝ᵥ (A t *ᵥ u) + 2 * a * (u ⬝ᵥ b t) + a ^ 2 * cc t)
    (hdet : IsUnit (Mof w cc b A).det) :
    (∀ (ψ : Fin 3 → ℝ) (α α' : Tt → ℝ), (∀ t, cc t ≠ 0 → α t = α' t) →
      Fof w cc b d e g A ψ α = Fof w cc b d e g A ψ α') ∧
    (∀ (ψ : Fin 3 → ℝ) (α : Tt → ℝ),
      Fof w cc b d e g A ((Mof w cc b A)⁻¹ *ᵥ vof w cc b d e)
        (fun t => e t / cc t - (((Mof w cc b A)⁻¹ *ᵥ vof w cc b d e) ⬝ᵥ b t) / cc t) ≤
      Fof w cc b d e g A ψ α) ∧
    (∀ (ψ : Fin 3 → ℝ) (α : Tt → ℝ),
      Fof w cc b d e g A ψ α ≤ Fof w cc b d e g A ((Mof w cc b A)⁻¹ *ᵥ vof w cc b d e)
        (fun t => e t / cc t - (((Mof w cc b A)⁻¹ *ᵥ vof w cc b d e) ⬝ᵥ b t) / cc t) →
      ψ = (Mof w cc b A)⁻¹ *ᵥ vof w cc b d e ∧
        ∀ t, cc t ≠ 0 → α t = e t / cc t -
          (((Mof w cc b A)⁻¹ *ᵥ vof w cc b d e) ⬝ᵥ b t) / cc t) := by
  set M := Mof w cc b A with hM
  set v := vof w cc b d e with hv
  set ψs := M⁻¹ *ᵥ v with hψs
  set C := ∑ t, w t * (g t - e t ^ 2 / cc t) with hC
  set S : (Fin 3 → ℝ) → (Tt → ℝ) → ℝ :=
    fun ψ α => ∑ t, w t * (cc t * (e t / cc t - (ψ ⬝ᵥ b t) / cc t - α t) ^ 2) with hS
  have hF : ∀ ψ α, Fof w cc b d e g A ψ α = C + (ψ ⬝ᵥ (M *ᵥ ψ) - 2 * (ψ ⬝ᵥ v)) + S ψ α :=
    fun ψ α => Fof_eq w cc b d e g A hz ψ α
  have hSnn : ∀ ψ α, 0 ≤ S ψ α := fun ψ α => Finset.sum_nonneg fun t _ =>
    mul_nonneg (hw t).le (mul_nonneg (hc t) (sq_nonneg _))
  have hSs : S ψs (fun t => e t / cc t - (ψs ⬝ᵥ b t) / cc t) = 0 := by
    simp [hS]
  have hpsdt : ∀ t (u : Fin 3 → ℝ), 0 ≤ u ⬝ᵥ (A t *ᵥ u) - (u ⬝ᵥ b t) ^ 2 / cc t := by
    intro t u
    by_cases h0 : cc t = 0
    · have := hpsd t u 0; rw [h0, div_zero, sub_zero]; simpa using this
    · have := hpsd t u (-(u ⬝ᵥ b t) / cc t)
      have hcp : 0 < cc t := lt_of_le_of_ne (hc t) (Ne.symm h0)
      have e1 : u ⬝ᵥ (A t *ᵥ u) + 2 * (-(u ⬝ᵥ b t) / cc t) * (u ⬝ᵥ b t) +
          (-(u ⬝ᵥ b t) / cc t) ^ 2 * cc t = u ⬝ᵥ (A t *ᵥ u) - (u ⬝ᵥ b t) ^ 2 / cc t := by
        field_simp; ring
      linarith
  have hQnn : ∀ u, 0 ≤ u ⬝ᵥ (M *ᵥ u) := fun u => by
    rw [hM, quad_Mof]
    exact Finset.sum_nonneg fun t _ => mul_nonneg (hw t).le (hpsdt t u)
  have hsym : Mᵀ = M := Mof_symm w cc b A hA
  have hMψ : M *ᵥ ψs = v := by
    rw [hψs, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hquad : ∀ ψ, ψ ⬝ᵥ (M *ᵥ ψ) - 2 * (ψ ⬝ᵥ v) =
      (ψ - ψs) ⬝ᵥ (M *ᵥ (ψ - ψs)) - ψs ⬝ᵥ (M *ᵥ ψs) := by
    intro ψ
    have hs : ψs ⬝ᵥ (M *ᵥ ψ) = ψ ⬝ᵥ (M *ᵥ ψs) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, dotProduct_comm]
    rw [← hMψ, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hs]
    ring
  have hPSD : M.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]; exact hsym
    · simpa using hQnn x
  refine ⟨?_, ?_, ?_⟩
  · intro ψ α α' hαα'
    rw [hF, hF]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h0 : cc t = 0
    · rw [h0]; ring
    · rw [hαα' t h0]
  · intro ψ α
    rw [hF, hF, hSs, hquad, hquad, sub_self]
    simp only [Matrix.mulVec_zero, dotProduct_zero]
    linarith [hQnn (ψ - ψs), hSnn ψ α]
  · intro ψ α hle
    rw [hF, hF, hSs, hquad, hquad, sub_self] at hle
    simp only [Matrix.mulVec_zero, dotProduct_zero] at hle
    have hQ := hQnn (ψ - ψs)
    have hSn := hSnn ψ α
    have hQ0 : (ψ - ψs) ⬝ᵥ (M *ᵥ (ψ - ψs)) = 0 := by linarith
    have hS0 : S ψ α = 0 := by linarith
    have hMu : M *ᵥ (ψ - ψs) = 0 := by
      have := (hPSD.dotProduct_mulVec_zero_iff (ψ - ψs)).1 (by simpa using hQ0)
      exact this
    have hu : ψ - ψs = 0 := by
      calc ψ - ψs = M⁻¹ *ᵥ (M *ᵥ (ψ - ψs)) := by
            rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
        _ = 0 := by rw [hMu, Matrix.mulVec_zero]
    have hψ : ψ = ψs := sub_eq_zero.mp hu
    refine ⟨hψ, fun t ht => ?_⟩
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ =>
      mul_nonneg (hw t).le (mul_nonneg (hc t) (sq_nonneg _)))).mp hS0 t (Finset.mem_univ t)
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h (hw t).ne'
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h ht
    rw [pow_eq_zero_iff (by norm_num), hψ] at h
    linarith
end alg
section quad
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
theorem quad_integral (κ y : Ω → ℝ) (X : Ω → Fin 3 → ℝ)
    (h0 : Integrable (fun ω => κ ω * y ω ^ 2) μ)
    (h1 : ∀ k, Integrable (fun ω => κ ω * X ω k * y ω) μ)
    (h2 : Integrable (fun ω => κ ω * y ω) μ)
    (h3 : ∀ k l, Integrable (fun ω => κ ω * X ω k * X ω l) μ)
    (h4 : ∀ k, Integrable (fun ω => κ ω * X ω k) μ)
    (h5 : Integrable κ μ) (ψ : Fin 3 → ℝ) (a : ℝ) :
    Integrable (fun ω => κ ω * (y ω - ψ ⬝ᵥ X ω - a) ^ 2) μ ∧
    ∫ ω, κ ω * (y ω - ψ ⬝ᵥ X ω - a) ^ 2 ∂μ =
      ∫ ω, κ ω * y ω ^ 2 ∂μ - 2 * (ψ ⬝ᵥ fun k => ∫ ω, κ ω * X ω k * y ω ∂μ)
        - 2 * a * ∫ ω, κ ω * y ω ∂μ
        + ψ ⬝ᵥ ((Matrix.of fun k l => ∫ ω, κ ω * X ω k * X ω l ∂μ) *ᵥ ψ)
        + 2 * a * (ψ ⬝ᵥ fun k => ∫ ω, κ ω * X ω k ∂μ) + a ^ 2 * ∫ ω, κ ω ∂μ := by
  have hpt : (fun ω => κ ω * (y ω - ψ ⬝ᵥ X ω - a) ^ 2) = fun ω =>
      κ ω * y ω ^ 2 - 2 * (∑ k, ψ k * (κ ω * X ω k * y ω)) - 2 * a * (κ ω * y ω)
        + ∑ k, ∑ l, ψ k * ψ l * (κ ω * X ω k * X ω l)
        + 2 * a * (∑ k, ψ k * (κ ω * X ω k)) + a ^ 2 * κ ω := by
    funext ω
    simp only [dotProduct, Fin.sum_univ_three]
    ring
  have i1 : Integrable (fun ω => ∑ k, ψ k * (κ ω * X ω k * y ω)) μ :=
    integrable_finsetSum _ fun k _ => (h1 k).const_mul _
  have i3 : Integrable (fun ω => ∑ k, ∑ l, ψ k * ψ l * (κ ω * X ω k * X ω l)) μ :=
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => (h3 k l).const_mul _
  have i4 : Integrable (fun ω => ∑ k, ψ k * (κ ω * X ω k)) μ :=
    integrable_finsetSum _ fun k _ => (h4 k).const_mul _
  have iall := ((((h0.sub (i1.const_mul 2)).sub (h2.const_mul (2 * a))).add i3).add
    (i4.const_mul (2 * a))).add (h5.const_mul (a ^ 2))
  refine ⟨by rw [hpt]; exact iall, ?_⟩
  rw [hpt, integral_add _ (h5.const_mul _), integral_add _ (i4.const_mul _),
    integral_add _ i3, integral_sub _ (h2.const_mul _), integral_sub h0 (i1.const_mul _)]
  rotate_left
  · exact (h0.sub (i1.const_mul 2))
  · exact ((h0.sub (i1.const_mul 2)).sub (h2.const_mul (2 * a)))
  · exact (((h0.sub (i1.const_mul 2)).sub (h2.const_mul (2 * a))).add i3)
  · exact ((((h0.sub (i1.const_mul 2)).sub (h2.const_mul (2 * a))).add i3).add
      (i4.const_mul (2 * a)))
  rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_finsetSum _ (fun k _ => (h1 k).const_mul _),
    integral_finsetSum _ (fun k _ => integrable_finsetSum _ fun l _ => (h3 k l).const_mul _),
    integral_finsetSum _ (fun k _ => (h4 k).const_mul _)]
  simp_rw [integral_finsetSum _ (fun l _ => (h3 _ l).const_mul _), integral_const_mul]
  simp only [dotProduct, mulVec, Matrix.of_apply, Fin.sum_univ_three]
  ring
theorem cross_integral (κ F G : Ω → ℝ) (m1 m2 : ℝ)
    (hFG : Integrable (fun ω => κ ω * F ω * G ω) μ) (hF : Integrable (fun ω => κ ω * F ω) μ)
    (hG : Integrable (fun ω => κ ω * G ω) μ) (hκ : Integrable κ μ) :
    ∫ ω, κ ω * (F ω - m1) * (G ω - m2) ∂μ =
      ∫ ω, κ ω * F ω * G ω ∂μ - m2 * ∫ ω, κ ω * F ω ∂μ - m1 * ∫ ω, κ ω * G ω ∂μ
        + m1 * m2 * ∫ ω, κ ω ∂μ := by
  have hpt : (fun ω => κ ω * (F ω - m1) * (G ω - m2)) = fun ω =>
      κ ω * F ω * G ω - m2 * (κ ω * F ω) - m1 * (κ ω * G ω) + m1 * m2 * κ ω := by
    funext ω; ring
  rw [hpt, integral_add _ (hκ.const_mul _), integral_sub _ (hG.const_mul _),
    integral_sub hFG (hF.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul]
  · exact hFG.sub (hF.const_mul _)
  · exact (hFG.sub (hF.const_mul _)).sub (hG.const_mul _)
theorem cross1_integral (κ F G : Ω → ℝ) (m1 : ℝ)
    (hFG : Integrable (fun ω => κ ω * F ω * G ω) μ) (hG : Integrable (fun ω => κ ω * G ω) μ) :
    ∫ ω, κ ω * (F ω - m1) * G ω ∂μ =
      ∫ ω, κ ω * F ω * G ω ∂μ - m1 * ∫ ω, κ ω * G ω ∂μ := by
  have hpt : (fun ω => κ ω * (F ω - m1) * G ω) = fun ω =>
      κ ω * F ω * G ω - m1 * (κ ω * G ω) := by
    funext ω; ring
  rw [hpt, integral_sub hFG (hG.const_mul _), integral_const_mul]
theorem integral_mul_eq_zero (κ F : Ω → ℝ) (hκ0 : 0 ≤ κ) (hκ : Integrable κ μ)
    (h0 : ∫ ω, κ ω ∂μ = 0) : ∫ ω, κ ω * F ω ∂μ = 0 := by
  have hae : κ =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hκ0 hκ).1 h0
  refine integral_eq_zero_of_ae (hae.mono fun ω hω => ?_)
  simp only [Pi.zero_apply] at hω ⊢; rw [hω, zero_mul]
end quad
section basic
theorem measurable_Zt (t : ℕ) : Measurable (fun ω : ℕ → Obs => Zt ω t) :=
  measurable_fst.comp (measurable_pi_apply (t + 1))
theorem measurable_kw (K : ℝ → ℝ) (h c : ℝ) (hK : Continuous K) : Measurable (kw K h c) := by
  unfold kw
  refine Measurable.ite (measurableSet_singleton ⊥) measurable_const ?_
  exact hK.measurable.comp (((measurable_ereal_toReal.sub_const c).abs).div_const h)
theorem measurable_Kh (K : ℝ → ℝ) (h c : ℝ) (hK : Continuous K) (t : ℕ) :
    Measurable (fun ω : ℕ → Obs => Kh K h c (Zt ω t)) :=
  ((measurable_kw K h c hK).div_const h).comp (measurable_Zt t)
theorem measurable_At (t : ℕ) : Measurable (fun ω : ℕ → Obs => At ω t) := by
  have h1 : Measurable (fun ω : ℕ → Obs => (ω (t + 1)).2.1) :=
    measurable_snd.fst.comp (measurable_pi_apply (t + 1))
  exact (Measurable.of_discrete (f := fun b : Bool => if b then (1 : ℝ) else 0)).comp h1
theorem measurable_Yt (t : ℕ) : Measurable (fun ω : ℕ → Obs => Yt ω t) :=
  measurable_snd.snd.comp (measurable_pi_apply (t + 1))
theorem measurable_Rat (R : Resp) (t : ℕ) : Measurable (fun ω : ℕ → Obs => R.at ω t) := by
  cases R
  · exact measurable_Yt t
  · exact measurable_At t
theorem measurable_Ut (h c : ℝ) (t : ℕ) : Measurable (fun ω : ℕ → Obs => Ut h c ω t) :=
  ((measurable_ereal_toReal.comp (measurable_Zt t)).sub_const c).div_const h
theorem measurable_indGe (c : ℝ) (t : ℕ) :
    Measurable (fun ω : ℕ → Obs => indGe c (Zt ω t)) := by
  unfold indGe
  exact (Measurable.ite measurableSet_Ici measurable_const measurable_const).comp (measurable_Zt t)
theorem measurable_sideInd (s : Bool) (c : ℝ) (t : ℕ) :
    Measurable (fun ω : ℕ → Obs => sideInd s c (Zt ω t)) := by
  unfold sideInd
  cases s
  · exact measurable_const.sub (measurable_indGe c t)
  · exact measurable_indGe c t
theorem measurable_Gam (γ : ℝ) (Tn : ℕ) (R : Resp) (t : ℕ) :
    Measurable (fun ω : ℕ → Obs => Gam γ Tn R ω t) := by
  unfold Gam
  exact Finset.measurable_sum _ fun s _ => measurable_const.mul (measurable_Rat R (t + s))
theorem measurable_Xreg (h c : ℝ) (t : ℕ) (k : Fin 3) :
    Measurable (fun ω : ℕ → Obs => Xreg h c ω t k) := by
  fin_cases k
  · exact measurable_At t
  · exact measurable_Ut h c t
  · exact (measurable_At t).mul (measurable_Ut h c t)
variable {K : ℝ → ℝ} {Kmax : ℝ} (hK0 : ∀ u, 0 ≤ K u) (hKmax : ∀ u, K u ≤ Kmax)
  (hKs : ∀ u, 1 < |u| → K u = 0) {h : ℝ} (hh : 0 < h) (c : ℝ)
include hK0 hh in
theorem Kh_nonneg (z : EReal) : 0 ≤ Kh K h c z := by
  unfold Kh kw
  split_ifs
  · simp
  · exact div_nonneg (hK0 _) hh.le
include hK0 hKmax hh in
theorem Kh_le (z : EReal) : Kh K h c z ≤ Kmax / h := by
  unfold Kh kw
  split_ifs
  · simp only [zero_div]; exact div_nonneg ((hK0 0).trans (hKmax 0)) hh.le
  · exact div_le_div_of_nonneg_right (hKmax _) hh.le
include hKs hh in
theorem Ut_le_of_Kh_ne (ω : ℕ → Obs) (t : ℕ) (hne : Kh K h c (Zt ω t) ≠ 0) :
    |Ut h c ω t| ≤ 1 := by
  unfold Kh kw at hne
  split_ifs at hne with hb
  · simp at hne
  · have hK : K (|(Zt ω t).toReal - c| / h) ≠ 0 := by
      intro h0; apply hne; rw [h0, zero_div]
    have : ¬ 1 < |(|(Zt ω t).toReal - c| / h)| := fun h1 => hK (hKs _ h1)
    push Not at this
    unfold Ut zc
    rw [abs_div, abs_of_pos hh] at this ⊢
    rwa [abs_abs] at this
theorem At_cases (ω : ℕ → Obs) (t : ℕ) : At ω t = 0 ∨ At ω t = 1 := by
  unfold At; split_ifs <;> simp
theorem abs_At_le (ω : ℕ → Obs) (t : ℕ) : |At ω t| ≤ 1 := by
  rcases At_cases ω t with h0 | h0 <;> rw [h0] <;> simp
include hKs hh in
theorem Xreg_le_of_Kh_ne (ω : ℕ → Obs) (t : ℕ) (hne : Kh K h c (Zt ω t) ≠ 0) (k : Fin 3) :
    |Xreg h c ω t k| ≤ 1 := by
  have hU := Ut_le_of_Kh_ne hKs hh c ω t hne
  have hA := abs_At_le ω t
  fin_cases k
  · simpa [Xreg] using hA
  · simpa [Xreg] using hU
  · simp only [Xreg, Fin.reduceFinMk, Matrix.cons_val, abs_mul]
    exact mul_le_one₀ hA (abs_nonneg _) hU
include hK0 hKs hh in
theorem abs_KhX_le (ω : ℕ → Obs) (t : ℕ) (k : Fin 3) (G : ℝ) :
    |Kh K h c (Zt ω t) * Xreg h c ω t k * G| ≤ Kh K h c (Zt ω t) * |G| := by
  by_cases h0 : Kh K h c (Zt ω t) = 0
  · simp [h0]
  · rw [abs_mul, abs_mul, abs_of_nonneg (Kh_nonneg hK0 hh c _)]
    have := Xreg_le_of_Kh_ne hKs hh c ω t h0 k
    have h1 := Kh_nonneg hK0 hh c (Zt ω t)
    calc Kh K h c (Zt ω t) * |Xreg h c ω t k| * |G| ≤ Kh K h c (Zt ω t) * 1 * |G| := by gcongr
      _ = _ := by ring
include hK0 hKs hh in
theorem abs_KhXX_le (ω : ℕ → Obs) (t : ℕ) (k l : Fin 3) :
    |Kh K h c (Zt ω t) * Xreg h c ω t k * Xreg h c ω t l| ≤ Kh K h c (Zt ω t) := by
  by_cases h0 : Kh K h c (Zt ω t) = 0
  · simp [h0]
  · have := abs_KhX_le hK0 hKs hh c ω t k (Xreg h c ω t l)
    have h2 := Xreg_le_of_Kh_ne hKs hh c ω t h0 l
    have h1 := Kh_nonneg hK0 hh c (Zt ω t)
    calc _ ≤ Kh K h c (Zt ω t) * |Xreg h c ω t l| := this
      _ ≤ Kh K h c (Zt ω t) * 1 := by gcongr
      _ = _ := mul_one _
include hK0 hKs hh in
theorem abs_KhX1_le (ω : ℕ → Obs) (t : ℕ) (k : Fin 3) :
    |Kh K h c (Zt ω t) * Xreg h c ω t k| ≤ Kh K h c (Zt ω t) := by
  have := abs_KhX_le hK0 hKs hh c ω t k 1
  simpa using this
include hK0 hKs hh in
theorem abs_Kh_side_U_le (ω : ℕ → Obs) (t : ℕ) (s : Bool) (j : ℕ) (G : ℝ) :
    |Kh K h c (Zt ω t) * sideInd s c (Zt ω t) * Ut h c ω t ^ j * G| ≤
      Kh K h c (Zt ω t) * |G| := by
  by_cases h0 : Kh K h c (Zt ω t) = 0
  · simp [h0]
  · have hU := Ut_le_of_Kh_ne hKs hh c ω t h0
    have hs : |sideInd s c (Zt ω t)| ≤ 1 := by
      unfold sideInd indGe; cases s <;> split_ifs <;> simp
    have h1 := Kh_nonneg hK0 hh c (Zt ω t)
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg h1, abs_pow]
    have hUj : |Ut h c ω t| ^ j ≤ 1 := pow_le_one₀ (abs_nonneg _) hU
    calc Kh K h c (Zt ω t) * |sideInd s c (Zt ω t)| * |Ut h c ω t| ^ j * |G|
        ≤ Kh K h c (Zt ω t) * 1 * 1 * |G| := by gcongr
      _ = _ := by ring
end basic
section means
variable {K : ℝ → ℝ}
def alpha (s : Bool) (k : Fin 3) : ℝ := ![if s then 1 else 0, 1, if s then 1 else 0] k
def ex (k : Fin 3) : ℕ := ![0, 1, 1] k
def KMat (K : ℝ → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![kappa K 0, kappa K 1, kappa K 1;
     kappa K 1, 2 * kappa K 2, kappa K 2;
     kappa K 1, kappa K 2, kappa K 2]
def vK (K : ℝ → ℝ) : Fin 3 → ℝ := ![kappa K 0, 0, kappa K 1]
def wK (K : ℝ → ℝ) : Fin 3 → ℝ := ![kappa K 0 / 2, kappa K 1, kappa K 1 / 2]
theorem Mlim_eq (K : ℝ → ℝ) (k l : Fin 3) :
    Mlim K k l = KMat K k l - 1 / (2 * kappa K 0) * (vK K k * vK K l) := by
  simp only [Mlim, KMat, vK, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]
theorem sideSign_zero (s : Bool) : sideSign s 0 = 1 := by cases s <;> simp [sideSign]
theorem pw_XXG (h c : ℝ) (ω : ℕ → Obs) (t : ℕ) (hA : At ω t = indGe c (Zt ω t))
    (k l : Fin 3) (G : ℝ) :
    Kh K h c (Zt ω t) * Xreg h c ω t k * Xreg h c ω t l * G =
      alpha true k * alpha true l *
          (Kh K h c (Zt ω t) * sideInd true c (Zt ω t) * Ut h c ω t ^ (ex k + ex l) * G) +
        alpha false k * alpha false l *
          (Kh K h c (Zt ω t) * sideInd false c (Zt ω t) * Ut h c ω t ^ (ex k + ex l) * G) := by
  simp only [sideInd, if_true, Bool.false_eq_true, if_false, Xreg, hA]
  unfold indGe
  split_ifs <;> fin_cases k <;> fin_cases l <;> simp [alpha, ex] <;> (ring_nf; try simp)
theorem pw_XG (h c : ℝ) (ω : ℕ → Obs) (t : ℕ) (hA : At ω t = indGe c (Zt ω t))
    (k : Fin 3) (G : ℝ) :
    Kh K h c (Zt ω t) * Xreg h c ω t k * G =
      alpha true k * (Kh K h c (Zt ω t) * sideInd true c (Zt ω t) * Ut h c ω t ^ ex k * G) +
        alpha false k *
          (Kh K h c (Zt ω t) * sideInd false c (Zt ω t) * Ut h c ω t ^ ex k * G) := by
  simp only [sideInd, if_true, Bool.false_eq_true, if_false, Xreg, hA]
  unfold indGe
  split_ifs <;> fin_cases k <;> simp [alpha, ex] <;> (ring_nf; try simp)
theorem pw_G (h c : ℝ) (ω : ℕ → Obs) (t : ℕ) (G : ℝ) :
    Kh K h c (Zt ω t) * G =
      Kh K h c (Zt ω t) * sideInd true c (Zt ω t) * Ut h c ω t ^ 0 * G +
        Kh K h c (Zt ω t) * sideInd false c (Zt ω t) * Ut h c ω t ^ 0 * G := by
  simp only [sideInd, if_true, Bool.false_eq_true, if_false]; ring
variable {M : Model} {T : ℕ∞} {γ c : ℝ} {f : (t : ℕ) → PHist t → ℝ → ℝ}
  {h : ℕ → ℝ} {Tn : ℕ → ℕ}
theorem hc_K (hcond : Thm4Conditions M T γ c f K h Tn) : KernelOK K := by
  obtain ⟨_, _, _, ⟨η, Bf, Bm2, hA5⟩, _⟩ := hcond
  exact hA5.1
theorem hc_h (hcond : Thm4Conditions M T γ c f K h Tn) : ∀ n, 0 < h n := hcond.2.2.2.2.2.1
theorem hc_nh (hcond : Thm4Conditions M T γ c f K h Tn) :
    Tendsto (fun n : ℕ => (n : ℝ) * h n) atTop atTop := hcond.2.2.2.2.2.2.2.1
theorem hc_Tn (hcond : Thm4Conditions M T γ c f K h Tn) : ObservedHorizon T Tn :=
  hcond.2.2.2.2.1
theorem hc_γ (hcond : Thm4Conditions M T γ c f K h Tn) : 0 < γ := hcond.1.1
theorem integrable_of_le_Kh (hK : KernelOK K) {hh : ℝ} (hpos : 0 < hh) (t : ℕ)
    (F : (ℕ → Obs) → ℝ) (hF : Measurable F) (hFb : ∀ ω, |F ω| ≤ Kh K hh c (Zt ω t)) :
    Integrable F (law M c) := by
  obtain ⟨Kmax, -, hKmax⟩ := kernel_bdd K hK
  refine (integrable_const (Kmax / hh)).mono' hF.aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact (hFb ω).trans (Kh_le hK.2.1 hKmax hpos c _)
theorem abs_le_one_add_sq (G : ℝ) : |G| ≤ 1 + G ^ 2 := by
  nlinarith [abs_nonneg G, sq_abs G]
theorem integrable_of_le_KhG (hK : KernelOK K) {hh : ℝ} (hpos : 0 < hh) (t : ℕ)
    (G : (ℕ → Obs) → ℝ) (hGm : Measurable G)
    (hG2 : Integrable (fun ω => Kh K hh c (Zt ω t) * G ω ^ 2) (law M c))
    (F : (ℕ → Obs) → ℝ) (hF : Measurable F) (hFb : ∀ ω, |F ω| ≤ Kh K hh c (Zt ω t) * |G ω|) :
    Integrable F (law M c) := by
  have h1 : Integrable (fun ω => Kh K hh c (Zt ω t)) (law M c) :=
    integrable_of_le_Kh hK hpos t _ (measurable_Kh K hh c hK.1 t) fun ω => by
      rw [abs_of_nonneg (Kh_nonneg hK.2.1 hpos c _)]
  refine (h1.add hG2).mono' hF.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  refine (hFb ω).trans ?_
  have := Kh_nonneg hK.2.1 hpos c (Zt ω t)
  have h2 := abs_le_one_add_sq (G ω)
  calc Kh K hh c (Zt ω t) * |G ω| ≤ Kh K hh c (Zt ω t) * (1 + G ω ^ 2) := by gcongr
    _ = _ := by simp only [Pi.add_apply]; ring
theorem integrable_run (hK : KernelOK K) {hh : ℝ} (hpos : 0 < hh) (t : ℕ) (s : Bool) (j : ℕ) :
    Integrable (fun ω => Kh K hh c (Zt ω t) * sideInd s c (Zt ω t) * Ut hh c ω t ^ j)
      (law M c) := by
  refine integrable_of_le_Kh hK hpos t _ ?_ fun ω => ?_
  · exact ((measurable_Kh K hh c hK.1 t).mul (measurable_sideInd s c t)).mul
      ((measurable_Ut hh c t).pow_const j)
  · simpa using abs_Kh_side_U_le hK.2.1 hK.2.2.1 hpos c ω t s j 1
theorem integrable_resp (hK : KernelOK K) {hh : ℝ} (hpos : 0 < hh) (t : ℕ) (Tn' : ℕ) (R : Resp)
    (hG2 : Integrable (fun ω => Kh K hh c (Zt ω t) * Gam γ Tn' R ω t ^ 2) (law M c))
    (s : Bool) (j : ℕ) :
    Integrable (fun ω => Kh K hh c (Zt ω t) * sideInd s c (Zt ω t) * Ut hh c ω t ^ j *
      Gam γ Tn' R ω t) (law M c) := by
  refine integrable_of_le_KhG hK hpos t _ (measurable_Gam γ Tn' R t) hG2 _ ?_ fun ω => ?_
  · exact (((measurable_Kh K hh c hK.1 t).mul (measurable_sideInd s c t)).mul
      ((measurable_Ut hh c t).pow_const j)).mul (measurable_Gam γ Tn' R t)
  · exact abs_Kh_side_U_le hK.2.1 hK.2.2.1 hpos c ω t s j _
theorem mean_XX (hcond : Thm4Conditions M T γ c f K h Tn) (t : ℕ) (ht : (t : ℕ∞) ≤ T)
    (k l : Fin 3) :
    Tendsto (fun n => ∫ ω, Kh K (h n) c (Zt ω t) * Xreg (h n) c ω t k * Xreg (h n) c ω t l
      ∂(law M c)) atTop (𝓝 (pt M c f t * KMat K k l)) := by
  have hK := hc_K hcond
  have e : ∀ n, ∫ ω, Kh K (h n) c (Zt ω t) * Xreg (h n) c ω t k * Xreg (h n) c ω t l
      ∂(law M c) = alpha true k * alpha true l * ∫ ω, Kh K (h n) c (Zt ω t) *
          sideInd true c (Zt ω t) * Ut (h n) c ω t ^ (ex k + ex l) ∂(law M c) +
        alpha false k * alpha false l * ∫ ω, Kh K (h n) c (Zt ω t) *
          sideInd false c (Zt ω t) * Ut (h n) c ω t ^ (ex k + ex l) ∂(law M c) := by
    intro n
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((integrable_run hK (hc_h hcond n) t true _).const_mul _)
        ((integrable_run hK (hc_h hcond n) t false _).const_mul _)]
    refine integral_congr_ae ((ae_At M c).mono fun ω hω => ?_)
    have := pw_XXG (K := K) (h n) c ω t (hω t) k l 1
    simpa using this
  have hlim := ((loc_run hcond t ht (ex k + ex l) true).const_mul (alpha true k * alpha true l)).add
    ((loc_run hcond t ht (ex k + ex l) false).const_mul (alpha false k * alpha false l))
  have hval : alpha true k * alpha true l *
        (sideSign true (ex k + ex l) * kappa K (ex k + ex l) * pt M c f t) +
      alpha false k * alpha false l *
        (sideSign false (ex k + ex l) * kappa K (ex k + ex l) * pt M c f t) =
      pt M c f t * KMat K k l := by
    fin_cases k <;> fin_cases l <;> simp [alpha, ex, sideSign, KMat] <;> ring
  rw [hval] at hlim
  exact hlim.congr fun n => (e n).symm
theorem mean_X (hcond : Thm4Conditions M T γ c f K h Tn) (t : ℕ) (ht : (t : ℕ∞) ≤ T)
    (k : Fin 3) :
    Tendsto (fun n => ∫ ω, Kh K (h n) c (Zt ω t) * Xreg (h n) c ω t k
      ∂(law M c)) atTop (𝓝 (pt M c f t * vK K k)) := by
  have hK := hc_K hcond
  have e : ∀ n, ∫ ω, Kh K (h n) c (Zt ω t) * Xreg (h n) c ω t k
      ∂(law M c) = alpha true k * ∫ ω, Kh K (h n) c (Zt ω t) *
          sideInd true c (Zt ω t) * Ut (h n) c ω t ^ ex k ∂(law M c) +
        alpha false k * ∫ ω, Kh K (h n) c (Zt ω t) *
          sideInd false c (Zt ω t) * Ut (h n) c ω t ^ ex k ∂(law M c) := by
    intro n
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((integrable_run hK (hc_h hcond n) t true _).const_mul _)
        ((integrable_run hK (hc_h hcond n) t false _).const_mul _)]
    refine integral_congr_ae ((ae_At M c).mono fun ω hω => ?_)
    have := pw_XG (K := K) (h n) c ω t (hω t) k 1
    simpa using this
  have hlim := ((loc_run hcond t ht (ex k) true).const_mul (alpha true k)).add
    ((loc_run hcond t ht (ex k) false).const_mul (alpha false k))
  have hval : alpha true k * (sideSign true (ex k) * kappa K (ex k) * pt M c f t) +
      alpha false k * (sideSign false (ex k) * kappa K (ex k) * pt M c f t) =
      pt M c f t * vK K k := by
    fin_cases k <;> simp [alpha, ex, sideSign, vK] <;> ring
  rw [hval] at hlim
  exact hlim.congr fun n => (e n).symm
theorem mean_one (hcond : Thm4Conditions M T γ c f K h Tn) (t : ℕ) (ht : (t : ℕ∞) ≤ T) :
    Tendsto (fun n => ∫ ω, Kh K (h n) c (Zt ω t) ∂(law M c)) atTop
      (𝓝 (2 * kappa K 0 * pt M c f t)) := by
  have hK := hc_K hcond
  have e : ∀ n, ∫ ω, Kh K (h n) c (Zt ω t) ∂(law M c) =
      ∫ ω, Kh K (h n) c (Zt ω t) * sideInd true c (Zt ω t) * Ut (h n) c ω t ^ 0 ∂(law M c) +
        ∫ ω, Kh K (h n) c (Zt ω t) * sideInd false c (Zt ω t) * Ut (h n) c ω t ^ 0
          ∂(law M c) := by
    intro n
    rw [← integral_add (integrable_run hK (hc_h hcond n) t true _)
        (integrable_run hK (hc_h hcond n) t false _)]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    have := pw_G (K := K) (h n) c ω t 1
    simpa using this
  have hlim := (loc_run hcond t ht 0 true).add (loc_run hcond t ht 0 false)
  have hval : sideSign true 0 * kappa K 0 * pt M c f t +
      sideSign false 0 * kappa K 0 * pt M c f t = 2 * kappa K 0 * pt M c f t := by
    simp [sideSign]; ring
  rw [hval] at hlim
  exact hlim.congr fun n => (e n).symm
def dV (M : Model) (T : ℕ∞) (γ c : ℝ) (f : (t : ℕ) → PHist t → ℝ → ℝ) (K : ℝ → ℝ) (R : Resp)
    (t : ℕ) : Fin 3 → ℝ :=
  ![kappa K 0 * qt M T γ c f R t true,
    kappa K 1 * (qt M T γ c f R t true - qt M T γ c f R t false),
    kappa K 1 * qt M T γ c f R t true]
theorem mean_XG (hcond : Thm4Conditions M T γ c f K h Tn) (t : ℕ) (ht : (t : ℕ∞) ≤ T)
    (R : Resp) (k : Fin 3) :
    Tendsto (fun n => ∫ ω, Kh K (h n) c (Zt ω t) * Xreg (h n) c ω t k * Gam γ (Tn n) R ω t
      ∂(law M c)) atTop (𝓝 (dV M T γ c f K R t k)) := by
  have hK := hc_K hcond
  obtain ⟨C, hC⟩ := loc_bdd hcond t ht R
  have e : ∀ᶠ n in atTop, alpha true k * ∫ ω, Kh K (h n) c (Zt ω t) *
          sideInd true c (Zt ω t) * Ut (h n) c ω t ^ ex k * Gam γ (Tn n) R ω t ∂(law M c) +
        alpha false k * ∫ ω, Kh K (h n) c (Zt ω t) *
          sideInd false c (Zt ω t) * Ut (h n) c ω t ^ ex k * Gam γ (Tn n) R ω t ∂(law M c) =
      ∫ ω, Kh K (h n) c (Zt ω t) * Xreg (h n) c ω t k * Gam γ (Tn n) R ω t ∂(law M c) := by
    filter_upwards [hC] with n hn
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((integrable_resp hK (hc_h hcond n) t _ R hn.1 true _).const_mul _)
        ((integrable_resp hK (hc_h hcond n) t _ R hn.1 false _).const_mul _)]
    refine integral_congr_ae ((ae_At M c).mono fun ω hω => ?_)
    exact (pw_XG (K := K) (h n) c ω t (hω t) k _).symm
  have hlim := ((loc_resp hcond t ht (ex k) true R).const_mul (alpha true k)).add
    ((loc_resp hcond t ht (ex k) false R).const_mul (alpha false k))
  have hval : alpha true k * (sideSign true (ex k) * kappa K (ex k) * qt M T γ c f R t true) +
      alpha false k * (sideSign false (ex k) * kappa K (ex k) * qt M T γ c f R t false) =
      dV M T γ c f K R t k := by
    fin_cases k <;> simp [alpha, ex, sideSign, dV] <;> ring
  rw [hval] at hlim
  exact hlim.congr' e
theorem mean_G (hcond : Thm4Conditions M T γ c f K h Tn) (t : ℕ) (ht : (t : ℕ∞) ≤ T)
    (R : Resp) :
    Tendsto (fun n => ∫ ω, Kh K (h n) c (Zt ω t) * Gam γ (Tn n) R ω t ∂(law M c)) atTop
      (𝓝 (kappa K 0 * (qt M T γ c f R t true + qt M T γ c f R t false))) := by
  have hK := hc_K hcond
  obtain ⟨C, hC⟩ := loc_bdd hcond t ht R
  have e : ∀ᶠ n in atTop, ∫ ω, Kh K (h n) c (Zt ω t) *
          sideInd true c (Zt ω t) * Ut (h n) c ω t ^ 0 * Gam γ (Tn n) R ω t ∂(law M c) +
        ∫ ω, Kh K (h n) c (Zt ω t) *
          sideInd false c (Zt ω t) * Ut (h n) c ω t ^ 0 * Gam γ (Tn n) R ω t ∂(law M c) =
      ∫ ω, Kh K (h n) c (Zt ω t) * Gam γ (Tn n) R ω t ∂(law M c) := by
    filter_upwards [hC] with n hn
    rw [← integral_add (integrable_resp hK (hc_h hcond n) t _ R hn.1 true _)
        (integrable_resp hK (hc_h hcond n) t _ R hn.1 false _)]
    exact integral_congr_ae (Eventually.of_forall fun ω => (pw_G (K := K) (h n) c ω t _).symm)
  have hlim := (loc_resp hcond t ht 0 true R).add (loc_resp hcond t ht 0 false R)
  have hval : sideSign true 0 * kappa K 0 * qt M T γ c f R t true +
      sideSign false 0 * kappa K 0 * qt M T γ c f R t false =
      kappa K 0 * (qt M T γ c f R t true + qt M T γ c f R t false) := by
    simp [sideSign]; ring
  rw [hval] at hlim
  exact hlim.congr' e
theorem mean_absG_zero (hcond : Thm4Conditions M T γ c f K h Tn) (t : ℕ) (ht : (t : ℕ∞) ≤ T)
    (R : Resp) (hp : pt M c f t = 0) :
    Tendsto (fun n => ∫ ω, Kh K (h n) c (Zt ω t) * |Gam γ (Tn n) R ω t| ∂(law M c)) atTop
      (𝓝 0) := by
  have hK := hc_K hcond
  obtain ⟨C, hC⟩ := loc_bdd hcond t ht R
  have h1 := mean_one hcond t ht
  rw [hp, mul_zero] at h1
  rw [Metric.tendsto_atTop]
  intro δ hδ
  set lam := (|C| + 1) / δ with hlam
  have hlam0 : 0 < lam := by positivity
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 h1) (δ / lam) (by positivity)
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 hC
  refine ⟨max N N1, fun n hn => ?_⟩
  obtain ⟨hint, -, hCn⟩ := hN1 n (le_of_max_le_right hn)
  have hn' := hN n (le_of_max_le_left hn)
  rw [Real.dist_eq, sub_zero] at hn'
  have hpos := hc_h hcond n
  have hKint : Integrable (fun ω => Kh K (h n) c (Zt ω t)) (law M c) :=
    integrable_of_le_Kh hK hpos t _ (measurable_Kh K (h n) c hK.1 t) fun ω => by
      rw [abs_of_nonneg (Kh_nonneg hK.2.1 hpos c _)]
  have hAint : Integrable (fun ω => Kh K (h n) c (Zt ω t) * |Gam γ (Tn n) R ω t|) (law M c) :=
    integrable_of_le_KhG hK hpos t _ (measurable_Gam γ (Tn n) R t) hint _
      ((measurable_Kh K (h n) c hK.1 t).mul (measurable_Gam γ (Tn n) R t).abs) fun ω => by
        rw [abs_mul, abs_abs, abs_of_nonneg (Kh_nonneg hK.2.1 hpos c _)]
  have hI0 : 0 ≤ ∫ ω, Kh K (h n) c (Zt ω t) * |Gam γ (Tn n) R ω t| ∂(law M c) :=
    integral_nonneg fun ω => mul_nonneg (Kh_nonneg hK.2.1 hpos c _) (abs_nonneg _)
  have hle : ∫ ω, Kh K (h n) c (Zt ω t) * |Gam γ (Tn n) R ω t| ∂(law M c) ≤
      ∫ ω, (lam / 2 * Kh K (h n) c (Zt ω t) +
        1 / (2 * lam) * (Kh K (h n) c (Zt ω t) * Gam γ (Tn n) R ω t ^ 2)) ∂(law M c) := by
    refine integral_mono hAint ((hKint.const_mul _).add (hint.const_mul _)) fun ω => ?_
    have hk := Kh_nonneg hK.2.1 hpos c (Zt ω t)
    set G := Gam γ (Tn n) R ω t
    have h2 : 2 * lam * |G| ≤ lam ^ 2 + G ^ 2 := by nlinarith [sq_nonneg (|G| - lam), sq_abs G]
    have key : |G| ≤ lam / 2 + G ^ 2 / (2 * lam) := by
      rw [show lam / 2 + G ^ 2 / (2 * lam) = (lam ^ 2 + G ^ 2) / (2 * lam) by field_simp,
        le_div_iff₀ (by positivity)]
      linarith
    calc Kh K (h n) c (Zt ω t) * |G| ≤ Kh K (h n) c (Zt ω t) * (lam / 2 + G ^ 2 / (2 * lam)) := by
          gcongr
      _ = _ := by ring
  rw [integral_add (hKint.const_mul _) (hint.const_mul _), integral_const_mul,
    integral_const_mul] at hle
  have ha : lam / 2 * ∫ ω, Kh K (h n) c (Zt ω t) ∂(law M c) < δ / 2 := by
    have h3 : ∫ ω, Kh K (h n) c (Zt ω t) ∂(law M c) < δ / lam := lt_of_abs_lt hn'
    calc lam / 2 * ∫ ω, Kh K (h n) c (Zt ω t) ∂(law M c) < lam / 2 * (δ / lam) := by gcongr
      _ = δ / 2 := by field_simp
  have hb : 1 / (2 * lam) * ∫ ω, Kh K (h n) c (Zt ω t) * Gam γ (Tn n) R ω t ^ 2 ∂(law M c)
      < δ / 2 := by
    calc 1 / (2 * lam) * ∫ ω, Kh K (h n) c (Zt ω t) * Gam γ (Tn n) R ω t ^ 2 ∂(law M c)
        ≤ 1 / (2 * lam) * |C| := by gcongr; exact hCn.trans (le_abs_self C)
      _ = δ / 2 * (|C| / (|C| + 1)) := by rw [hlam]; field_simp
      _ < δ / 2 * 1 := by
          gcongr
          rw [div_lt_one (by positivity)]; linarith
      _ = δ / 2 := mul_one _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hI0]
  linarith
end means
section per
variable {M : Model} {T : ℕ∞} {γ c : ℝ} {f : (t : ℕ) → PHist t → ℝ → ℝ} {K : ℝ → ℝ}
  {h : ℕ → ℝ} {Tn : ℕ → ℕ}
theorem integrable_Kh (hK : KernelOK K) {hh : ℝ} (hpos : 0 < hh) (t : ℕ) :
    Integrable (fun ω => Kh K hh c (Zt ω t)) (law M c) :=
  integrable_of_le_Kh hK hpos t _ (measurable_Kh K hh c hK.1 t) fun ω => by
    rw [abs_of_nonneg (Kh_nonneg hK.2.1 hpos c _)]
theorem integrable_KhabsG (hK : KernelOK K) {hh : ℝ} (hpos : 0 < hh) (t : ℕ) (Tn' : ℕ)
    (R : Resp) (hG2 : Integrable (fun ω => Kh K hh c (Zt ω t) * Gam γ Tn' R ω t ^ 2) (law M c)) :
    Integrable (fun ω => Kh K hh c (Zt ω t) * |Gam γ Tn' R ω t|) (law M c) :=
  integrable_of_le_KhG hK hpos t _ (measurable_Gam γ Tn' R t) hG2 _
    ((measurable_Kh K hh c hK.1 t).mul (measurable_Gam γ Tn' R t).abs) fun ω => by
      rw [abs_mul, abs_abs, abs_of_nonneg (Kh_nonneg hK.2.1 hpos c _)]
theorem q_zero (hcond : Thm4Conditions M T γ c f K h Tn) (t : ℕ) (ht : (t : ℕ∞) ≤ T)
    (R : Resp) (s : Bool) (hp : pt M c f t = 0) : qt M T γ c f R t s = 0 := by
  have hK := hc_K hcond
  obtain ⟨C, hC⟩ := loc_bdd hcond t ht R
  have h1 := loc_resp hcond t ht 0 s R
  rw [sideSign_zero, one_mul] at h1
  have h0 := mean_absG_zero hcond t ht R hp
  have h2 : Tendsto (fun n => ∫ ω, Kh K (h n) c (Zt ω t) * sideInd s c (Zt ω t) *
      Ut (h n) c ω t ^ 0 * Gam γ (Tn n) R ω t ∂(law M c)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [hC] with n hn
    have hpos := hc_h hcond n
    refine norm_integral_le_of_norm_le (integrable_KhabsG hK hpos t _ R hn.1)
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    exact abs_Kh_side_U_le hK.2.1 hK.2.2.1 hpos c ω t s 0 _
  have := tendsto_nhds_unique h1 h2
  have hk0 := (kappa_pos K hK).1
  exact (mul_eq_zero.1 this).resolve_left hk0.ne'
end per
section integ
variable {M : Model} {T : ℕ∞} {γ c : ℝ} {f : (t : ℕ) → PHist t → ℝ → ℝ} {K : ℝ → ℝ}
  {h : ℕ → ℝ} {Tn : ℕ → ℕ}
theorem horizon_le (hcond : Thm4Conditions M T γ c f K h Tn) (n : ℕ) : ((Tn n : ℕ) : ℕ∞) ≤ T := by
  rcases hc_Tn hcond with ⟨hfin, -⟩
  by_cases hT : T = ⊤
  · rw [hT]; exact le_top
  · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 hT
    rw [← hk, hfin k hk.symm n]; exact le_rfl
theorem memLp_Rat (hcond : Thm4Conditions M T γ c f K h Tn) (R : Resp) (j : ℕ)
    (hj : (j : ℕ∞) ≤ T) : MemLp (fun ω => R.at ω j) 2 (law M c) := by
  cases R
  · obtain ⟨_, _, _, ⟨η, Bf, Bm2, hA5⟩, _⟩ := hcond
    obtain ⟨C, hC⟩ := hA5.2.2.2.2.2
    show MemLp (fun ω => Yt ω j) 2 (law M c)
    rw [memLp_two_iff_integrable_sq (measurable_Yt j).aestronglyMeasurable]
    refine ⟨((measurable_Yt j).pow_const 2).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    simp only [enorm_pow]
    exact lt_of_le_of_lt (hC j hj) ENNReal.ofReal_lt_top
  · show MemLp (fun ω => At ω j) 2 (law M c)
    refine MemLp.of_bound (measurable_At j).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]; exact abs_At_le ω j
theorem memLp_Gam (hcond : Thm4Conditions M T γ c f K h Tn) (n : ℕ) (R : Resp) (t : ℕ)
    (ht : t ≤ Tn n) : MemLp (fun ω => Gam γ (Tn n) R ω t) 2 (law M c) := by
  unfold Gam
  refine memLp_finsetSum _ fun s hs => (memLp_Rat hcond R (t + s) ?_).const_mul _
  have hs' := Finset.mem_range.1 hs
  refine le_trans ?_ (horizon_le hcond n)
  exact_mod_cast (by omega : t + s ≤ Tn n)
theorem integrable_KhG2 (hcond : Thm4Conditions M T γ c f K h Tn) (n : ℕ) (R : Resp) (t : ℕ)
    (ht : t ≤ Tn n) :
    Integrable (fun ω => Kh K (h n) c (Zt ω t) * Gam γ (Tn n) R ω t ^ 2) (law M c) := by
  have hK := hc_K hcond
  have hpos := hc_h hcond n
  obtain ⟨Kmax, -, hKmax⟩ := kernel_bdd K hK
  have hG2 := (memLp_Gam hcond n R t ht).integrable_sq
  refine (hG2.const_mul (Kmax / h n)).mono'
    ((measurable_Kh K (h n) c hK.1 t).mul ((measurable_Gam γ (Tn n) R t).pow_const 2)).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Kh_nonneg hK.2.1 hpos c _) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right (Kh_le hK.2.1 hKmax hpos c _) (sq_nonneg _)
end integ
section popfwl
variable (M : Model) (γ c : ℝ) (K : ℝ → ℝ) (hh : ℝ) (m : ℕ) (R : Resp)
def mC (t : ℕ) : ℝ := ∫ ω, Kh K hh c (Zt ω t) ∂(law M c)
def mB (t : ℕ) : Fin 3 → ℝ := fun k => ∫ ω, Kh K hh c (Zt ω t) * Xreg hh c ω t k ∂(law M c)
def mA (t : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun k l => ∫ ω, Kh K hh c (Zt ω t) * Xreg hh c ω t k * Xreg hh c ω t l ∂(law M c)
def mD (t : ℕ) : Fin 3 → ℝ :=
  fun k => ∫ ω, Kh K hh c (Zt ω t) * Xreg hh c ω t k * Gam γ m R ω t ∂(law M c)
def mE (t : ℕ) : ℝ := ∫ ω, Kh K hh c (Zt ω t) * Gam γ m R ω t ∂(law M c)
def mG (t : ℕ) : ℝ := ∫ ω, Kh K hh c (Zt ω t) * Gam γ m R ω t ^ 2 ∂(law M c)
def psiOf {m : ℕ} (hh : ℝ) (θ : LLRParam m) : Fin 3 → ℝ := ![θ.1, hh * θ.2.2.1, hh * θ.2.2.2]
variable {M γ c K hh m R}
section
variable (hK : KernelOK K) (hpos : 0 < hh) (t : ℕ)
  (hG2 : Integrable (fun ω => Kh K hh c (Zt ω t) * Gam γ m R ω t ^ 2) (law M c))
include hK hpos
theorem i_X (k : Fin 3) :
    Integrable (fun ω => Kh K hh c (Zt ω t) * Xreg hh c ω t k) (law M c) :=
  integrable_of_le_Kh hK hpos t _ ((measurable_Kh K hh c hK.1 t).mul (measurable_Xreg hh c t k))
    fun ω => abs_KhX1_le hK.2.1 hK.2.2.1 hpos c ω t k
theorem i_XX (k l : Fin 3) :
    Integrable (fun ω => Kh K hh c (Zt ω t) * Xreg hh c ω t k * Xreg hh c ω t l) (law M c) :=
  integrable_of_le_Kh hK hpos t _ (((measurable_Kh K hh c hK.1 t).mul
    (measurable_Xreg hh c t k)).mul (measurable_Xreg hh c t l))
    fun ω => abs_KhXX_le hK.2.1 hK.2.2.1 hpos c ω t k l
include hG2 in
theorem i_XG (k : Fin 3) :
    Integrable (fun ω => Kh K hh c (Zt ω t) * Xreg hh c ω t k * Gam γ m R ω t) (law M c) :=
  integrable_of_le_KhG hK hpos t _ (measurable_Gam γ m R t) hG2 _
    (((measurable_Kh K hh c hK.1 t).mul (measurable_Xreg hh c t k)).mul (measurable_Gam γ m R t))
    fun ω => abs_KhX_le hK.2.1 hK.2.2.1 hpos c ω t k _
include hG2 in
theorem i_G : Integrable (fun ω => Kh K hh c (Zt ω t) * Gam γ m R ω t) (law M c) :=
  integrable_of_le_KhG hK hpos t _ (measurable_Gam γ m R t) hG2 _
    ((measurable_Kh K hh c hK.1 t).mul (measurable_Gam γ m R t))
    fun ω => by rw [abs_mul, abs_of_nonneg (Kh_nonneg hK.2.1 hpos c _)]
include hG2 in
theorem per_quad (ψ : Fin 3 → ℝ) (a : ℝ) :
    Integrable (fun ω => Kh K hh c (Zt ω t) * (Gam γ m R ω t - ψ ⬝ᵥ Xreg hh c ω t - a) ^ 2)
      (law M c) ∧
    ∫ ω, Kh K hh c (Zt ω t) * (Gam γ m R ω t - ψ ⬝ᵥ Xreg hh c ω t - a) ^ 2 ∂(law M c) =
      mG M γ c K hh m R t - 2 * (ψ ⬝ᵥ mD M γ c K hh m R t) - 2 * a * mE M γ c K hh m R t +
        ψ ⬝ᵥ (mA M c K hh t *ᵥ ψ) + 2 * a * (ψ ⬝ᵥ mB M c K hh t) + a ^ 2 * mC M c K hh t :=
  quad_integral (law M c) (fun ω => Kh K hh c (Zt ω t)) (fun ω => Gam γ m R ω t)
    (fun ω => Xreg hh c ω t) hG2 (i_XG hK hpos t hG2) (i_G hK hpos t hG2) (i_XX hK hpos t)
    (i_X hK hpos t) (integrable_Kh hK hpos t) ψ a
theorem per_psd (u : Fin 3 → ℝ) (a : ℝ) :
    0 ≤ u ⬝ᵥ (mA M c K hh t *ᵥ u) + 2 * a * (u ⬝ᵥ mB M c K hh t) + a ^ 2 * mC M c K hh t := by
  have hq := quad_integral (law M c) (fun ω => Kh K hh c (Zt ω t)) (fun _ => (0 : ℝ))
    (fun ω => Xreg hh c ω t) (by simp) (fun k => by simp) (by simp) (i_XX hK hpos t)
    (i_X hK hpos t) (integrable_Kh hK hpos t) u a
  have hnn : 0 ≤ ∫ ω, Kh K hh c (Zt ω t) * (0 - u ⬝ᵥ Xreg hh c ω t - a) ^ 2 ∂(law M c) :=
    integral_nonneg fun ω => mul_nonneg (Kh_nonneg hK.2.1 hpos c _) (sq_nonneg _)
  rw [hq.2] at hnn
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, integral_zero,
    sub_zero] at hnn
  have e0 : ((0 : Fin 3 → ℝ)) = fun _ => (0 : ℝ) := rfl
  rw [← e0, dotProduct_zero, mul_zero, sub_zero, zero_add] at hnn
  exact hnn
theorem per_zero (h0 : mC M c K hh t = 0) :
    mB M c K hh t = 0 ∧ mE M γ c K hh m R t = 0 := by
  have hκ0 : (0 : (ℕ → Obs) → ℝ) ≤ fun ω => Kh K hh c (Zt ω t) :=
    fun ω => Kh_nonneg hK.2.1 hpos c _
  refine ⟨funext fun k => ?_, ?_⟩
  · exact integral_mul_eq_zero (law M c) _ (fun ω => Xreg hh c ω t k) hκ0
      (integrable_Kh hK hpos t) h0
  · exact integral_mul_eq_zero (law M c) _ (fun ω => Gam γ m R ω t) hκ0
      (integrable_Kh hK hpos t) h0
theorem per_Mt (k l : Fin 3) :
    ∫ ω, Kh K hh c (Zt ω t) * (Xreg hh c ω t k - muT M c K hh t k) *
        (Xreg hh c ω t l - muT M c K hh t l) ∂(law M c) =
      mA M c K hh t k l - mB M c K hh t k * mB M c K hh t l / mC M c K hh t := by
  rw [cross_integral (law M c) (fun ω => Kh K hh c (Zt ω t)) (fun ω => Xreg hh c ω t k)
    (fun ω => Xreg hh c ω t l) _ _ (i_XX hK hpos t k l) (i_X hK hpos t k) (i_X hK hpos t l)
    (integrable_Kh hK hpos t)]
  simp only [muT, mA, mB, mC, Matrix.of_apply]
  by_cases h0 : ∫ ω, Kh K hh c (Zt ω t) ∂(law M c) = 0
  · simp [h0]
  · field_simp; ring
include hG2 in
theorem per_vt (k : Fin 3) :
    ∫ ω, Kh K hh c (Zt ω t) * (Xreg hh c ω t k - muT M c K hh t k) * Gam γ m R ω t
        ∂(law M c) =
      mD M γ c K hh m R t k - mB M c K hh t k * mE M γ c K hh m R t / mC M c K hh t := by
  rw [cross1_integral (law M c) (fun ω => Kh K hh c (Zt ω t)) (fun ω => Xreg hh c ω t k)
    (fun ω => Gam γ m R ω t) _ (i_XG hK hpos t hG2 k) (i_G hK hpos t hG2)]
  simp only [muT, mD, mB, mE, mC]
  ring
end
theorem Mpop_eq (hK : KernelOK K) (hpos : 0 < hh) :
    Mpop M γ c K hh m = Mof (fun t : Fin (m + 1) => γ ^ (t : ℕ)) (fun t => mC M c K hh t)
      (fun t => mB M c K hh t) (fun t => mA M c K hh t) := by
  ext k l
  simp only [Mpop, Mof]
  rw [Finset.sum_range (fun t => γ ^ t * ∫ ω, Kh K hh c (Zt ω t) *
    (Xreg hh c ω t k - muT M c K hh t k) * (Xreg hh c ω t l - muT M c K hh t l) ∂(law M c))]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [per_Mt hK hpos]
theorem vpop_eq (hK : KernelOK K) (hpos : 0 < hh)
    (hG2 : ∀ t ≤ m, Integrable (fun ω => Kh K hh c (Zt ω t) * Gam γ m R ω t ^ 2) (law M c)) :
    vpop M γ c K hh m R = vof (fun t : Fin (m + 1) => γ ^ (t : ℕ)) (fun t => mC M c K hh t)
      (fun t => mB M c K hh t) (fun t => mD M γ c K hh m R t) (fun t => mE M γ c K hh m R t) := by
  ext k
  simp only [vpop, vof]
  rw [Finset.sum_range (fun t => γ ^ t * ∫ ω, Kh K hh c (Zt ω t) *
    (Xreg hh c ω t k - muT M c K hh t k) * Gam γ m R ω t ∂(law M c))]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [per_vt hK hpos t (hG2 t (Nat.lt_succ_iff.1 t.2))]
theorem popObj_eq (hK : KernelOK K) (hpos : 0 < hh)
    (hG2 : ∀ t ≤ m, Integrable (fun ω => Kh K hh c (Zt ω t) * Gam γ m R ω t ^ 2) (law M c))
    (θ : LLRParam m) :
    popObj M γ c K hh m R θ = hh * Fof (fun t : Fin (m + 1) => γ ^ (t : ℕ))
      (fun t => mC M c K hh t) (fun t => mB M c K hh t) (fun t => mD M γ c K hh m R t)
      (fun t => mE M γ c K hh m R t) (fun t => mG M γ c K hh m R t) (fun t => mA M c K hh t)
      (psiOf hh θ) θ.2.1 := by
  have hpt : ∀ ω, ∑ t : Fin (m + 1), γ ^ (t : ℕ) * kw K hh c (Zt ω t) *
      llrResid γ c m R ω t θ ^ 2 = ∑ t : Fin (m + 1), hh * (γ ^ (t : ℕ) *
        (Kh K hh c (Zt ω t) * (Gam γ m R ω t - psiOf hh θ ⬝ᵥ Xreg hh c ω t - θ.2.1 t) ^ 2)) := by
    intro ω
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Kh, llrResid, Xreg, Ut, psiOf, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    field_simp
    ring
  unfold popObj
  simp_rw [hpt]
  have hti : ∀ t : Fin (m + 1), Integrable (fun ω => hh * (γ ^ (t : ℕ) *
      (Kh K hh c (Zt ω t) * (Gam γ m R ω t - psiOf hh θ ⬝ᵥ Xreg hh c ω t - θ.2.1 t) ^ 2)))
      (law M c) := fun t =>
    ((per_quad hK hpos t (hG2 t (Nat.lt_succ_iff.1 t.2)) _ _).1.const_mul _).const_mul _
  rw [integral_finsetSum _ fun t _ => hti t, Fof, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [integral_const_mul, integral_const_mul, (per_quad hK hpos t (hG2 t (Nat.lt_succ_iff.1 t.2)) _ _).2]
theorem pop_fwl (hK : KernelOK K) (hγ : 0 < γ) (hpos : 0 < hh)
    (hG2 : ∀ t ≤ m, Integrable (fun ω => Kh K hh c (Zt ω t) * Gam γ m R ω t ^ 2) (law M c))
    (hdet : IsUnit (Mpop M γ c K hh m).det) :
    (∃ θ : LLRParam m, IsMinOf (popObj M γ c K hh m R) θ) ∧
    (∀ θ : LLRParam m, IsMinOf (popObj M γ c K hh m R) θ →
      θ.1 = ((Mpop M γ c K hh m)⁻¹ *ᵥ vpop M γ c K hh m R) 0) ∧
    popTau M γ c K hh m R = ((Mpop M γ c K hh m)⁻¹ *ᵥ vpop M γ c K hh m R) 0 := by
  set w : Fin (m + 1) → ℝ := fun t => γ ^ (t : ℕ) with hw
  set cc : Fin (m + 1) → ℝ := fun t => mC M c K hh t with hcc
  set b : Fin (m + 1) → Fin 3 → ℝ := fun t => mB M c K hh t with hb
  set A : Fin (m + 1) → Matrix (Fin 3) (Fin 3) ℝ := fun t => mA M c K hh t with hA
  set d : Fin (m + 1) → Fin 3 → ℝ := fun t => mD M γ c K hh m R t with hd
  set e : Fin (m + 1) → ℝ := fun t => mE M γ c K hh m R t with he
  set g : Fin (m + 1) → ℝ := fun t => mG M γ c K hh m R t with hg
  have hMeq : Mpop M γ c K hh m = Mof w cc b A := Mpop_eq hK hpos
  have hveq : vpop M γ c K hh m R = vof w cc b d e := vpop_eq hK hpos hG2
  have hF : ∀ θ, popObj M γ c K hh m R θ = hh * Fof w cc b d e g A (psiOf hh θ) θ.2.1 :=
    popObj_eq hK hpos hG2
  rw [hMeq, hveq]
  rw [hMeq] at hdet
  set ψs := (Mof w cc b A)⁻¹ *ᵥ vof w cc b d e with hψs
  set αs : Fin (m + 1) → ℝ := fun t => e t / cc t - (ψs ⬝ᵥ b t) / cc t with hαs
  obtain ⟨hcA, hcB, hcC⟩ := alg_core w cc b d e g A (fun t => pow_pos hγ _)
    (fun t h0 => per_zero hK hpos t h0)
    (fun t => integral_nonneg fun ω => Kh_nonneg hK.2.1 hpos c _)
    (fun t k l => by simp only [hA, mA, Matrix.of_apply]; congr 1; funext ω; ring)
    (fun t u a => per_psd hK hpos t u a) hdet
  set F := popObj M γ c K hh m R with hFdef
  set α0 : Fin (m + 1) → ℝ := fun t => if cc t ≠ 0 then αs t else 0 with hα0
  set θs : LLRParam m := (ψs 0, α0, ψs 1 / hh, ψs 2 / hh) with hθs
  have hψθs : psiOf hh θs = ψs := by
    ext j; fin_cases j <;> simp [psiOf, hθs] <;> field_simp
  have hGα0 : Fof w cc b d e g A ψs α0 = Fof w cc b d e g A ψs αs := by
    apply hcA; intro t ht; simp [hα0, ht]
  have hminθs : IsMinOf F θs := by
    intro θ'
    rw [hF, hF, hψθs, hGα0]
    exact mul_le_mul_of_nonneg_left (hcB _ _) hpos.le
  have hcharθ : ∀ θ', IsMinOf F θ' → psiOf hh θ' = ψs ∧
      ∀ t, cc t ≠ 0 → θ'.2.1 t = αs t := by
    intro θ' hθ'
    have h1 := hθ' θs
    rw [hF, hF, hψθs, hGα0] at h1
    exact hcC _ _ (le_of_mul_le_mul_left h1 hpos)
  have hfst : ∀ θ', IsMinOf F θ' → θ'.1 = ψs 0 := fun θ' hθ' => by
    have := congrFun (hcharθ θ' hθ').1 0; simpa [psiOf] using this
  have hmem : θs ∈ minNormArgmin F := by
    refine ⟨hminθs, fun θ' hθ' => ?_⟩
    obtain ⟨hψ', hα'⟩ := hcharθ θ' hθ'
    have e0 : θ'.1 = ψs 0 := hfst θ' hθ'
    have e1 : θ'.2.2.1 = ψs 1 / hh := by
      have := congrFun hψ' 1; simp [psiOf] at this; rw [← this]; field_simp
    have e2 : θ'.2.2.2 = ψs 2 / hh := by
      have := congrFun hψ' 2; simp [psiOf] at this; rw [← this]; field_simp
    simp only [sqNorm, hθs, e0, e1, e2]
    have : ∑ t, α0 t ^ 2 ≤ ∑ t, θ'.2.1 t ^ 2 := by
      apply Finset.sum_le_sum; intro t _
      by_cases ht : cc t ≠ 0
      · simp [hα0, ht, hα' t ht]
      · have h0 : α0 t = 0 := by simp only [hα0]; exact if_neg ht
        rw [h0]; nlinarith [sq_nonneg (θ'.2.1 t)]
    linarith
  have hne : (minNormArgmin F).Nonempty := ⟨θs, hmem⟩
  have hsel : selParam (minNormArgmin F) ∈ minNormArgmin F := by
    unfold selParam; rw [dif_pos hne]; exact hne.some_mem
  exact ⟨⟨θs, hminθs⟩, hfst, hfst _ hsel.1⟩
end popfwl
section bounds
variable {M : Model} {γ c : ℝ} {K : ℝ → ℝ} {hh : ℝ} {m : ℕ} {R : Resp}
  (hK : KernelOK K) (hpos : 0 < hh) (t : ℕ)
include hK hpos
theorem mC_nonneg : 0 ≤ mC M c K hh t :=
  integral_nonneg fun ω => Kh_nonneg hK.2.1 hpos c _
theorem absB_le (k : Fin 3) : |mB M c K hh t k| ≤ mC M c K hh t := by
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (integrable_Kh hK hpos t)
    (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact abs_KhX1_le hK.2.1 hK.2.2.1 hpos c ω t k)
theorem absA_le (k l : Fin 3) : |mA M c K hh t k l| ≤ mC M c K hh t := by
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (integrable_Kh hK hpos t)
    (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact abs_KhXX_le hK.2.1 hK.2.2.1 hpos c ω t k l)
theorem perM_abs (k l : Fin 3) :
    |mA M c K hh t k l - mB M c K hh t k * mB M c K hh t l / mC M c K hh t| ≤
      2 * mC M c K hh t := by
  have hA := absA_le (M := M) (c := c) hK hpos t k l
  have hbk := absB_le (M := M) (c := c) hK hpos t k
  have hbl := absB_le (M := M) (c := c) hK hpos t l
  have hc0 := mC_nonneg (M := M) (c := c) hK hpos t
  have hq : |mB M c K hh t k * mB M c K hh t l / mC M c K hh t| ≤ mC M c K hh t := by
    rcases hc0.eq_or_lt with h0 | h0
    · rw [← h0, div_zero, abs_zero]
    · rw [abs_div, abs_mul, abs_of_pos h0, div_le_iff₀ h0]
      exact mul_le_mul hbk hbl (abs_nonneg _) hc0
  calc _ ≤ _ := abs_sub _ _
    _ ≤ mC M c K hh t + mC M c K hh t := add_le_add hA hq
    _ = _ := by ring
variable (hGa : Integrable (fun ω => Kh K hh c (Zt ω t) * |Gam γ m R ω t|) (law M c))
include hGa
theorem absD_le (k : Fin 3) :
    |mD M γ c K hh m R t k| ≤ ∫ ω, Kh K hh c (Zt ω t) * |Gam γ m R ω t| ∂(law M c) := by
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le hGa
    (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact abs_KhX_le hK.2.1 hK.2.2.1 hpos c ω t k _)
theorem absE_le :
    |mE M γ c K hh m R t| ≤ ∫ ω, Kh K hh c (Zt ω t) * |Gam γ m R ω t| ∂(law M c) := by
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le hGa
    (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Kh_nonneg hK.2.1 hpos c _)])
theorem perV_abs (k : Fin 3) :
    |mD M γ c K hh m R t k - mB M c K hh t k * mE M γ c K hh m R t / mC M c K hh t| ≤
      2 * ∫ ω, Kh K hh c (Zt ω t) * |Gam γ m R ω t| ∂(law M c) := by
  have hd := absD_le hK hpos t hGa k
  have he := absE_le hK hpos t hGa
  have hbk := absB_le (M := M) (c := c) hK hpos t k
  have hc0 := mC_nonneg (M := M) (c := c) hK hpos t
  have hq : |mB M c K hh t k * mE M γ c K hh m R t / mC M c K hh t| ≤
      |mE M γ c K hh m R t| := by
    rcases hc0.eq_or_lt with h0 | h0
    · rw [← h0, div_zero, abs_zero]; exact abs_nonneg _
    · rw [abs_div, abs_mul, abs_of_pos h0, div_le_iff₀ h0]
      calc _ ≤ mC M c K hh t * |mE M γ c K hh m R t| :=
            mul_le_mul_of_nonneg_right hbk (abs_nonneg _)
        _ = _ := mul_comm _ _
  calc _ ≤ _ := abs_sub _ _
    _ ≤ _ := add_le_add hd (hq.trans he)
    _ = _ := by ring
end bounds
theorem tsum_trunc (T : ℕ∞) (Tn : ℕ → ℕ) (hTn : ObservedHorizon T Tn)
    (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ) (hb0 : ∀ t : ℕ, ¬ ((t : ℕ∞) ≤ T) → b t = 0)
    (hbs : Summable b) (hconv : ∀ t : ℕ, (t : ℕ∞) ≤ T → Tendsto (a t) atTop (𝓝 (b t)))
    (htail : ∀ ε > 0, ∃ t0 : ℕ, ∀ᶠ n in atTop, ∑ t ∈ Ioc t0 (Tn n), |a t n| ≤ ε) :
    Tendsto (fun n => ∑ t ∈ range (Tn n + 1), a t n) atTop (𝓝 (∑' t, b t)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨t0, ht0⟩ := htail (ε / 3) (by linarith)
  have hps := hbs.hasSum.tendsto_sum_nat
  obtain ⟨t1, ht1⟩ := (Metric.tendsto_atTop.1 hps) (ε / 3) (by linarith)
  set t2 := max t0 (t1 + 1) with ht2
  set H := (range (t2 + 1)).filter (fun t : ℕ => ((t : ℕ∞) ≤ T)) with hH
  have hhead : Tendsto (fun n => ∑ t ∈ H, a t n) atTop (𝓝 (∑ t ∈ H, b t)) :=
    tendsto_finsetSum _ fun t ht => hconv t (Finset.mem_filter.1 ht).2
  have hhead' := (Metric.tendsto_atTop.1 hhead) (ε / 3) (by linarith)
  obtain ⟨N0, hN0⟩ := hhead'
  have hsplit : ∀ᶠ n in atTop, ∀ t ≤ t2, (t ≤ Tn n ↔ (t : ℕ∞) ≤ T) := by
    rcases hTn with ⟨hfin, hinf⟩
    by_cases hT : T = ⊤
    · filter_upwards [(hinf hT).eventually_ge_atTop t2] with n hn t ht
      rw [hT]
      simp only [le_top, iff_true]
      omega
    · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 hT
      refine Eventually.of_forall fun n t _ => ?_
      rw [← hk, hfin k hk.symm n]
      exact (ENat.coe_le_coe).symm
  have hbH : |(∑' t, b t) - ∑ t ∈ H, b t| < ε / 3 := by
    have h1 := ht1 (t2 + 1) (by omega)
    rw [Real.dist_eq, abs_sub_comm] at h1
    have : ∑ t ∈ range (t2 + 1), b t = ∑ t ∈ H, b t := by
      rw [hH, Finset.sum_filter]
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs with h
      · rfl
      · exact (hb0 t h).symm ▸ rfl
    rwa [this] at h1
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 (hsplit.and ht0)
  refine ⟨max N0 N1, fun n hnN => ?_⟩
  obtain ⟨hn, hn0⟩ := hN1 n (le_of_max_le_right hnN)
  have hnh := hN0 n (le_of_max_le_left hnN)
  rw [Real.dist_eq] at hnh ⊢
  have hdecomp : ∑ t ∈ range (Tn n + 1), a t n =
      ∑ t ∈ H, a t n + ∑ t ∈ Ioc t2 (Tn n), a t n := by
    rw [← Finset.sum_union]
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext t
      simp only [Finset.mem_range, Finset.mem_union, hH, Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · intro ht
        by_cases h : t ≤ t2
        · left; exact ⟨by omega, (hn t h).1 (by omega)⟩
        · right; omega
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · have := (hn t (by omega)).2 h2; omega
        · omega
    · rw [Finset.disjoint_left]
      intro t h1 h2
      simp only [hH, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at h1 h2
      omega
  have h3 : |∑ t ∈ Ioc t2 (Tn n), a t n| ≤ ε / 3 :=
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Ioc_subset_Ioc_left (le_max_left _ _)) fun _ _ _ => abs_nonneg _)).trans hn0
  rw [hdecomp]
  have : ∑ t ∈ H, a t n + ∑ t ∈ Ioc t2 (Tn n), a t n - ∑' t, b t =
      (∑ t ∈ H, a t n - ∑ t ∈ H, b t) + ∑ t ∈ Ioc t2 (Tn n), a t n -
        ((∑' t, b t) - ∑ t ∈ H, b t) := by ring
  rw [this]
  calc _ ≤ |(∑ t ∈ H, a t n - ∑ t ∈ H, b t) + ∑ t ∈ Ioc t2 (Tn n), a t n| +
        |(∑' t, b t) - ∑ t ∈ H, b t| := abs_sub _ _
    _ ≤ |∑ t ∈ H, a t n - ∑ t ∈ H, b t| + |∑ t ∈ Ioc t2 (Tn n), a t n| +
        |(∑' t, b t) - ∑ t ∈ H, b t| := by gcongr; exact abs_add_le _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by
        have := add_lt_add_of_lt_of_le hnh h3
        linarith
    _ = ε := by ring
section limits
variable {M : Model} {T : ℕ∞} {γ c : ℝ} {f : (t : ℕ) → PHist t → ℝ → ℝ} {K : ℝ → ℝ}
  {h : ℕ → ℝ} {Tn : ℕ → ℕ}
theorem perM_lim (hcond : Thm4Conditions M T γ c f K h Tn) (t : ℕ) (ht : (t : ℕ∞) ≤ T)
    (k l : Fin 3) :
    Tendsto (fun n => mA M c K (h n) t k l - mB M c K (h n) t k * mB M c K (h n) t l /
      mC M c K (h n) t) atTop (𝓝 (pt M c f t * Mlim K k l)) := by
  have hK := hc_K hcond
  have hk0 := (kappa_pos K hK).1
  have hc : Tendsto (fun n => mC M c K (h n) t) atTop (𝓝 (2 * kappa K 0 * pt M c f t)) :=
    mean_one hcond t ht
  by_cases hp : pt M c f t = 0
  · rw [hp, zero_mul]
    rw [hp, mul_zero] at hc
    have h2 := hc.const_mul 2
    rw [mul_zero] at h2
    refine squeeze_zero_norm (fun n => ?_) h2
    rw [Real.norm_eq_abs]
    exact perM_abs hK (hc_h hcond n) t k l
  · have hA : Tendsto (fun n => mA M c K (h n) t k l) atTop (𝓝 (pt M c f t * KMat K k l)) :=
      mean_XX hcond t ht k l
    have hbk : Tendsto (fun n => mB M c K (h n) t k) atTop (𝓝 (pt M c f t * vK K k)) :=
      mean_X hcond t ht k
    have hbl : Tendsto (fun n => mB M c K (h n) t l) atTop (𝓝 (pt M c f t * vK K l)) :=
      mean_X hcond t ht l
    have hx3 : 2 * kappa K 0 * pt M c f t ≠ 0 := mul_ne_zero (by positivity) hp
    have := hA.sub ((hbk.mul hbl).div hc hx3)
    have hval : pt M c f t * Mlim K k l = pt M c f t * KMat K k l -
        pt M c f t * vK K k * (pt M c f t * vK K l) / (2 * kappa K 0 * pt M c f t) := by
      rw [Mlim_eq]
      field_simp
      try ring
    rw [hval]; exact this
theorem perV_lim (hcond : Thm4Conditions M T γ c f K h Tn) (t : ℕ) (ht : (t : ℕ∞) ≤ T)
    (R : Resp) (k : Fin 3) :
    Tendsto (fun n => mD M γ c K (h n) (Tn n) R t k - mB M c K (h n) t k *
      mE M γ c K (h n) (Tn n) R t / mC M c K (h n) t) atTop
      (𝓝 ((qt M T γ c f R t true - qt M T γ c f R t false) * wK K k)) := by
  have hK := hc_K hcond
  have hk0 := (kappa_pos K hK).1
  have hc : Tendsto (fun n => mC M c K (h n) t) atTop (𝓝 (2 * kappa K 0 * pt M c f t)) :=
    mean_one hcond t ht
  obtain ⟨C, hC⟩ := loc_bdd hcond t ht R
  by_cases hp : pt M c f t = 0
  · rw [q_zero hcond t ht R true hp, q_zero hcond t ht R false hp, sub_self, zero_mul]
    have h2 := (mean_absG_zero hcond t ht R hp).const_mul 2
    rw [mul_zero] at h2
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [hC] with n hn
    rw [Real.norm_eq_abs]
    exact perV_abs hK (hc_h hcond n) t (integrable_KhabsG hK (hc_h hcond n) t _ R hn.1) k
  · have hd : Tendsto (fun n => mD M γ c K (h n) (Tn n) R t k) atTop
        (𝓝 (dV M T γ c f K R t k)) := mean_XG hcond t ht R k
    have hbk : Tendsto (fun n => mB M c K (h n) t k) atTop (𝓝 (pt M c f t * vK K k)) :=
      mean_X hcond t ht k
    have he : Tendsto (fun n => mE M γ c K (h n) (Tn n) R t) atTop
        (𝓝 (kappa K 0 * (qt M T γ c f R t true + qt M T γ c f R t false))) := mean_G hcond t ht R
    have hx3 : 2 * kappa K 0 * pt M c f t ≠ 0 := mul_ne_zero (by positivity) hp
    have := hd.sub ((hbk.mul he).div hc hx3)
    have hval : (qt M T γ c f R t true - qt M T γ c f R t false) * wK K k =
        dV M T γ c f K R t k - pt M c f t * vK K k *
          (kappa K 0 * (qt M T γ c f R t true + qt M T γ c f R t false)) /
            (2 * kappa K 0 * pt M c f t) := by
      fin_cases k <;> simp [dV, vK, wK] <;> field_simp <;> ring
    rw [hval]; exact this
theorem Mpop_lim (hcond : Thm4Conditions M T γ c f K h Tn) :
    Tendsto (fun n => Mpop M γ c K (h n) (Tn n)) atTop (𝓝 (Fdens M T γ c f c • Mlim K)) := by
  have hK := hc_K hcond
  have hγ := hc_γ hcond
  refine tendsto_pi_nhds.2 fun k => tendsto_pi_nhds.2 fun l => ?_
  have hsum : (Fdens M T γ c f c • Mlim K) k l = ∑' t : ℕ,
      (if (t : ℕ∞) ≤ T then γ ^ t * pt M c f t * Mlim K k l else 0) := by
    rw [Matrix.smul_apply, smul_eq_mul]
    show (∑' t : ℕ, if (t : ℕ∞) ≤ T then γ ^ t * pt M c f t else 0) * Mlim K k l = _
    rw [← tsum_mul_right]
    congr 1; ext t; split_ifs <;> simp
  rw [hsum]
  have e : ∀ n, Mpop M γ c K (h n) (Tn n) k l = ∑ t ∈ range (Tn n + 1),
      γ ^ t * (mA M c K (h n) t k l - mB M c K (h n) t k * mB M c K (h n) t l /
        mC M c K (h n) t) := by
    intro n
    simp only [Mpop]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [per_Mt hK (hc_h hcond n)]
  simp_rw [e]
  refine tsum_trunc T Tn (hc_Tn hcond)
    (fun t n => γ ^ t * (mA M c K (h n) t k l - mB M c K (h n) t k * mB M c K (h n) t l /
        mC M c K (h n) t))
    (fun t => if (t : ℕ∞) ≤ T then γ ^ t * pt M c f t * Mlim K k l else 0)
    (fun t ht => if_neg ht) ?_ ?_ ?_
  · refine ((summable_pt hcond).mul_right (Mlim K k l)).congr fun t => ?_
    split_ifs <;> simp
  · intro t ht
    rw [if_pos ht, mul_assoc]
    exact (perM_lim hcond t ht k l).const_mul (γ ^ t)
  · intro ε hε
    obtain ⟨t0, ht0⟩ := loc_tail_run hcond (ε / 2) (by positivity)
    refine ⟨t0, ?_⟩
    filter_upwards [ht0] with n hn
    have hpos := hc_h hcond n
    calc ∑ t ∈ Ioc t0 (Tn n), |γ ^ t * (mA M c K (h n) t k l - mB M c K (h n) t k *
          mB M c K (h n) t l / mC M c K (h n) t)|
        ≤ ∑ t ∈ Ioc t0 (Tn n), 2 * (γ ^ t * ∫ ω, Kh K (h n) c (Zt ω t) ∂(law M c)) := by
          refine Finset.sum_le_sum fun t _ => ?_
          rw [abs_mul, abs_of_pos (pow_pos hγ t)]
          have := perM_abs (M := M) (c := c) hK hpos t k l
          have h2 : 0 < γ ^ t := pow_pos hγ t
          calc _ ≤ γ ^ t * (2 * mC M c K (h n) t) := by gcongr
            _ = _ := by unfold mC; ring
      _ = 2 * ∑ t ∈ Ioc t0 (Tn n), γ ^ t * ∫ ω, Kh K (h n) c (Zt ω t) ∂(law M c) := by
          rw [Finset.mul_sum]
      _ ≤ 2 * (ε / 2) := by gcongr
      _ = ε := by ring
theorem vpop_lim (hcond : Thm4Conditions M T γ c f K h Tn) (R : Resp) :
    Tendsto (fun n => vpop M γ c K (h n) (Tn n) R) atTop
      (𝓝 (gradSum M T γ c f R • wK K)) := by
  have hK := hc_K hcond
  have hγ := hc_γ hcond
  rw [tendsto_pi_nhds]; intro k
  have hsum : (gradSum M T γ c f R • wK K) k = ∑' t : ℕ,
      (if (t : ℕ∞) ≤ T then γ ^ t * (qt M T γ c f R t true - qt M T γ c f R t false) * wK K k
        else 0) := by
    rw [Pi.smul_apply, smul_eq_mul, gradSum_eq hcond R]
    unfold dsum
    rw [← (summable_qt hcond R true).tsum_sub (summable_qt hcond R false), ← tsum_mul_right]
    congr 1; ext t; split_ifs <;> ring
  rw [hsum]
  have e : ∀ n, vpop M γ c K (h n) (Tn n) R k = ∑ t ∈ range (Tn n + 1),
      γ ^ t * (mD M γ c K (h n) (Tn n) R t k - mB M c K (h n) t k *
        mE M γ c K (h n) (Tn n) R t / mC M c K (h n) t) := by
    intro n
    simp only [vpop]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [per_vt hK (hc_h hcond n) t
      (integrable_KhG2 hcond n R t (Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)))]
  simp_rw [e]
  refine tsum_trunc T Tn (hc_Tn hcond)
    (fun t n => γ ^ t * (mD M γ c K (h n) (Tn n) R t k - mB M c K (h n) t k *
        mE M γ c K (h n) (Tn n) R t / mC M c K (h n) t))
    (fun t => if (t : ℕ∞) ≤ T then
      γ ^ t * (qt M T γ c f R t true - qt M T γ c f R t false) * wK K k else 0)
    (fun t ht => if_neg ht) ?_ ?_ ?_
  · refine (((summable_qt hcond R true).sub (summable_qt hcond R false)).mul_right
      (wK K k)).congr fun t => ?_
    split_ifs <;> ring
  · intro t ht
    rw [if_pos ht, mul_assoc]
    exact (perV_lim hcond t ht R k).const_mul (γ ^ t)
  · intro ε hε
    obtain ⟨t0, ht0⟩ := loc_tail_resp hcond R (ε / 2) (by positivity)
    refine ⟨t0, ?_⟩
    filter_upwards [ht0] with n hn
    obtain ⟨hint, hn⟩ := hn
    have hpos := hc_h hcond n
    calc ∑ t ∈ Ioc t0 (Tn n), |γ ^ t * (mD M γ c K (h n) (Tn n) R t k - mB M c K (h n) t k *
          mE M γ c K (h n) (Tn n) R t / mC M c K (h n) t)|
        ≤ ∑ t ∈ Ioc t0 (Tn n), 2 * (γ ^ t *
            ∫ ω, Kh K (h n) c (Zt ω t) * |Gam γ (Tn n) R ω t| ∂(law M c)) := by
          refine Finset.sum_le_sum fun t ht => ?_
          rw [abs_mul, abs_of_pos (pow_pos hγ t)]
          have := perV_abs hK hpos t (hint t ht) k
          have h2 : 0 < γ ^ t := pow_pos hγ t
          calc _ ≤ γ ^ t * (2 * ∫ ω, Kh K (h n) c (Zt ω t) * |Gam γ (Tn n) R ω t| ∂(law M c)) := by
                gcongr
            _ = _ := by ring
      _ = 2 * ∑ t ∈ Ioc t0 (Tn n), γ ^ t *
            ∫ ω, Kh K (h n) c (Zt ω t) * |Gam γ (Tn n) R ω t| ∂(law M c) := by
          rw [Finset.mul_sum]
      _ ≤ 2 * (ε / 2) := by gcongr
      _ = ε := by ring
end limits
section CoreSec
open Finset Matrix
section core
variable {I Tt : Type*} [Fintype I] [Fintype Tt]
lemma sum_sq_decomp (w a : I → ℝ) (d : ℝ) (ha : ∑ i, w i * a i = 0) :
    ∑ i, w i * (a i + d) ^ 2 = ∑ i, w i * a i ^ 2 + (∑ i, w i) * d ^ 2 := by
  have e : ∀ i, w i * (a i + d) ^ 2 = w i * a i ^ 2 + 2 * d * (w i * a i) + d ^ 2 * w i := by
    intro i; ring
  simp_rw [e, Finset.sum_add_distrib, ← Finset.mul_sum, ha]; ring
lemma sum3_swap (F : I → Tt → Fin 3 → ℝ) :
    ∑ i, ∑ t, ∑ k, F i t k = ∑ k, ∑ i, ∑ t, F i t k := by
  calc ∑ i, ∑ t, ∑ k, F i t k = ∑ i, ∑ k, ∑ t, F i t k := by
        congr 1; ext i; exact Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ t, F i t k := Finset.sum_comm
lemma wsum_center (w y : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∑ i, w i * (y i - (∑ j, w j * y j) / ∑ j, w j) = 0 := by
  by_cases hW : ∑ j, w j = 0
  · have hz : ∀ i, w i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hw j)).mp hW i (Finset.mem_univ i)
    simp [hz]
  · have e : ∀ i, w i * (y i - (∑ j, w j * y j) / ∑ j, w j) =
        w i * y i - ((∑ j, w j * y j) / ∑ j, w j) * w i := by intro i; ring
    simp_rw [e, Finset.sum_sub_distrib, ← Finset.mul_sum]
    field_simp; ring
lemma dot_center (w : I → ℝ) (X : I → Fin 3 → ℝ) (Xb : Fin 3 → ℝ)
    (hXb : ∀ k, ∑ i, w i * (X i k - Xb k) = 0) (ψ : Fin 3 → ℝ) :
    ∑ i, w i * (ψ ⬝ᵥ (X i - Xb)) = 0 := by
  have : ∀ i, w i * (ψ ⬝ᵥ (X i - Xb)) = ∑ k, ψ k * (w i * (X i k - Xb k)) := by
    intro i; simp only [dotProduct, Pi.sub_apply, Finset.mul_sum]; congr 1; ext k; ring
  rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_comm]
  simp [← Finset.mul_sum, hXb]
theorem wls_core (w : I → Tt → ℝ) (hw : ∀ i t, 0 ≤ w i t) (X : I → Tt → Fin 3 → ℝ)
    (Xb : Tt → Fin 3 → ℝ) (hXb : ∀ t k, ∑ i, w i t * (X i t k - Xb t k) = 0)
    (y : I → Tt → ℝ) (ψs : Fin 3 → ℝ)
    (hnorm : ∀ k, ∑ i, ∑ t, w i t * (X i t k - Xb t k) * (y i t - ψs ⬝ᵥ (X i t - Xb t)) = 0)
    (hpd : ∀ v : Fin 3 → ℝ, (∀ i t, w i t * (v ⬝ᵥ (X i t - Xb t)) = 0) → v = 0) :
    (∀ (ψ : Fin 3 → ℝ) (α α' : Tt → ℝ), (∀ t, (∑ i, w i t) ≠ 0 → α t = α' t) →
      ∑ i, ∑ t, w i t * (y i t - ψ ⬝ᵥ X i t - α t) ^ 2 =
        ∑ i, ∑ t, w i t * (y i t - ψ ⬝ᵥ X i t - α' t) ^ 2) ∧
    (∀ (ψ : Fin 3 → ℝ) (α : Tt → ℝ),
      ∑ i, ∑ t, w i t * (y i t - ψs ⬝ᵥ X i t -
          ((∑ j, w j t * y j t) / (∑ j, w j t) - ψs ⬝ᵥ Xb t)) ^ 2 ≤
        ∑ i, ∑ t, w i t * (y i t - ψ ⬝ᵥ X i t - α t) ^ 2) ∧
    (∀ (ψ : Fin 3 → ℝ) (α : Tt → ℝ),
      ∑ i, ∑ t, w i t * (y i t - ψ ⬝ᵥ X i t - α t) ^ 2 ≤
        ∑ i, ∑ t, w i t * (y i t - ψs ⬝ᵥ X i t -
          ((∑ j, w j t * y j t) / (∑ j, w j t) - ψs ⬝ᵥ Xb t)) ^ 2 →
      ψ = ψs ∧ ∀ t, (∑ i, w i t) ≠ 0 →
        α t = (∑ j, w j t * y j t) / (∑ j, w j t) - ψs ⬝ᵥ Xb t) := by
  set yb : Tt → ℝ := fun t => (∑ j, w j t * y j t) / (∑ j, w j t) with hyb
  set G : (Fin 3 → ℝ) → (Tt → ℝ) → ℝ :=
    fun ψ α => ∑ i, ∑ t, w i t * (y i t - ψ ⬝ᵥ X i t - α t) ^ 2 with hG
  set P : (Fin 3 → ℝ) → ℝ :=
    fun ψ => ∑ i, ∑ t, w i t * ((y i t - yb t) - ψ ⬝ᵥ (X i t - Xb t)) ^ 2 with hP
  have step1 : ∀ ψ α, G ψ α = P ψ + ∑ t, (∑ i, w i t) * (yb t - ψ ⬝ᵥ Xb t - α t) ^ 2 := by
    intro ψ α
    simp only [hG, hP]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun i t =>
      w i t * ((y i t - yb t) - ψ ⬝ᵥ (X i t - Xb t)) ^ 2), ← Finset.sum_add_distrib]
    congr 1; ext t
    have e : ∀ i, y i t - ψ ⬝ᵥ X i t - α t =
        ((y i t - yb t) - ψ ⬝ᵥ (X i t - Xb t)) + (yb t - ψ ⬝ᵥ Xb t - α t) := by
      intro i; rw [dotProduct_sub]; ring
    simp_rw [e]
    apply sum_sq_decomp
    have e2 : ∀ i, w i t * ((y i t - yb t) - ψ ⬝ᵥ (X i t - Xb t)) =
        w i t * (y i t - yb t) - w i t * (ψ ⬝ᵥ (X i t - Xb t)) := by intro i; ring
    simp_rw [e2, Finset.sum_sub_distrib]
    rw [dot_center (fun i => w i t) (fun i => X i t) (Xb t) (hXb t) ψ]
    simp only [hyb]
    rw [wsum_center (fun i => w i t) (fun i => y i t) (fun i => hw i t)]; ring
  have hck : ∀ k, ∑ i, ∑ t, w i t * (X i t k - Xb t k) *
      ((y i t - yb t) - ψs ⬝ᵥ (X i t - Xb t)) = 0 := by
    intro k
    have e : ∀ i t, w i t * (X i t k - Xb t k) * ((y i t - yb t) - ψs ⬝ᵥ (X i t - Xb t)) =
        w i t * (X i t k - Xb t k) * (y i t - ψs ⬝ᵥ (X i t - Xb t)) -
          yb t * (w i t * (X i t k - Xb t k)) := by intro i t; ring
    simp_rw [e, Finset.sum_sub_distrib, hnorm k]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, hXb]
  have step2 : ∀ ψ, P ψ = P ψs + ∑ i, ∑ t, w i t * ((ψ - ψs) ⬝ᵥ (X i t - Xb t)) ^ 2 := by
    intro ψ
    simp only [hP]
    set v := ψ - ψs
    have e : ∀ i t, w i t * ((y i t - yb t) - ψ ⬝ᵥ (X i t - Xb t)) ^ 2 =
        w i t * ((y i t - yb t) - ψs ⬝ᵥ (X i t - Xb t)) ^ 2 -
          2 * (w i t * ((y i t - yb t) - ψs ⬝ᵥ (X i t - Xb t)) * (v ⬝ᵥ (X i t - Xb t))) +
          w i t * (v ⬝ᵥ (X i t - Xb t)) ^ 2 := by
      intro i t
      have : ψ ⬝ᵥ (X i t - Xb t) = ψs ⬝ᵥ (X i t - Xb t) + v ⬝ᵥ (X i t - Xb t) := by
        simp only [v, sub_dotProduct]; ring
      rw [this]; ring
    simp_rw [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hcross : ∑ i, ∑ t, w i t * ((y i t - yb t) - ψs ⬝ᵥ (X i t - Xb t)) *
        (v ⬝ᵥ (X i t - Xb t)) = 0 := by
      have e3 : ∀ i t, w i t * ((y i t - yb t) - ψs ⬝ᵥ (X i t - Xb t)) *
          (v ⬝ᵥ (X i t - Xb t)) = ∑ k, v k * (w i t * (X i t k - Xb t k) *
            ((y i t - yb t) - ψs ⬝ᵥ (X i t - Xb t))) := by
        intro i t
        simp only [dotProduct, Pi.sub_apply]
        rw [Finset.mul_sum]; congr 1; ext k; ring
      simp_rw [e3]
      rw [sum3_swap (fun i t k => v k * (w i t * (X i t k - Xb t k) *
            ((y i t - yb t) - ψs ⬝ᵥ (X i t - Xb t))))]
      refine Finset.sum_eq_zero fun k _ => ?_
      simp_rw [← Finset.mul_sum]; rw [hck k, mul_zero]
    rw [hcross]; ring
  have Qnn : ∀ v : Fin 3 → ℝ, 0 ≤ ∑ i, ∑ t, w i t * (v ⬝ᵥ (X i t - Xb t)) ^ 2 :=
    fun v => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun t _ =>
      mul_nonneg (hw i t) (sq_nonneg _)
  have Snn : ∀ (ψ : Fin 3 → ℝ) (α : Tt → ℝ), 0 ≤ ∑ t, (∑ i, w i t) * (yb t - ψ ⬝ᵥ Xb t - α t) ^ 2 :=
    fun _ _ => Finset.sum_nonneg fun t _ =>
      mul_nonneg (Finset.sum_nonneg fun i _ => hw i t) (sq_nonneg _)
  have hmin : G ψs (fun t => yb t - ψs ⬝ᵥ Xb t) = P ψs := by
    rw [step1]; simp
  refine ⟨?_, ?_, ?_⟩
  · intro ψ α α' hαα'
    show G ψ α = G ψ α'
    rw [step1, step1]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hW : ∑ i, w i t = 0
    · rw [hW]; ring
    · rw [hαα' t hW]
  · intro ψ α
    show G ψs (fun t => yb t - ψs ⬝ᵥ Xb t) ≤ G ψ α
    rw [hmin, step1, step2 ψ]
    linarith [Qnn (ψ - ψs), Snn ψ α]
  · intro ψ α hle
    change G ψ α ≤ G ψs (fun t => yb t - ψs ⬝ᵥ Xb t) at hle
    rw [hmin, step1, step2 ψ] at hle
    have hQ := Qnn (ψ - ψs)
    have hS := Snn ψ α
    have hQ0 : ∑ i, ∑ t, w i t * ((ψ - ψs) ⬝ᵥ (X i t - Xb t)) ^ 2 = 0 := by linarith
    have hS0 : ∑ t, (∑ i, w i t) * (yb t - ψ ⬝ᵥ Xb t - α t) ^ 2 = 0 := by linarith
    have hv : ψ - ψs = 0 := by
      apply hpd
      intro i t
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun t _ =>
        mul_nonneg (hw i t) (sq_nonneg _))).mp hQ0 i (Finset.mem_univ i)
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ =>
        mul_nonneg (hw i t) (sq_nonneg _))).mp h1 t (Finset.mem_univ t)
      rcases mul_eq_zero.mp h2 with h | h
      · rw [h, zero_mul]
      · rw [pow_eq_zero_iff (by norm_num)] at h; rw [h, mul_zero]
    have hψ : ψ = ψs := sub_eq_zero.mp hv
    refine ⟨hψ, fun t hW => ?_⟩
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ =>
      mul_nonneg (Finset.sum_nonneg fun i _ => hw i t) (sq_nonneg _))).mp hS0 t
        (Finset.mem_univ t)
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h hW
    · rw [pow_eq_zero_iff (by norm_num), hψ] at h
      show α t = yb t - ψs ⬝ᵥ Xb t
      linarith
end core
section app
def wF (γ c : ℝ) (K : ℝ → ℝ) (h : ℝ) (Tn : ℕ) {n : ℕ} (D : Sample n) (i : Fin n)
    (t : Fin (Tn + 1)) : ℝ :=
  γ ^ (t : ℕ) * Kh K h c (Zt (D i) t)
lemma fkw_nonneg (K : ℝ → ℝ) (hK : ∀ u, 0 ≤ K u) (h c : ℝ) (z : EReal) : 0 ≤ kw K h c z := by
  unfold kw; split_ifs
  · exact le_rfl
  · exact hK _
lemma fKh_nonneg (K : ℝ → ℝ) (hK : ∀ u, 0 ≤ K u) (h c : ℝ) (hh : 0 < h) (z : EReal) :
    0 ≤ Kh K h c z := div_nonneg (fkw_nonneg K hK h c z) hh.le
lemma Memp_mulVec (γ c : ℝ) (K : ℝ → ℝ) (h : ℝ) (Tn n : ℕ) (D : Sample n) (u : Fin 3 → ℝ)
    (k : Fin 3) :
    (Memp γ c K h Tn D *ᵥ u) k = (1 / (n : ℝ)) * ∑ i, ∑ t : Fin (Tn + 1),
      wF γ c K h Tn D i t * (Xreg h c (D i) t k - Xbar c K h D t k) *
        (u ⬝ᵥ (Xreg h c (D i) t - Xbar c K h D t)) := by
  simp only [Matrix.mulVec, dotProduct, Memp, wF, Finset.sum_range, Pi.sub_apply]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [← sum3_swap]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ =>
    Finset.sum_congr rfl fun l _ => ?_
  ring
lemma vemp_eq (γ c : ℝ) (K : ℝ → ℝ) (h : ℝ) (Tn n : ℕ) (R : Resp) (D : Sample n) (k : Fin 3) :
    vemp γ c K h Tn R D k = (1 / (n : ℝ)) * ∑ i, ∑ t : Fin (Tn + 1),
      wF γ c K h Tn D i t * (Xreg h c (D i) t k - Xbar c K h D t k) * Gam γ Tn R (D i) t := by
  simp only [vemp, wF, Finset.sum_range]
lemma Xbar_center (γ c : ℝ) (K : ℝ → ℝ) (hK : ∀ u, 0 ≤ K u) (h : ℝ) (hh : 0 < h) (Tn n : ℕ)
    (D : Sample n) (t : Fin (Tn + 1)) (k : Fin 3) :
    ∑ i, wF γ c K h Tn D i t * (Xreg h c (D i) t k - Xbar c K h D t k) = 0 := by
  simp only [wF]
  have e : ∀ i, γ ^ (t : ℕ) * Kh K h c (Zt (D i) t) * (Xreg h c (D i) t k - Xbar c K h D t k) =
      γ ^ (t : ℕ) * (Kh K h c (Zt (D i) t) * Xreg h c (D i) t k -
        Xbar c K h D t k * Kh K h c (Zt (D i) t)) := by intro i; ring
  simp_rw [e, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  by_cases hS : ∑ i, Kh K h c (Zt (D i) t) = 0
  · have hz : ∀ i, Kh K h c (Zt (D i) t) = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => fKh_nonneg K hK h c hh _)).mp hS i
        (Finset.mem_univ i)
    simp [hz]
  · have hn : (n : ℝ) ≠ 0 := by
      rintro hn0
      have : n = 0 := by exact_mod_cast hn0
      subst this; simp at hS
    simp only [Xbar]
    rw [mul_div_mul_left _ _ (one_div_ne_zero hn)]
    field_simp
    ring
theorem emp_fwl (γ c : ℝ) (K : ℝ → ℝ) (h : ℝ) (Tn n : ℕ) (R : Resp) (D : Sample n)
    (hγ : 0 < γ) (hh : 0 < h) (hK : ∀ u, 0 ≤ K u)
    (hdet : IsUnit (Memp γ c K h Tn D).det) :
    (∃ θ : LLRParam Tn, IsMinOf (llrObj γ c K h Tn R D) θ) ∧
      ∀ θ : LLRParam Tn, IsMinOf (llrObj γ c K h Tn R D) θ →
        θ.1 = ((Memp γ c K h Tn D)⁻¹ *ᵥ vemp γ c K h Tn R D) 0 := by
  set Mm := Memp γ c K h Tn D with hMm
  set ψs := Mm⁻¹ *ᵥ vemp γ c K h Tn R D with hψs
  have hn : (n : ℝ) ≠ 0 := by
    rintro hn0
    have : n = 0 := by exact_mod_cast hn0
    subst this
    have : Mm = 0 := by ext k l; simp [hMm, Memp]
    rw [this] at hdet
    simp at hdet
  have hn' : (0 : ℝ) < n := lt_of_le_of_ne (Nat.cast_nonneg n) (Ne.symm hn)
  set w := wF γ c K h Tn D with hwdef
  set X : Fin n → Fin (Tn + 1) → Fin 3 → ℝ := fun i t => Xreg h c (D i) t with hX
  set Xb : Fin (Tn + 1) → Fin 3 → ℝ := fun t => Xbar c K h D t with hXbd
  set y : Fin n → Fin (Tn + 1) → ℝ := fun i t => Gam γ Tn R (D i) t with hy
  have hw : ∀ i t, 0 ≤ w i t := fun i t =>
    mul_nonneg (pow_nonneg hγ.le _) (fKh_nonneg K hK h c hh _)
  have hXb : ∀ t k, ∑ i, w i t * (X i t k - Xb t k) = 0 := fun t k =>
    Xbar_center γ c K hK h hh Tn n D t k
  have hMψ : Mm *ᵥ ψs = vemp γ c K h Tn R D := by
    rw [hψs, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hnorm : ∀ k, ∑ i, ∑ t, w i t * (X i t k - Xb t k) * (y i t - ψs ⬝ᵥ (X i t - Xb t)) = 0 := by
    intro k
    have h1 := congrFun hMψ k
    rw [hMm, Memp_mulVec, vemp_eq] at h1
    have hS : (∑ i, ∑ t, w i t * (X i t k - Xb t k) * (ψs ⬝ᵥ (X i t - Xb t))) =
        ∑ i, ∑ t, w i t * (X i t k - Xb t k) * y i t :=
      mul_left_cancel₀ (one_div_ne_zero hn) h1
    have e : (∑ i, ∑ t, w i t * (X i t k - Xb t k) * (y i t - ψs ⬝ᵥ (X i t - Xb t))) =
        (∑ i, ∑ t, w i t * (X i t k - Xb t k) * y i t) -
          ∑ i, ∑ t, w i t * (X i t k - Xb t k) * (ψs ⬝ᵥ (X i t - Xb t)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      ring
    rw [e, hS, sub_self]
  have hpd : ∀ v : Fin 3 → ℝ, (∀ i t, w i t * (v ⬝ᵥ (X i t - Xb t)) = 0) → v = 0 := by
    intro v hv
    have hMv : Mm *ᵥ v = 0 := by
      ext k
      rw [hMm, Memp_mulVec]
      simp only [Pi.zero_apply]
      have : ∀ i t, wF γ c K h Tn D i t * (Xreg h c (D i) t k - Xbar c K h D t k) *
          (v ⬝ᵥ (Xreg h c (D i) t - Xbar c K h D t)) = 0 := by
        intro i t
        have := hv i t
        simp only [hwdef, hX, hXbd] at this
        rw [mul_comm (wF γ c K h Tn D i t) _, mul_assoc, this, mul_zero]
      rw [Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun t _ => this i t)), mul_zero]
    calc v = Mm⁻¹ *ᵥ (Mm *ᵥ v) := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      _ = 0 := by rw [hMv, Matrix.mulVec_zero]
  obtain ⟨hA, hB, hC⟩ := wls_core w hw X Xb hXb y ψs hnorm hpd
  set G : (Fin 3 → ℝ) → (Fin (Tn + 1) → ℝ) → ℝ :=
    fun ψ α => ∑ i, ∑ t, w i t * (y i t - ψ ⬝ᵥ X i t - α t) ^ 2 with hG
  set αs : Fin (Tn + 1) → ℝ := fun t => (∑ j, w j t * y j t) / (∑ j, w j t) - ψs ⬝ᵥ Xb t
  set ψof : LLRParam Tn → (Fin 3 → ℝ) := fun θ => ![θ.1, h * θ.2.2.1, h * θ.2.2.2] with hψof
  set F := llrObj γ c K h Tn R D with hF
  have hFG : ∀ θ, F θ = (h / n) * G (ψof θ) θ.2.1 := by
    intro θ
    simp only [hF, llrObj, hG, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_
    simp only [hwdef, wF, hy, hX, hψof, Kh, llrResid, Xreg, Ut, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    field_simp
    ring
  set α0 : Fin (Tn + 1) → ℝ := fun t => if (∑ i, w i t) ≠ 0 then αs t else 0 with hα0
  set θs : LLRParam Tn := (ψs 0, α0, ψs 1 / h, ψs 2 / h) with hθs
  have hψθs : ψof θs = ψs := by
    ext j; fin_cases j <;> simp [hψof, hθs] <;> field_simp
  have hGα0 : G ψs α0 = G ψs αs := by
    apply hA; intro t ht; simp [hα0, ht]
  have hhn : 0 < h / n := div_pos hh hn'
  have hminθs : IsMinOf F θs := by
    intro θ'
    rw [hFG, hFG, hψθs, hGα0]
    exact mul_le_mul_of_nonneg_left (hB _ _) hhn.le
  have hcharθ : ∀ θ', IsMinOf F θ' → ψof θ' = ψs ∧
      ∀ t, (∑ i, w i t) ≠ 0 → θ'.2.1 t = αs t := by
    intro θ' hθ'
    have h1 := hθ' θs
    rw [hFG, hFG, hψθs, hGα0] at h1
    exact hC _ _ (le_of_mul_le_mul_left h1 hhn)
  refine ⟨⟨θs, hminθs⟩, fun θ' hθ' => ?_⟩
  have h0 := congrFun (hcharθ θ' hθ').1 0
  simpa [hψof] using h0
end app
end CoreSec
section generic
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
theorem cip_map {ι : Type*} [Fintype ι] (X : ι → ∀ n, Ω n → ℝ) (x : ι → ℝ)
    (hX : ∀ i, ConvInProb μ (X i) (x i)) (g : (ι → ℝ) → ℝ) (hg : ContinuousAt g x) :
    ConvInProb μ (fun n ω => g (fun i => X i n ω)) (g x) := by
  intro ε hε
  obtain ⟨δ, hδ, hδg⟩ := Metric.continuousAt_iff.1 hg ε hε
  have hsub : ∀ n, {ω | ε ≤ |g (fun i => X i n ω) - g x|} ⊆
      ⋃ i, {ω | δ / 2 ≤ |X i n ω - x i|} := by
    intro n ω hω
    by_contra hcon
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hcon
    have hd : dist (fun i => X i n ω) x < δ := by
      refine lt_of_le_of_lt ((dist_pi_le_iff (by linarith)).2 fun i => ?_) (by linarith : δ / 2 < δ)
      rw [Real.dist_eq]; exact (hcon i).le
    have := hδg hd
    rw [Real.dist_eq] at this
    exact absurd hω (by simp only [Set.mem_ofPred_eq, not_le]; exact this)
  have hlim : Tendsto (fun n => ∑ i, μ n {ω | δ / 2 ≤ |X i n ω - x i|}) atTop (𝓝 0) := by
    rw [show (0 : ℝ≥0∞) = ∑ _i : ι, 0 by simp]
    exact tendsto_finsetSum _ fun i _ => hX i (δ / 2) (by linarith)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le)
    fun n => (measure_mono (hsub n)).trans (measure_iUnion_fintype_le _ _)
theorem cip_sub_det {X : ∀ n, Ω n → ℝ} {p : ℕ → ℝ} {x : ℝ} (hX : ConvInProb μ X x)
    (hp : Tendsto p atTop (𝓝 x)) : ConvInProb μ (fun n ω => X n ω - p n) 0 := by
  intro ε hε
  have hev : ∀ᶠ n in atTop, |p n - x| < ε / 2 := by
    have := (Metric.tendsto_atTop.1 hp) (ε / 2) (by linarith)
    obtain ⟨N, hN⟩ := this
    exact eventually_atTop.2 ⟨N, fun n hn => by rw [← Real.dist_eq]; exact hN n hn⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hX (ε / 2) (by linarith))
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hev] with n hn
  refine measure_mono fun ω hω => ?_
  simp only [Set.mem_setOf_eq, sub_zero] at hω ⊢
  have : |X n ω - p n| ≤ |X n ω - x| + |p n - x| := by
    calc |X n ω - p n| = |(X n ω - x) - (p n - x)| := by ring_nf
      _ ≤ |X n ω - x| + |p n - x| := abs_sub _ _
  linarith
end generic
section final
variable {M : Model} {T : ℕ∞} {γ c : ℝ} {f : (t : ℕ) → PHist t → ℝ → ℝ} {K : ℝ → ℝ}
  {h : ℕ → ℝ} {Tn : ℕ → ℕ}
theorem det_lim_ne (hcond : Thm4Conditions M T γ c f K h Tn) :
    (Fdens M T γ c f c • Mlim K).det ≠ 0 := by
  rw [Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (Fdens_pos hcond).ne') (Mlim_det K (hc_K hcond)).ne_zero
theorem Mpop_det_ev (hcond : Thm4Conditions M T γ c f K h Tn) :
    ∀ᶠ n in atTop, IsUnit (Mpop M γ c K (h n) (Tn n)).det := by
  have h1 : Tendsto (fun n => (Mpop M γ c K (h n) (Tn n)).det) atTop
      (𝓝 (Fdens M T γ c f c • Mlim K).det) :=
    ((continuous_id.matrix_det).tendsto _).comp (Mpop_lim hcond)
  filter_upwards [h1.eventually_ne (det_lim_ne hcond)] with n hn
  exact isUnit_iff_ne_zero.2 hn
theorem lim_value (hcond : Thm4Conditions M T γ c f K h Tn) (R : Resp) :
    ((Fdens M T γ c f c • Mlim K)⁻¹ *ᵥ (gradSum M T γ c f R • wK K)) 0 = tauR M T γ c f R := by
  have hK := hc_K hcond
  have hF := Fdens_pos hcond
  have hinv : (Fdens M T γ c f c • Mlim K)⁻¹ = (Fdens M T γ c f c)⁻¹ • (Mlim K)⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.nonsing_inv_mul _ (Mlim_det K hK), smul_smul,
      inv_mul_cancel₀ hF.ne', one_smul]
  rw [hinv, Matrix.smul_mulVec, Matrix.mulVec_smul]
  have hw := Mlim_inv_w K hK
  rw [show wK K = ![kappa K 0 / 2, kappa K 1, kappa K 1 / 2] from rfl, hw, tauR_eq hcond R]
  simp [div_eq_mul_inv, mul_comm]
theorem popTau_ev (hcond : Thm4Conditions M T γ c f K h Tn) (R : Resp) :
    ∀ᶠ n in atTop, IsUnit (Mpop M γ c K (h n) (Tn n)).det ∧
      (∃ θ : LLRParam (Tn n), IsMinOf (popObj M γ c K (h n) (Tn n) R) θ) ∧
      (∀ θ : LLRParam (Tn n), IsMinOf (popObj M γ c K (h n) (Tn n) R) θ →
        θ.1 = ((Mpop M γ c K (h n) (Tn n))⁻¹ *ᵥ vpop M γ c K (h n) (Tn n) R) 0) ∧
      popTau M γ c K (h n) (Tn n) R =
        ((Mpop M γ c K (h n) (Tn n))⁻¹ *ᵥ vpop M γ c K (h n) (Tn n) R) 0 := by
  filter_upwards [Mpop_det_ev hcond] with n hn
  obtain ⟨h1, h2, h3⟩ := pop_fwl (hc_K hcond) (hc_γ hcond) (hc_h hcond n)
    (fun t ht => integrable_KhG2 hcond n R t ht) hn
  exact ⟨hn, h1, h2, h3⟩
theorem population_optimizer_consistency (M : Model) (T : ℕ∞) (γ c : ℝ)
    (f : (t : ℕ) → PHist t → ℝ → ℝ) (K : ℝ → ℝ) (h : ℕ → ℝ) (Tn : ℕ → ℕ)
    (hcond : Thm4Conditions M T γ c f K h Tn) (R : Resp) :
    Tendsto (fun n => popTau M γ c K (h n) (Tn n) R) atTop (𝓝 (tauR M T γ c f R)) := by
  set L := Fdens M T γ c f c • Mlim K with hL
  have hdetL : L.det ≠ 0 := det_lim_ne hcond
  have hinv : Tendsto (fun n => (Mpop M γ c K (h n) (Tn n))⁻¹) atTop (𝓝 L⁻¹) :=
    (continuousAt_matrix_inv L (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hdetL)
      ).tendsto.comp (Mpop_lim hcond)
  have hmv : Tendsto (fun n => (Mpop M γ c K (h n) (Tn n))⁻¹ *ᵥ vpop M γ c K (h n) (Tn n) R)
      atTop (𝓝 (L⁻¹ *ᵥ (gradSum M T γ c f R • wK K))) :=
    ((Continuous.matrix_mulVec continuous_fst continuous_snd).tendsto _).comp
      (hinv.prodMk_nhds (vpop_lim hcond R))
  have h0 := ((continuous_apply 0).tendsto _).comp hmv
  rw [lim_value hcond R] at h0
  refine h0.congr' ?_
  filter_upwards [popTau_ev hcond R] with n hn
  exact hn.2.2.2.symm
theorem empirical_optimizer_concentration_of (M : Model) (T : ℕ∞) (γ c : ℝ)
    (f : (t : ℕ) → PHist t → ℝ → ℝ) (K : ℝ → ℝ) (h : ℕ → ℝ) (Tn : ℕ → ℕ)
    (hcond : Thm4Conditions M T γ c f K h Tn) (R : Resp)
    (hcons : ConvInProb (sampleLaw M c) (fun n D => tauHat γ c K (h n) (Tn n) R D)
      (tauR M T γ c f R)) :
    ConvInProb (sampleLaw M c)
      (fun n D => tauHat γ c K (h n) (Tn n) R D - popTau M γ c K (h n) (Tn n) R) 0 :=
  cip_sub_det hcons (population_optimizer_consistency M T γ c f K h Tn hcond R)
theorem fixed_effects_representation_of (M : Model) (T : ℕ∞) (γ c : ℝ)
    (f : (t : ℕ) → PHist t → ℝ → ℝ) (K : ℝ → ℝ) (h : ℕ → ℝ) (Tn : ℕ → ℕ)
    (hcond : Thm4Conditions M T γ c f K h Tn) (R : Resp)
    (hMemp : ∀ k l : Fin 3, ConvInProb (sampleLaw M c)
      (fun n D => Memp γ c K (h n) (Tn n) D k l) (Fdens M T γ c f c * Mlim K k l)) :
    (∀ᶠ n in atTop, IsUnit (Mpop M γ c K (h n) (Tn n)).det ∧
      (∃ θ : LLRParam (Tn n), IsMinOf (popObj M γ c K (h n) (Tn n) R) θ) ∧
      ∀ θ : LLRParam (Tn n), IsMinOf (popObj M γ c K (h n) (Tn n) R) θ →
        θ.1 = ((Mpop M γ c K (h n) (Tn n))⁻¹ *ᵥ vpop M γ c K (h n) (Tn n) R) 0) ∧
    ProbTendstoOne (sampleLaw M c)
      (fun n => {D : Sample n | IsUnit (Memp γ c K (h n) (Tn n) D).det}) ∧
    ∀ (n : ℕ) (D : Sample n), IsUnit (Memp γ c K (h n) (Tn n) D).det →
      (∃ θ : LLRParam (Tn n), IsMinOf (llrObj γ c K (h n) (Tn n) R D) θ) ∧
      ∀ θ : LLRParam (Tn n), IsMinOf (llrObj γ c K (h n) (Tn n) R D) θ →
        θ.1 = ((Memp γ c K (h n) (Tn n) D)⁻¹ *ᵥ vemp γ c K (h n) (Tn n) R D) 0 := by
  refine ⟨?_, ?_, fun n D hD => emp_fwl γ c K (h n) (Tn n) n R D (hc_γ hcond) (hc_h hcond n)
    (hc_K hcond).2.1 hD⟩
  · filter_upwards [popTau_ev hcond R] with n hn
    exact ⟨hn.1, hn.2.1, hn.2.2.1⟩
  · set L := Fdens M T γ c f c • Mlim K with hL
    have hdetL : L.det ≠ 0 := det_lim_ne hcond
    have hdc := cip_map (μ := sampleLaw M c) (fun kl : Fin 3 × Fin 3 => fun n D =>
        Memp γ c K (h n) (Tn n) D kl.1 kl.2) (fun kl => L kl.1 kl.2)
      (fun kl => by simpa [hL] using hMemp kl.1 kl.2)
      (fun v => (Matrix.of fun k l => v (k, l)).det)
      ((Continuous.matrix_det (continuous_pi fun k => continuous_pi fun l =>
        continuous_apply (k, l))).continuousAt)
    have hd : 0 < |L.det| := abs_pos.2 hdetL
    unfold ProbTendstoOne
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hdc _ hd)
      (fun _ => bot_le) fun n => measure_mono fun D hD => ?_
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, isUnit_iff_ne_zero, not_not] at hD ⊢
    have e1 : (Matrix.of fun k l => Memp γ c K (h n) (Tn n) D (k, l).1 (k, l).2) =
        Memp γ c K (h n) (Tn n) D := by ext k l; rfl
    have e2 : (Matrix.of fun k l => L (k, l).1 (k, l).2) = L := by ext k l; rfl
    simp only [e1, e2, hD, zero_sub, abs_neg, le_refl]
end final
end C23
end G2
end DynThreshRD
end
end
section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Topology
namespace DynThreshRD
namespace G2
namespace C23
theorem empirical_optimizer_concentration (M : Model) (T : ℕ∞) (γ c : ℝ)
    (f : (t : ℕ) → PHist t → ℝ → ℝ) (K : ℝ → ℝ) (h : ℕ → ℝ) (Tn : ℕ → ℕ)
    (hcond : Thm4Conditions M T γ c f K h Tn) (R : Resp) :
    ConvInProb (sampleLaw M c)
      (fun n D => tauHat γ c K (h n) (Tn n) R D - popTau M γ c K (h n) (Tn n) R) 0 :=
  empirical_optimizer_concentration_of M T γ c f K h Tn hcond R
    (CONC.tauHat_consistent hcond R)
theorem fixed_effects_representation (M : Model) (T : ℕ∞) (γ c : ℝ)
    (f : (t : ℕ) → PHist t → ℝ → ℝ) (K : ℝ → ℝ) (h : ℕ → ℝ) (Tn : ℕ → ℕ)
    (hcond : Thm4Conditions M T γ c f K h Tn) (R : Resp) :
    (∀ᶠ n in atTop, IsUnit (Mpop M γ c K (h n) (Tn n)).det ∧
      (∃ θ : LLRParam (Tn n), IsMinOf (popObj M γ c K (h n) (Tn n) R) θ) ∧
      ∀ θ : LLRParam (Tn n), IsMinOf (popObj M γ c K (h n) (Tn n) R) θ →
        θ.1 = ((Mpop M γ c K (h n) (Tn n))⁻¹ *ᵥ vpop M γ c K (h n) (Tn n) R) 0) ∧
    ProbTendstoOne (sampleLaw M c)
      (fun n => {D : Sample n | IsUnit (Memp γ c K (h n) (Tn n) D).det}) ∧
    ∀ (n : ℕ) (D : Sample n), IsUnit (Memp γ c K (h n) (Tn n) D).det →
      (∃ θ : LLRParam (Tn n), IsMinOf (llrObj γ c K (h n) (Tn n) R D) θ) ∧
      ∀ θ : LLRParam (Tn n), IsMinOf (llrObj γ c K (h n) (Tn n) R D) θ →
        θ.1 = ((Memp γ c K (h n) (Tn n) D)⁻¹ *ᵥ vemp γ c K (h n) (Tn n) R D) 0 :=
  fixed_effects_representation_of M T γ c f K h Tn hcond R
    (fun k l => CONC.cip_Memp hcond k l)
end C23
end G2
end DynThreshRD
end
section
open MeasureTheory ProbabilityTheory Filter Matrix
open DynThreshRD
theorem solution (M : Model) (T : ℕ∞) (γ c : ℝ)
    (f : (t : ℕ) → PHist t → ℝ → ℝ) (K : ℝ → ℝ) (h : ℕ → ℝ) (Tn : ℕ → ℕ)
    (hcond : Thm4Conditions M T γ c f K h Tn) (R : Resp) :
    (∀ᶠ n in atTop, IsUnit (Mpop M γ c K (h n) (Tn n)).det ∧
      (∃ θ : LLRParam (Tn n), IsMinOf (popObj M γ c K (h n) (Tn n) R) θ) ∧
      ∀ θ : LLRParam (Tn n), IsMinOf (popObj M γ c K (h n) (Tn n) R) θ →
        θ.1 = ((Mpop M γ c K (h n) (Tn n))⁻¹ *ᵥ vpop M γ c K (h n) (Tn n) R) 0) ∧
    ProbTendstoOne (sampleLaw M c)
      (fun n => {D : Sample n | IsUnit (Memp γ c K (h n) (Tn n) D).det}) ∧
    ∀ (n : ℕ) (D : Sample n), IsUnit (Memp γ c K (h n) (Tn n) D).det →
      (∃ θ : LLRParam (Tn n), IsMinOf (llrObj γ c K (h n) (Tn n) R D) θ) ∧
      ∀ θ : LLRParam (Tn n), IsMinOf (llrObj γ c K (h n) (Tn n) R D) θ →
        θ.1 = ((Memp γ c K (h n) (Tn n) D)⁻¹ *ᵥ vemp γ c K (h n) (Tn n) R D) 0 := by
  exact DynThreshRD.G2.C23.fixed_effects_representation M T γ c f K h Tn hcond R
end
