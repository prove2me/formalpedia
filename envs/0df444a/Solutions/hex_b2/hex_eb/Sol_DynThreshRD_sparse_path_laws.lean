-- Prove2me | solution 1 for DynThreshRD.sparse_path_laws
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:53:00.890364+00:00
-- url     : https://prove2.me/submissions/4ae1036a-cde0-4786-8ae7-b3884e5396aa

import Definitions.hex_6c.hex_0c.Def_DynThreshRD_SparsePaths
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
end LOC
end G2
end DynThreshRD
end
end
open MeasureTheory ProbabilityTheory Filter Finset Preorder
open DynThreshRD DynThreshRD.G2.LOC DynThreshRD.SparseDesign
open scoped ENNReal Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false

private lemma first_snoc {t : ℕ} (s : PHist (t+1)) (o : Obs) :
    first (Fin.snoc s o) = first s := by
  change (((Fin.snoc s o : PHist (t+2))) (Fin.castSucc (0 : Fin (t+1)))).2.2 = _
  rw [Fin.snoc_castSucc]; rfl

private lemma forced_succ_eq {t : ℕ} (s : PHist (t+1)) (z : EReal) (a : Bool) :
    forcedLaw model 0 (t+1) s z a =
    contLaw model 0 (t+2) (Fin.snoc s (z,a,ret (t+1) ⌊first s⌋₊)) := by
  unfold forcedLaw
  rw [show model.kY (t+1) (s,z,a) = Measure.dirac (ret (t+1) ⌊first s⌋₊) from rfl]
  exact Measure.dirac_bind (measurable_forcedFun _ _ _ _ _ _) _

private lemma cont_obs (d t : ℕ) (s : PHist (t+1)) (F : Obs → ℝ≥0∞) (mF : Measurable F) :
    (∫⁻ ω, F (ω ((t+1+d)+1)) ∂contLaw model 0 (t+1) s) =
      ∫⁻ z, F (z,thr 0 z,ret (t+1+d) ⌊first s⌋₊) ∂run (t+1+d) ⌊first s⌋₊ := by
  induction d generalizing t with
  | zero =>
    rw [lintegral_contLaw model 0 (t+1) s (G := fun ω => F (ω (t+1+0+1))) (mF.comp (measurable_pi_apply _))]
    apply lintegral_congr
    intro z
    rw [forced_succ_eq]
    have hh := ae_contLaw model 0 (t+2) (Fin.snoc s (z,thr 0 z,ret (t+1) ⌊first s⌋₊))
    have he : (fun ω : ℕ → Obs => F (ω (t+1+0+1))) =ᵐ[contLaw model 0 (t+2)
      (Fin.snoc s (z,thr 0 z,ret (t+1) ⌊first s⌋₊))] fun _ => F (z,thr 0 z,ret (t+1) ⌊first s⌋₊) := by
      filter_upwards [hh] with ω hω
      exact congrArg F ((congrFun hω (Fin.last (t+1))).trans (Fin.snoc_last _ _))
    rw [lintegral_congr_ae he,lintegral_const,measure_univ,mul_one]
  | succ d ih =>
    rw [lintegral_contLaw model 0 (t+1) s (G := fun ω => F (ω (t+1+(d+1)+1))) (mF.comp (measurable_pi_apply _))]
    have he (z : EReal) :
        (∫⁻ ω, F (ω (t+1+(d+1)+1)) ∂forcedLaw model 0 (t+1) s z (thr 0 z)) =
          ∫⁻ z, F (z,thr 0 z,ret (t+1+(d+1)) ⌊first s⌋₊) ∂run (t+1+(d+1)) ⌊first s⌋₊ := by
      rw [forced_succ_eq]
      rw [show t+1+(d+1) = (t+1)+1+d by omega]
      simpa only [first_snoc] using
        ih (t+1) (Fin.snoc s (z,thr 0 z,ret (t+1) ⌊first s⌋₊))
    simp_rw [he,lintegral_const,measure_univ,mul_one]

private lemma cont_obs_map {t p : ℕ} (hp : t+1 ≤ p) (s : PHist (t+1)) :
    (contLaw model 0 (t+1) s).map (fun ω => ω (p+1)) =
    (run p ⌊first s⌋₊).map (fun z : EReal => ((z,thr 0 z,ret p ⌊first s⌋₊) : Obs)) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hp
  apply Measure.ext_of_lintegral
  intro F mF
  have mg : Measurable (fun z : EReal => ((z,thr 0 z,ret (t+1+d) ⌊first s⌋₊) : Obs)) :=
    measurable_id.prodMk ((measurable_thr 0).prodMk measurable_const)
  rw [lintegral_map mF (measurable_pi_apply _),lintegral_map mF mg]
  exact cont_obs d t s F mF

private lemma cont_marked {t p : ℕ} (hp : t+1 ≤ p) (s : PHist (t+1)) :
    ∀ᵐ ω ∂contLaw model 0 (t+1) s, ω (p+1) = marked ⌊first s⌋₊ (Zt ω (slot ⌊first s⌋₊)) p := by
  let j := ⌊first s⌋₊
  have hm : Measurable (fun z : EReal => ((z,thr 0 z,ret p j) : Obs)) :=
    measurable_id.prodMk ((measurable_thr 0).prodMk measurable_const)
  by_cases he : p = slot j
  · have h : ∀ᵐ o ∂(contLaw model 0 (t+1) s).map (fun ω => ω (p+1)),
          o = (o.1,thr 0 o.1,ret p j) := by
      rw [cont_obs_map hp]
      apply ae_map_iff hm.aemeasurable (measurableSet_eq_fun measurable_id
        (measurable_fst.prodMk (((measurable_thr 0).comp measurable_fst).prodMk measurable_const))) |>.2
      exact .of_forall fun _ => rfl
    filter_upwards [ae_of_ae_map (measurable_pi_apply _).aemeasurable h] with ω hω
    simpa [marked,← he,Zt,j] using hω
  · have h : ∀ᵐ o ∂(contLaw model 0 (t+1) s).map (fun ω => ω (p+1)),
          o = ((⊥,thr 0 ⊥,ret p j) : Obs) := by
      rw [cont_obs_map hp]
      change ∀ᵐ o ∂(run p j).map _, _
      rw [run, if_neg he,Measure.map_dirac' hm,ae_dirac_eq]
      exact Filter.eventually_pure.2 rfl
    filter_upwards [ae_of_ae_map (measurable_pi_apply _).aemeasurable h] with ω hω
    simpa only [marked,show p ≠ slot ⌊first s⌋₊ from he,if_false] using hω

private lemma cont_fill {t : ℕ} (s : PHist (t+1)) :
    contLaw model 0 (t+1) s = (scheduled ⌊first s⌋₊).map (fill s ⌊first s⌋₊) := by
  let j := ⌊first s⌋₊
  let μ := contLaw model 0 (t+1) s
  have hall : ∀ᵐ ω ∂μ, ∀ p, t+1 ≤ p → ω (p+1) = marked j (Zt ω (slot j)) p := by
    apply ae_all_iff.2
    intro p
    by_cases hp : t+1 ≤ p
    · exact (cont_marked hp s).mono fun _ h _ => h
    · exact .of_forall fun _ h => (hp h).elim
  have hω : (fun ω => ω) =ᵐ[μ] fun ω => fill s j (Zt ω (slot j)) := by
    filter_upwards [hall,ae_traj_frestrict model 0 (t+1) (liftHist (t+1) s)] with ω hall hh
    funext i
    cases i with
    | zero =>
      have he := congrFun hh ⟨0,by simp⟩
      simpa [fill,frestrictLe,liftHist] using he
    | succ p =>
      by_cases hp : p < t+1
      · have he := congrFun hh ⟨p+1,by simp; omega⟩
        simpa [fill,frestrictLe,liftHist,hp] using he
      · simpa [fill,hp] using hall p (Nat.le_of_not_gt hp)
  have eq := Measure.map_congr (mβ := (inferInstance : MeasurableSpace (ℕ → Obs))) hω
  change μ.map id = μ.map (fill s j ∘ fun ω => Zt ω (slot j)) at eq
  rw [Measure.map_id] at eq
  change μ = (scheduled j).map (fill s j)
  rw [eq,← Measure.map_map (measurable_fill s j) (measurable_Zt (slot j))]
  by_cases hs : t+1 ≤ slot j
  · have he : μ.map (fun ω => Zt ω (slot j)) = scheduled j := by
      change μ.map (Prod.fst ∘ fun ω => ω (slot j+1)) = _
      rw [← Measure.map_map measurable_fst (measurable_pi_apply _),cont_obs_map hs s]
      have m : Measurable (fun z : EReal => ((z,thr 0 z,ret (slot j) j) : Obs)) :=
        measurable_id.prodMk ((measurable_thr 0).prodMk measurable_const)
      rw [Measure.map_map measurable_fst m]
      change (run (slot j) j).map id = scheduled j
      simp [run]
    rw [he]
  · have hf : fill s j = fun _ => fill s j ⊥ := by
      funext z i
      unfold fill marked
      split_ifs <;> try rfl
      all_goals omega
    rw [hf]
    simp [μ,Measure.map_apply (measurable_Zt _) MeasurableSet.univ]

private lemma law_mix : law model 0 = trajectoryMixture := by
  let empty : PHist 0 := Fin.elim0
  have he : law model 0 = contLaw model 0 0 empty := by
    rw [law_eq,contLaw]
    congr 1
    funext i
    have hi : (i:ℕ) = 0 := Nat.le_zero.mp (Finset.mem_Iic.mp i.2)
    simp [liftHist,hi,MeasurableEquiv.piUnique]
  apply Measure.ext_of_lintegral
  intro F mF
  rw [he,lintegral_contLaw model 0 0 empty mF]
  have eμ : model.kZ 0 empty = Measure.dirac ⊥ := rfl
  have mfun : Measurable (fun z => ∫⁻ ω, F ω ∂forcedLaw model 0 0 empty z (thr 0 z)) := by
    simp_rw [← FK_apply]
    exact mF.lintegral_kernel.comp (measurable_const.prodMk (measurable_id.prodMk (measurable_thr 0)))
  rw [eμ,lintegral_dirac' _ mfun,lintegral_forcedLaw model 0 0 empty _ _ mF]
  change ∫⁻ y, _ ∂latent = _
  rw [latent,lintegral_map _ Measurable.of_discrete,trajectoryMixture,
    Measure.lintegral_bind Measurable.of_discrete.aemeasurable mF.aemeasurable]
  · apply lintegral_congr
    intro j
    rw [cont_fill]; congr 1
    have hs : Fin.snoc empty ((⊥,thr 0 ⊥,(j:ℝ)) : Obs) = (fun _ : Fin 1 => ((⊥,false,(j:ℝ)) : Obs)) := by
      funext i
      have : i = Fin.last 0 := Fin.ext (by have := i.isLt; simp)
      rw [this,Fin.snoc_last]
      simp [thr]
    simp [hs,first,observations]
  · exact (mF.lintegral_kernel (κ := contK model 0 1)).comp ((measurable_snoc 0).comp ((measurable_const (a := empty)).prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_id))))

theorem solution :
    law model 0 = trajectoryMixture ∧
    ∀ (t : ℕ) (s : PHist (t+1)), contLaw model 0 (t+1) s =
      (scheduled ⌊first s⌋₊).map (fill s ⌊first s⌋₊) :=
  ⟨law_mix,fun _ s => cont_fill s⟩
