-- Prove2me | solution 1 for PlaceboDiscontinuity.lemma_B_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T02:30:38.915159+00:00
-- url     : https://prove2.me/submissions/ae898be3-306a-4533-aad4-b96c00584db1

import Mathlib
import Definitions.hex_56.hex_c4.Def_PlaceboDiscontinuity_Model
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace PDDT1
open PlaceboDiscontinuity
lemma map_bind' {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {m : Measure α} {f : α → Measure β} (hf : AEMeasurable f m) {g : β → γ} (hg : Measurable g) :
    (m.bind f).map g = m.bind (fun a => (f a).map g) := by
  ext s hs
  rw [Measure.map_apply hg hs, Measure.bind_apply (hg hs) hf,
    Measure.bind_apply (f := fun a => (f a).map g) hs
      ((Measure.measurable_map g hg).comp_aemeasurable hf)]
  refine lintegral_congr fun a => ?_
  rw [Measure.map_apply hg hs]
variable {𝒵 𝒰 𝒲 Hy Hw Ha : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒰]
    [MeasurableSpace 𝒲] [MeasurableSpace Hy] [MeasurableSpace Hw] [MeasurableSpace Ha]
    (M : Model 𝒵 𝒰 𝒲 Hy Hw Ha)
noncomputable def kDU (d : ℝ) : Kernel 𝒰 (𝒵 × (Hy × Hw × Ha)) :=
  (M.zGivenDU.comap (fun u => (d, u)) (measurable_const.prodMk measurable_id)) ⊗ₖ
    (M.noise.comap (fun p : 𝒰 × 𝒵 => (d, p.2, p.1)) (by fun_prop))
instance kDU_markov (d : ℝ) : IsMarkovKernel (kDU M d) := by unfold kDU; infer_instance
lemma aemeas_noise_pair (d : ℝ) (u : 𝒰) (m : Measure 𝒵) :
    AEMeasurable (fun z => (M.noise (d, z, u)).map (fun η => (z, η))) m := by
  have : (fun z => (M.noise (d, z, u)).map (fun η => (z, η))) =
      ⇑(Kernel.id ×ₖ M.noise.comap (fun z : 𝒵 => (d, z, u)) (by fun_prop)) := by
    funext z
    rw [Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod, Kernel.comap_apply]
  rw [this]
  exact (Kernel.measurable _).aemeasurable
lemma kDU_apply (d : ℝ) (u : 𝒰) : kDU M d u = M.lawDU d u := by
  ext s hs
  rw [kDU, Kernel.compProd_apply hs, Model.lawDU, Measure.bind_apply hs (aemeas_noise_pair M d u _)]
  simp only [Kernel.comap_apply]
  refine lintegral_congr fun z => ?_
  rw [Measure.map_apply (by fun_prop) hs]
instance lawDU_prob (d : ℝ) (u : 𝒰) : IsProbabilityMeasure (M.lawDU d u) := by
  rw [← kDU_apply]; infer_instance
lemma lawD_eq (d : ℝ) : M.lawD d = M.lawU d ⊗ₘ kDU M d := by
  rw [Measure.compProd_eq_comp_prod, Model.lawD]
  unfold Measure.bind
  congr 2
  funext u
  rw [Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod, kDU_apply, Model.lawDU,
    map_bind' (aemeas_noise_pair M d u _) (by fun_prop)]
  congr 2
  funext z
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  rfl
instance lawD_prob (d : ℝ) : IsProbabilityMeasure (M.lawD d) := by
  rw [lawD_eq]; infer_instance
lemma Yof_eq (d : ℝ) (z : 𝒵) (u : 𝒰) (η : Hy × Hw × Ha) :
    M.Yof d z u η = if M.Aof d z u η = 1 then M.Y 1 d z u η.1 else M.Y 0 d z u η.1 := by
  unfold Model.Yof
  rcases M.A_binary d z u η.2.2 with h | h <;> simp [Model.Aof, h]
lemma Wof_eq (d : ℝ) (z : 𝒵) (u : 𝒰) (η : Hy × Hw × Ha) :
    M.Wof d z u η = if M.Aof d z u η = 1 then M.W 1 d z u η.2.1 else M.W 0 d z u η.2.1 := by
  unfold Model.Wof
  rcases M.A_binary d z u η.2.2 with h | h <;> simp [Model.Aof, h]
lemma meas_Aof (d : ℝ) : Measurable (fun p : 𝒵 × 𝒰 × (Hy × Hw × Ha) => M.Aof d p.1 p.2.1 p.2.2) :=
  (M.measurable_A d).comp
    (show Measurable (fun p : 𝒵 × 𝒰 × (Hy × Hw × Ha) => (p.1, p.2.1, p.2.2.2.2)) by fun_prop)
lemma meas_Yof (d : ℝ) : Measurable (fun p : 𝒵 × 𝒰 × (Hy × Hw × Ha) => M.Yof d p.1 p.2.1 p.2.2) := by
  classical
  have h1 := (M.measurable_Y 1 d).comp
    (show Measurable (fun p : 𝒵 × 𝒰 × (Hy × Hw × Ha) => (p.1, p.2.1, p.2.2.1)) by fun_prop)
  have h0 := (M.measurable_Y 0 d).comp
    (show Measurable (fun p : 𝒵 × 𝒰 × (Hy × Hw × Ha) => (p.1, p.2.1, p.2.2.1)) by fun_prop)
  have hs : MeasurableSet {p : 𝒵 × 𝒰 × (Hy × Hw × Ha) | M.Aof d p.1 p.2.1 p.2.2 = 1} :=
    meas_Aof M d (measurableSet_singleton 1)
  have := @Measurable.ite _ _ _ _ _ _ (fun p : 𝒵 × 𝒰 × (Hy × Hw × Ha) => M.Aof d p.1 p.2.1 p.2.2 = 1) (fun _ => inferInstance) hs h1 h0
  convert this using 1
  funext p
  rw [Yof_eq]; rfl
lemma meas_Wof (d : ℝ) : Measurable (fun p : 𝒵 × 𝒰 × (Hy × Hw × Ha) => M.Wof d p.1 p.2.1 p.2.2) := by
  classical
  have h1 := (M.measurable_W 1 d).comp
    (show Measurable (fun p : 𝒵 × 𝒰 × (Hy × Hw × Ha) => (p.1, p.2.1, p.2.2.2.1)) by fun_prop)
  have h0 := (M.measurable_W 0 d).comp
    (show Measurable (fun p : 𝒵 × 𝒰 × (Hy × Hw × Ha) => (p.1, p.2.1, p.2.2.2.1)) by fun_prop)
  have hs : MeasurableSet {p : 𝒵 × 𝒰 × (Hy × Hw × Ha) | M.Aof d p.1 p.2.1 p.2.2 = 1} :=
    meas_Aof M d (measurableSet_singleton 1)
  have := @Measurable.ite _ _ _ _ _ _ (fun p : 𝒵 × 𝒰 × (Hy × Hw × Ha) => M.Aof d p.1 p.2.1 p.2.2 = 1) (fun _ => inferInstance) hs h1 h0
  convert this using 1
  funext p
  rw [Wof_eq]; rfl
lemma meas_Wof_u (d : ℝ) (u : 𝒰) : Measurable (fun p : 𝒵 × (Hy × Hw × Ha) => M.Wof d p.1 u p.2) :=
  (meas_Wof M d).comp (show Measurable (fun p : 𝒵 × (Hy × Hw × Ha) => (p.1, u, p.2)) by fun_prop)
lemma meas_Wof_D (d : ℝ) :
    Measurable (fun p : 𝒰 × 𝒵 × (Hy × Hw × Ha) => M.Wof d p.2.1 p.1 p.2.2) :=
  (meas_Wof M d).comp
    (show Measurable (fun p : 𝒰 × 𝒵 × (Hy × Hw × Ha) => (p.2.1, p.1, p.2.2)) by fun_prop)
lemma meas_intDU (d : ℝ) (F : 𝒵 × 𝒰 × (Hy × Hw × Ha) → ℝ) (hF : Measurable F) :
    Measurable (fun u => ∫ p, F (p.1, u, p.2) ∂(M.lawDU d u)) := by
  have := (show StronglyMeasurable (fun q : 𝒰 × (𝒵 × (Hy × Hw × Ha)) => F (q.2.1, q.1, q.2.2)) from
    (hF.comp (by fun_prop)).stronglyMeasurable).integral_kernel_prod_right' (κ := kDU M d)
  simp_rw [kDU_apply] at this
  exact this.measurable
lemma meas_EY_DU (d : ℝ) : Measurable (fun u => M.EY_DU d u) :=
  meas_intDU M d (fun p => M.Yof d p.1 p.2.1 p.2.2) (meas_Yof M d)
lemma meas_EYr_DU (a d : ℝ) : Measurable (fun u => M.EYr_DU a d u) :=
  meas_intDU M d (fun p => M.Yr a d p.2.1 p.2.2.1)
    ((M.measurable_Yr a d).comp
      (show Measurable (fun p : 𝒵 × 𝒰 × (Hy × Hw × Ha) => (p.2.1, p.2.2.1)) by fun_prop))
lemma meas_intW (d : ℝ) (g : 𝒲 → ℝ) (hg : Measurable g) :
    Measurable (fun u => ∫ w, g w ∂(M.lawW_DU d u)) := by
  have h := meas_intDU M d (fun p => g (M.Wof d p.1 p.2.1 p.2.2)) (hg.comp (meas_Wof M d))
  convert h using 1
  funext u
  simp only [Model.lawW_DU]
  rw [integral_map (meas_Wof_u M d u).aemeasurable hg.aestronglyMeasurable]
instance lawW_DU_prob (d : ℝ) (u : 𝒰) : IsProbabilityMeasure (M.lawW_DU d u) := by
  unfold Model.lawW_DU
  exact Measure.isProbabilityMeasure_map (meas_Wof_u M d u).aemeasurable
instance lawW_D_prob (d : ℝ) : IsProbabilityMeasure (M.lawW_D d) := by
  unfold Model.lawW_D
  exact Measure.isProbabilityMeasure_map (meas_Wof_D M d).aemeasurable
lemma int_lawW_D (d : ℝ) (g : 𝒲 → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ w, |g w| ≤ C) :
    ∫ w, g w ∂(M.lawW_D d) = ∫ u, (∫ w, g w ∂(M.lawW_DU d u)) ∂(M.lawU d) := by
  have hW := meas_Wof M d
  unfold Model.lawW_D
  rw [integral_map (meas_Wof_D M d).aemeasurable hg.aestronglyMeasurable, lawD_eq]
  rw [Measure.integral_compProd]
  · refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [Model.lawW_DU]
    rw [kDU_apply, integral_map (meas_Wof_u M d u).aemeasurable hg.aestronglyMeasurable]
  · refine Integrable.of_bound (C := C) ?_ (Eventually.of_forall fun p => ?_)
    · exact (hg.comp ((meas_Wof_D M d).comp (show Measurable
        (fun p : 𝒰 × 𝒵 × (Hy × Hw × Ha) => (p.1, p.2.1, p.2.2)) by fun_prop))).aestronglyMeasurable
    · simpa [Real.norm_eq_abs] using hC _
lemma ae_lawDU {ε : ℝ} {Zε : Set 𝒵} (hZ : M.IsPlaceboSupport ε Zε) {d : ℝ}
    (hd : d ∈ Dnbhd M.dstar ε) (u : 𝒰) {P : 𝒵 × (Hy × Hw × Ha) → Prop}
    (hP : MeasurableSet {x | P x}) (h : ∀ z ∈ Zε, ∀ᵐ η ∂(M.noise (d, z, u)), P (z, η)) :
    ∀ᵐ p ∂(M.lawDU d u), P p := by
  rw [← kDU_apply, kDU]
  refine Kernel.ae_compProd_of_ae_ae hP ?_
  simp only [Kernel.comap_apply]
  have hz : ∀ᵐ z ∂(M.zGivenDU (d, u)), z ∈ Zε := by
    rw [ae_iff]; exact hZ.2 d hd u
  filter_upwards [hz] with z hz
  exact h z hz
lemma ae_lawD {ε : ℝ} {Zε : Set 𝒵} (hZ : M.IsPlaceboSupport ε Zε) {d : ℝ}
    (hd : d ∈ Dnbhd M.dstar ε) {P : 𝒰 × 𝒵 × (Hy × Hw × Ha) → Prop}
    (hP : MeasurableSet {x | P x}) (h : ∀ u, ∀ z ∈ Zε, ∀ᵐ η ∂(M.noise (d, z, u)), P (u, z, η)) :
    ∀ᵐ p ∂(M.lawD d), P p := by
  rw [lawD_eq]
  refine Measure.ae_compProd_of_ae_ae hP (Eventually.of_forall fun u => ?_)
  rw [kDU_apply]
  exact ae_lawDU M hZ hd u (P := fun p => P (u, p))
    (measurable_prodMk_left hP) (h u)
noncomputable def clip (Ar : ℝ → Ha → ℝ) (d : ℝ) (a : Ha) : ℝ := if Ar d a = 1 then 1 else 0
lemma meas_clip (Ar : ℝ → Ha → ℝ) (hAr : ∀ d, Measurable (Ar d)) (d : ℝ) :
    Measurable (clip Ar d) := by
  classical
  unfold clip
  exact Measurable.ite ((hAr d) (measurableSet_singleton 1)) measurable_const measurable_const
lemma excl_pointwise {ε : ℝ} {Zε : Set 𝒵} (hX : M.Exclusion ε Zε) (Ar : ℝ → Ha → ℝ)
    (hAex : ∀ d ∈ Dnbhd M.dstar ε, ∀ z ∈ Zε, ∀ u,
      ∀ᵐ η ∂(M.noise (d, z, u)), M.A d z u η.2.2 = Ar d η.2.2)
    {d : ℝ} (hd : d ∈ Dnbhd M.dstar ε) {z : 𝒵} (hz : z ∈ Zε) (u : 𝒰) :
    ∀ᵐ η ∂(M.noise (d, z, u)), M.Aof d z u η = clip Ar d η.2.2 ∧
      M.Yof d z u η = clip Ar d η.2.2 * M.Yr 1 d u η.1 + (1 - clip Ar d η.2.2) * M.Yr 0 d u η.1 := by
  have h1 := hX.1 d hd z hz u 1 (by simp)
  have h0 := hX.1 d hd z hz u 0 (by simp)
  filter_upwards [h1, h0, hAex d hd z hz u] with η e1 e0 eA
  have hA : M.Aof d z u η = clip Ar d η.2.2 := by
    unfold Model.Aof clip
    rcases M.A_binary d z u η.2.2 with h | h <;> rw [← eA, h] <;> norm_num
  refine ⟨hA, ?_⟩
  unfold Model.Yof
  rw [hA]
  unfold clip
  split_ifs
  · simp [e1]
  · simp [e0]
lemma meas_Yr_u (a d : ℝ) (u : 𝒰) : Measurable (fun y : Hy => M.Yr a d u y) :=
  (M.measurable_Yr a d).comp (show Measurable (fun y : Hy => (u, y)) by fun_prop)
lemma meas_Yof_u (d : ℝ) (u : 𝒰) : Measurable (fun p : 𝒵 × (Hy × Hw × Ha) => M.Yof d p.1 u p.2) :=
  (meas_Yof M d).comp (show Measurable (fun p : 𝒵 × (Hy × Hw × Ha) => (p.1, u, p.2)) by fun_prop)
lemma meas_Aof_u (d : ℝ) (u : 𝒰) : Measurable (fun p : 𝒵 × (Hy × Hw × Ha) => M.Aof d p.1 u p.2) :=
  (meas_Aof M d).comp (show Measurable (fun p : 𝒵 × (Hy × Hw × Ha) => (p.1, u, p.2)) by fun_prop)
lemma ae_Yof_lawDU {ε : ℝ} {Zε : Set 𝒵} (hZ : M.IsPlaceboSupport ε Zε) (hX : M.Exclusion ε Zε)
    (Ar : ℝ → Ha → ℝ) (hAr : ∀ d, Measurable (Ar d))
    (hAex : ∀ d ∈ Dnbhd M.dstar ε, ∀ z ∈ Zε, ∀ u,
      ∀ᵐ η ∂(M.noise (d, z, u)), M.A d z u η.2.2 = Ar d η.2.2)
    {d : ℝ} (hd : d ∈ Dnbhd M.dstar ε) (u : 𝒰) :
    ∀ᵐ p ∂(M.lawDU d u), M.Yof d p.1 u p.2 =
      clip Ar d p.2.2.2 * M.Yr 1 d u p.2.1 + (1 - clip Ar d p.2.2.2) * M.Yr 0 d u p.2.1 := by
  refine ae_lawDU M hZ hd u ?_ (fun z hz => ?_)
  · have hc := meas_clip Ar hAr d
    have h1 := meas_Yr_u M 1 d u
    have h0 := meas_Yr_u M 0 d u
    exact measurableSet_eq_fun (meas_Yof_u M d u) (by fun_prop)
  · filter_upwards [excl_pointwise M hX Ar hAex hd hz u] with η h using h.2
lemma clip_bound (Ar : ℝ → Ha → ℝ) (d : ℝ) (a : Ha) : |clip Ar d a| ≤ 1 := by
  unfold clip; split_ifs <;> norm_num
lemma EA_D_eq {ε : ℝ} {Zε : Set 𝒵} (hZ : M.IsPlaceboSupport ε Zε) (hX : M.Exclusion ε Zε)
    {d : ℝ} (hd : d ∈ Dnbhd M.dstar ε) :
    M.EA_D d = ∫ p, clip hX.2.2.choose d p.2.2.2.2 ∂(M.lawD d) := by
  obtain ⟨hAr, hAex⟩ := hX.2.2.choose_spec
  unfold Model.EA_D
  refine integral_congr_ae (ae_lawD M hZ hd ?_ fun u z hz => ?_)
  · exact measurableSet_eq_fun ((meas_Aof M d).comp
      (show Measurable (fun p : 𝒰 × 𝒵 × (Hy × Hw × Ha) => (p.2.1, p.1, p.2.2)) by fun_prop))
      ((meas_clip _ hAr d).comp (by fun_prop))
  · filter_upwards [excl_pointwise M hX _ hAex hd hz u] with η h using h.1
lemma decomp {ε : ℝ} {Zε : Set 𝒵} (hZ : M.IsPlaceboSupport ε Zε) (hX : M.Exclusion ε Zε)
    (h4 : M.Assumption4 ε) (hAS : M.Assumption3 ε ∨ M.IsSharp ε) {d : ℝ}
    (hd : d ∈ Dnbhd M.dstar ε) (u : 𝒰) :
    M.EY_DU d u = M.EA_D d * M.EYr_DU 1 d u + (1 - M.EA_D d) * M.EYr_DU 0 d u := by
  obtain ⟨hAr, hAex⟩ := hX.2.2.choose_spec
  set Ar := hX.2.2.choose
  have hY := ae_Yof_lawDU M hZ hX Ar hAr hAex hd u
  have hI1 : Integrable (fun p : 𝒵 × (Hy × Hw × Ha) => M.Yr 1 d u p.2.1) (M.lawDU d u) :=
    h4.2.1 1 (by simp) d (Or.inl hd) u
  have hI0 : Integrable (fun p : 𝒵 × (Hy × Hw × Ha) => M.Yr 0 d u p.2.1) (M.lawDU d u) :=
    h4.2.1 0 (by simp) d (Or.inl hd) u
  have hc := meas_clip Ar hAr d
  rw [EA_D_eq M hZ hX hd]
  unfold Model.EY_DU Model.EYr_DU
  rw [integral_congr_ae hY]
  rcases hAS with h3 | ⟨⟨a, ha⟩, -⟩
  · 
    have h1 := meas_Yr_u M 1 d u
    have h0 := meas_Yr_u M 0 d u
    have hm : Measurable (fun p : 𝒵 × (Hy × Hw × Ha) => (p.2.1, p.2.2.2)) := by fun_prop
    have e1 : ∫ p, (clip Ar d p.2.2.2 * M.Yr 1 d u p.2.1 + (1 - clip Ar d p.2.2.2) * M.Yr 0 d u p.2.1)
        ∂(M.lawDU d u) = ∫ q, (clip Ar d q.2 * M.Yr 1 d u q.1 + (1 - clip Ar d q.2) * M.Yr 0 d u q.1)
        ∂((M.lawDU d u).map (fun p => (p.2.1, p.2.2.2))) := by
      rw [integral_map hm.aemeasurable (by fun_prop)]
    rw [e1, h3 d hd u]
    set νy := (M.lawDU d u).map (fun p : 𝒵 × (Hy × Hw × Ha) => p.2.1)
    set νa := (M.lawD d).map (fun p : 𝒰 × 𝒵 × (Hy × Hw × Ha) => p.2.2.2.2)
    have : IsProbabilityMeasure νy := Measure.isProbabilityMeasure_map (by fun_prop)
    have : IsProbabilityMeasure νa := Measure.isProbabilityMeasure_map (by fun_prop)
    have iY1 : Integrable (fun y => M.Yr 1 d u y) νy :=
      (integrable_map_measure h1.aestronglyMeasurable (by fun_prop)).2 hI1
    have iY0 : Integrable (fun y => M.Yr 0 d u y) νy :=
      (integrable_map_measure h0.aestronglyMeasurable (by fun_prop)).2 hI0
    have iB : Integrable (clip Ar d) νa := by
      refine Integrable.of_bound (C := 1) hc.aestronglyMeasurable (Eventually.of_forall fun a => ?_)
      simpa [Real.norm_eq_abs] using clip_bound Ar d a
    have hsplit : (fun q : Hy × Ha => clip Ar d q.2 * M.Yr 1 d u q.1 +
        (1 - clip Ar d q.2) * M.Yr 0 d u q.1) =
        fun q => (M.Yr 1 d u q.1 - M.Yr 0 d u q.1) * clip Ar d q.2 + M.Yr 0 d u q.1 * (1 : Ha → ℝ) q.2 := by
      funext q; simp; ring
    have iD : Integrable (fun y => M.Yr 1 d u y - M.Yr 0 d u y) νy := iY1.sub iY0
    have i1 : Integrable (1 : Ha → ℝ) νa := integrable_const (1 : ℝ)
    rw [hsplit, integral_add (iD.mul_prod iB) (iY0.mul_prod i1),
      integral_prod_mul (fun y => M.Yr 1 d u y - M.Yr 0 d u y) (clip Ar d),
      integral_prod_mul (fun y => M.Yr 0 d u y) (1 : Ha → ℝ), integral_sub iY1 iY0]
    have eB : ∫ a, clip Ar d a ∂νa = ∫ p, clip Ar d p.2.2.2.2 ∂(M.lawD d) :=
      integral_map (by fun_prop) hc.aestronglyMeasurable
    have eY : ∀ a : ℝ, ∫ y, M.Yr a d u y ∂νy = ∫ p, M.Yr a d u p.2.1 ∂(M.lawDU d u) := fun a =>
      integral_map (by fun_prop) (meas_Yr_u M a d u).aestronglyMeasurable
    rw [eB, eY 1, eY 0]
    simp
    ring
  · 
    have hEA : ∫ p, clip Ar d p.2.2.2.2 ∂(M.lawD d) = a d := by
      rw [← EA_D_eq M hZ hX hd]
      unfold Model.EA_D Model.Aof
      simp [ha]
    rw [hEA]
    have hB : ∀ᵐ p ∂(M.lawDU d u), clip Ar d p.2.2.2 = a d := by
      refine ae_lawDU M hZ hd u (measurableSet_eq_fun (hc.comp (by fun_prop)) measurable_const)
        (fun z hz => ?_)
      filter_upwards [excl_pointwise M hX Ar hAex hd hz u] with η h
      rw [← h.1]; unfold Model.Aof; rw [ha]
    rw [integral_congr_ae (hB.mono fun p hp => by
      show _ = (fun p : 𝒵 × (Hy × Hw × Ha) => a d * M.Yr 1 d u p.2.1 + (1 - a d) * M.Yr 0 d u p.2.1) p
      simp only [hp])]
    rw [integral_add (hI1.const_mul _) (hI0.const_mul _), integral_const_mul, integral_const_mul]
lemma dct {μ : Measure 𝒰} [IsProbabilityMeasure μ] {F : ℝ → 𝒰 → ℝ} {f : 𝒰 → ℝ} (C : ℝ)
    (hmeas : ∀ e, Measurable (F e)) (hbd : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ᵐ u ∂μ, |F e u| ≤ C)
    (hlim : ∀ u, Tendsto (fun e => F e u) (𝓝[>] 0) (𝓝 (f u))) :
    Tendsto (fun e => ∫ u, F e u ∂μ) (𝓝[>] 0) (𝓝 (∫ u, f u ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (Eventually.of_forall fun e => (hmeas e).aestronglyMeasurable) ?_ (integrable_const C)
    (Eventually.of_forall hlim)
  filter_upwards [hbd] with e he
  filter_upwards [he] with u hu
  simpa [Real.norm_eq_abs] using hu
lemma integrable_of_bd {μ : Measure 𝒰} [IsProbabilityMeasure μ] {F : 𝒰 → ℝ} (C : ℝ)
    (hmeas : Measurable F) (hbd : ∀ᵐ u ∂μ, |F u| ≤ C) : Integrable F μ :=
  Integrable.of_bound (C := C) hmeas.aestronglyMeasurable
    (hbd.mono fun u hu => by simpa [Real.norm_eq_abs] using hu)
lemma tau0_eq {ε : ℝ} (h4 : M.Assumption4 ε) :
    M.tau0 = ∫ u, (M.EYr_DU 1 M.dstar u - M.EYr_DU 0 M.dstar u) ∂(M.lawU M.dstar) := by
  unfold Model.tau0
  have hI := h4.2.2
  rw [lawD_eq] at hI ⊢
  rw [Measure.integral_compProd hI]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [kDU_apply]
  unfold Model.EYr_DU
  rw [← integral_sub (h4.2.1 1 (by simp) _ (Or.inr rfl) u) (h4.2.1 0 (by simp) _ (Or.inr rfl) u)]
lemma tendsto_EYr {ε : ℝ} (h4 : M.Assumption4 ε) (φ : ℝ → ℝ)
    (hφ : ∀ e ∈ Ioo (0 : ℝ) ε, φ e ∈ Dnbhd M.dstar ε) (hφt : Tendsto φ (𝓝[>] 0) (𝓝 M.dstar))
    (hε : 0 < ε) (a : ℝ) (ha : a ∈ ({0, 1} : Set ℝ)) (u : 𝒰) :
    Tendsto (fun e => M.EYr_DU a (φ e) u) (𝓝[>] 0) (𝓝 (M.EYr_DU a M.dstar u)) := by
  have hc := (h4.1 a ha u) M.dstar (Or.inr rfl)
  refine hc.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hφt, ?_⟩)
  filter_upwards [Ioo_mem_nhdsGT hε] with e he
  exact Or.inl (hφ e he)
lemma tendsto_EY {ε : ℝ} {Zε : Set 𝒵} (hZ : M.IsPlaceboSupport ε Zε) (hX : M.Exclusion ε Zε)
    (h4 : M.Assumption4 ε) (hAS : M.Assumption3 ε ∨ M.IsSharp ε) (hε : 0 < ε) (φ : ℝ → ℝ)
    (hφ : ∀ e ∈ Ioo (0 : ℝ) ε, φ e ∈ Dnbhd M.dstar ε) (hφt : Tendsto φ (𝓝[>] 0) (𝓝 M.dstar))
    (p : ℝ) (hp : Tendsto (fun e => M.EA_D (φ e)) (𝓝[>] 0) (𝓝 p)) (u : 𝒰) :
    Tendsto (fun e => M.EY_DU (φ e) u) (𝓝[>] 0)
      (𝓝 (p * M.EYr_DU 1 M.dstar u + (1 - p) * M.EYr_DU 0 M.dstar u)) := by
  have h1 := tendsto_EYr M h4 φ hφ hφt hε 1 (by simp) u
  have h0 := tendsto_EYr M h4 φ hφ hφt hε 0 (by simp) u
  have := (hp.mul h1).add (((tendsto_const_nhds (x := (1 : ℝ))).sub hp).mul h0)
  refine this.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hε] with e he
  rw [decomp M hZ hX h4 hAS (hφ e he) u]
lemma tendsto_intEY {ε : ℝ} {Zε : Set 𝒵} (hZ : M.IsPlaceboSupport ε Zε) (hX : M.Exclusion ε Zε)
    (h4 : M.Assumption4 ε) (hAS : M.Assumption3 ε ∨ M.IsSharp ε) (hε : 0 < ε) (φ : ℝ → ℝ)
    (hφ : ∀ e ∈ Ioo (0 : ℝ) ε, φ e ∈ Dnbhd M.dstar ε) (hφt : Tendsto φ (𝓝[>] 0) (𝓝 M.dstar))
    (p : ℝ) (hp : Tendsto (fun e => M.EA_D (φ e)) (𝓝[>] 0) (𝓝 p)) (C : ℝ)
    (hbd : ∀ e ∈ Ioo (0 : ℝ) ε, ∀ᵐ u ∂(M.lawU M.dstar), |M.EY_DU (φ e) u| ≤ C) :
    Tendsto (fun e => ∫ u, M.EY_DU (φ e) u ∂(M.lawU M.dstar)) (𝓝[>] 0)
      (𝓝 (∫ u, (p * M.EYr_DU 1 M.dstar u + (1 - p) * M.EYr_DU 0 M.dstar u) ∂(M.lawU M.dstar))) :=
  dct C (fun e => meas_EY_DU M (φ e))
    (by filter_upwards [Ioo_mem_nhdsGT hε] with e he using hbd e he)
    (tendsto_EY M hZ hX h4 hAS hε φ hφ hφt p hp)
lemma tendsto_plus (d : ℝ) : Tendsto (fun e : ℝ => d + e) (𝓝[>] 0) (𝓝 d) := by
  have : Tendsto (fun e : ℝ => d + e) (𝓝 0) (𝓝 (d + 0)) :=
    (continuous_const.add continuous_id).tendsto 0
  simpa using this.mono_left nhdsWithin_le_nhds
lemma tendsto_minus (d : ℝ) : Tendsto (fun e : ℝ => d - e) (𝓝[>] 0) (𝓝 d) := by
  have : Tendsto (fun e : ℝ => d - e) (𝓝 0) (𝓝 (d - 0)) :=
    (continuous_const.sub continuous_id).tendsto 0
  simpa using this.mono_left nhdsWithin_le_nhds
lemma plus_mem {ε d : ℝ} {e : ℝ} (he : e ∈ Ioo (0 : ℝ) ε) : d + e ∈ Dplus d ε := by
  unfold Dplus; constructor <;> linarith [he.1, he.2]
lemma minus_mem {ε d : ℝ} {e : ℝ} (he : e ∈ Ioo (0 : ℝ) ε) : d - e ∈ Dminus d ε := by
  unfold Dminus; constructor <;> linarith [he.1, he.2]
lemma core {ε : ℝ} {Zε : Set 𝒵} (hZ : M.IsPlaceboSupport ε Zε) (hX : M.Exclusion ε Zε)
    (h4 : M.Assumption4 ε) (hAS : M.Assumption3 ε ∨ M.IsSharp ε) (hε : 0 < ε)
    (ap am : ℝ) (hap : Tendsto (fun e => M.EA_D (M.dstar + e)) (𝓝[>] 0) (𝓝 ap))
    (ham : Tendsto (fun e => M.EA_D (M.dstar - e)) (𝓝[>] 0) (𝓝 am)) (C : ℝ)
    (hbdp : ∀ e ∈ Ioo (0 : ℝ) ε, ∀ᵐ u ∂(M.lawU M.dstar), |M.EY_DU (M.dstar + e) u| ≤ C)
    (hbdm : ∀ e ∈ Ioo (0 : ℝ) ε, ∀ᵐ u ∂(M.lawU M.dstar), |M.EY_DU (M.dstar - e) u| ≤ C)
    (Ip Im : ℝ)
    (hIp : Tendsto (fun e => ∫ u, M.EY_DU (M.dstar + e) u ∂(M.lawU M.dstar)) (𝓝[>] 0) (𝓝 Ip))
    (hIm : Tendsto (fun e => ∫ u, M.EY_DU (M.dstar - e) u ∂(M.lawU M.dstar)) (𝓝[>] 0) (𝓝 Im)) :
    Ip - Im = (ap - am) * M.tau0 := by
  have hφp : ∀ e ∈ Ioo (0 : ℝ) ε, M.dstar + e ∈ Dnbhd M.dstar ε := fun e he => Or.inr (plus_mem he)
  have hφm : ∀ e ∈ Ioo (0 : ℝ) ε, M.dstar - e ∈ Dnbhd M.dstar ε := fun e he => Or.inl (minus_mem he)
  have Tp := tendsto_EY M hZ hX h4 hAS hε _ hφp (tendsto_plus _) ap hap
  have Tm := tendsto_EY M hZ hX h4 hAS hε _ hφm (tendsto_minus _) am ham
  have T2 := dct (μ := M.lawU M.dstar)
    (F := fun e u => M.EY_DU (M.dstar + e) u - M.EY_DU (M.dstar - e) u) (C + C)
    (fun e => (meas_EY_DU M _).sub (meas_EY_DU M _))
    (by
      filter_upwards [Ioo_mem_nhdsGT hε] with e he
      filter_upwards [hbdp e he, hbdm e he] with u h1 h2
      calc |M.EY_DU (M.dstar + e) u - M.EY_DU (M.dstar - e) u|
          ≤ |M.EY_DU (M.dstar + e) u| + |M.EY_DU (M.dstar - e) u| := abs_sub _ _
        _ ≤ C + C := add_le_add h1 h2)
    (fun u => (Tp u).sub (Tm u))
  have T1 := hIp.sub hIm
  have T1' : Tendsto (fun e => ∫ u, (M.EY_DU (M.dstar + e) u - M.EY_DU (M.dstar - e) u)
      ∂(M.lawU M.dstar)) (𝓝[>] 0) (𝓝 (Ip - Im)) := by
    refine T1.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hε] with e he
    rw [integral_sub (integrable_of_bd C (meas_EY_DU M _) (hbdp e he))
      (integrable_of_bd C (meas_EY_DU M _) (hbdm e he))]
  rw [tendsto_nhds_unique T1' T2, tau0_eq M h4, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only
  ring
lemma jumpA_eq (ap am : ℝ) (hap : Tendsto (fun e => M.EA_D (M.dstar + e)) (𝓝[>] 0) (𝓝 ap))
    (ham : Tendsto (fun e => M.EA_D (M.dstar - e)) (𝓝[>] 0) (𝓝 am)) :
    Tendsto (fun e => M.EA_D (M.dstar + e) - M.EA_D (M.dstar - e)) (𝓝[>] 0) (𝓝 M.jumpA) ∧
      M.jumpA = ap - am := by
  have T := hap.sub ham
  have hj : M.jumpA = ap - am := T.limUnder_eq
  exact ⟨hj ▸ T, hj⟩
lemma sharp_lims {ε : ℝ} (hε : 0 < ε) (hs : M.IsSharp ε) (ap am : ℝ)
    (hap : Tendsto (fun e => M.EA_D (M.dstar + e)) (𝓝[>] 0) (𝓝 ap))
    (ham : Tendsto (fun e => M.EA_D (M.dstar - e)) (𝓝[>] 0) (𝓝 am)) : ap = 1 ∧ am = 0 := by
  constructor
  · refine tendsto_nhds_unique hap (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT hε] with e he
    exact ((hs.2 e he).2).symm
  · refine tendsto_nhds_unique ham (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT hε] with e he
    exact ((hs.2 e he).1).symm
lemma abs_int_le {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
    {g : α → ℝ} (C : ℝ) (hC : ∀ w, |g w| ≤ C) : |∫ w, g w ∂ν| ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := ν) (f := g) (C := C)
    (Eventually.of_forall fun w => by simpa [Real.norm_eq_abs] using hC w)
  simpa [Real.norm_eq_abs] using this
lemma meas_sec {h : ℝ → 𝒲 → ℝ} (hmeas : Measurable (fun p : ℝ × 𝒲 => h p.1 p.2)) (t : ℝ) :
    Measurable (h t) :=
  hmeas.comp (show Measurable (fun w : 𝒲 => (t, w)) by fun_prop)
lemma bridge_bd {ε : ℝ} (hov : M.Overlap ε) {h : ℝ → 𝒲 → ℝ} {d : ℝ}
    (hd : d ∈ Dnbhd M.dstar ε) (C : ℝ) (hC : ∀ w, |h (d - M.dstar) w| ≤ C)
    (heq : ∀ᵐ u ∂(M.lawU d), M.EY_DU d u = ∫ w, h (d - M.dstar) w ∂(M.lawW_DU d u)) :
    ∀ᵐ u ∂(M.lawU M.dstar), |M.EY_DU d u| ≤ C := by
  filter_upwards [(hov d hd).2.ae_le heq] with u hu
  rw [hu]; exact abs_int_le C hC
lemma bridge_int {ε : ℝ} (hov : M.Overlap ε) (hW : M.PlaceboOutcomeAtCutoff ε)
    {h : ℝ → 𝒲 → ℝ} (hmeas : Measurable (fun p : ℝ × 𝒲 => h p.1 p.2)) {d : ℝ}
    (hd : d ∈ Dnbhd M.dstar ε) (C : ℝ) (hC : ∀ w, |h (d - M.dstar) w| ≤ C)
    (heq : ∀ᵐ u ∂(M.lawU d), M.EY_DU d u = ∫ w, h (d - M.dstar) w ∂(M.lawW_DU d u)) :
    ∫ w, h (d - M.dstar) w ∂(M.lawW_D M.dstar) = ∫ u, M.EY_DU d u ∂(M.lawU M.dstar) := by
  rw [int_lawW_D M M.dstar _ (meas_sec hmeas _) C hC]
  refine integral_congr_ae ?_
  filter_upwards [(hov d hd).2.ae_le heq, hW d hd] with u hu hw
  rw [hu, hw]
noncomputable def kN (d : ℝ) (z : 𝒵) : Kernel 𝒰 (Hy × Hw × Ha) :=
  M.noise.comap (fun u => (d, z, u)) (by fun_prop)
instance kN_markov (d : ℝ) (z : 𝒵) : IsMarkovKernel (kN M d z) := by unfold kN; infer_instance
lemma lawDZ_eq (d : ℝ) (z : 𝒵) : M.lawDZ d z = M.uGivenDZ (d, z) ⊗ₘ kN M d z := by
  rw [Measure.compProd_eq_comp_prod, Model.lawDZ]
  unfold Measure.bind
  congr 2
  funext u
  rw [Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod, kN, Kernel.comap_apply]
lemma meas_Yof_zu (d : ℝ) (z : 𝒵) (u : 𝒰) : Measurable (fun η : Hy × Hw × Ha => M.Yof d z u η) :=
  (meas_Yof M d).comp (show Measurable (fun η : Hy × Hw × Ha => (z, u, η)) by fun_prop)
lemma meas_Wof_zu (d : ℝ) (z : 𝒵) (u : 𝒰) : Measurable (fun η : Hy × Hw × Ha => M.Wof d z u η) :=
  (meas_Wof M d).comp (show Measurable (fun η : Hy × Hw × Ha => (z, u, η)) by fun_prop)
lemma intY_noise {ε : ℝ} {Zε : Set 𝒵} (hZ : M.IsPlaceboSupport ε Zε) (hX : M.Exclusion ε Zε)
    (nYA : ∀ d ∈ Dnbhd M.dstar ε, ∀ z ∈ Zε, ∀ u,
      (M.noise (d, z, u)).map (fun η => (η.1, η.2.2)) =
        (M.lawDU d u).map (fun p => (p.2.1, p.2.2.2)))
    {d : ℝ} (hd : d ∈ Dnbhd M.dstar ε) {z : 𝒵} (hz : z ∈ Zε) (u : 𝒰) :
    ∫ η, M.Yof d z u η ∂(M.noise (d, z, u)) = M.EY_DU d u := by
  obtain ⟨hAr, hAex⟩ := hX.2.2.choose_spec
  set Ar := hX.2.2.choose
  have hc := meas_clip Ar hAr d
  have h1 := meas_Yr_u M 1 d u
  have h0 := meas_Yr_u M 0 d u
  set G : Hy × Ha → ℝ := fun q => clip Ar d q.2 * M.Yr 1 d u q.1 + (1 - clip Ar d q.2) * M.Yr 0 d u q.1
    with hG
  have hGm : Measurable G := by rw [hG]; fun_prop
  have e1 : ∫ η, M.Yof d z u η ∂(M.noise (d, z, u)) = ∫ η, G (η.1, η.2.2) ∂(M.noise (d, z, u)) :=
    integral_congr_ae ((excl_pointwise M hX Ar hAex hd hz u).mono fun η h => h.2)
  have e2 : M.EY_DU d u = ∫ p, G (p.2.1, p.2.2.2) ∂(M.lawDU d u) :=
    integral_congr_ae (ae_Yof_lawDU M hZ hX Ar hAr hAex hd u)
  rw [e1, e2, ← integral_map (μ := M.noise (d, z, u)) (by fun_prop) hGm.aestronglyMeasurable,
    ← integral_map (μ := M.lawDU d u) (by fun_prop) hGm.aestronglyMeasurable, nYA d hd z hz u]
lemma intW_noise {ε : ℝ} {Zε : Set 𝒵} (hZ : M.IsPlaceboSupport ε Zε) (hX : M.Exclusion ε Zε)
    (nW : ∀ d ∈ Dnbhd M.dstar ε, ∀ z ∈ Zε, ∀ u,
      (M.noise (d, z, u)).map (fun η => η.2.1) = (M.lawDU d u).map (fun p => p.2.2.1))
    {d : ℝ} (hd : d ∈ Dnbhd M.dstar ε) {z : 𝒵} (hz : z ∈ Zε) (u : 𝒰)
    (g : 𝒲 → ℝ) (hg : Measurable g) :
    ∫ η, g (M.Wof d z u η) ∂(M.noise (d, z, u)) = ∫ w, g w ∂(M.lawW_DU d u) := by
  obtain ⟨Wr, hWr, hWex⟩ := hX.2.1
  have hWu : Measurable (fun y : Hw => Wr u y) :=
    hWr.comp (show Measurable (fun y : Hw => (u, y)) by fun_prop)
  have key : ∀ z' ∈ Zε, ∀ᵐ η ∂(M.noise (d, z', u)), M.Wof d z' u η = Wr u η.2.1 := by
    intro z' hz'
    filter_upwards [hWex d hd z' hz' u 1 (by simp), hWex d hd z' hz' u 0 (by simp)] with η e1 e0
    unfold Model.Wof
    rcases M.A_binary d z' u η.2.2 with h | h <;> simp [Model.Aof, h, e1, e0]
  have e1 : ∫ η, g (M.Wof d z u η) ∂(M.noise (d, z, u)) = ∫ η, g (Wr u η.2.1) ∂(M.noise (d, z, u)) :=
    integral_congr_ae ((key z hz).mono fun η h => by simp only [h])
  have e2 : ∫ w, g w ∂(M.lawW_DU d u) = ∫ p, g (Wr u p.2.2.1) ∂(M.lawDU d u) := by
    unfold Model.lawW_DU
    rw [integral_map (meas_Wof_u M d u).aemeasurable hg.aestronglyMeasurable]
    refine integral_congr_ae (ae_lawDU M hZ hd u ?_ fun z' hz' => ?_)
    · exact measurableSet_eq_fun (hg.comp (meas_Wof_u M d u)) (hg.comp (hWu.comp (by fun_prop)))
    · filter_upwards [key z' hz'] with η h
      simp only [h]
  rw [e1, e2]
  have m1 := integral_map (μ := M.noise (d, z, u)) (φ := fun η : Hy × Hw × Ha => η.2.1)
    (f := fun y => g (Wr u y)) (by fun_prop) (hg.comp hWu).aestronglyMeasurable
  have m2 := integral_map (μ := M.lawDU d u) (φ := fun p : 𝒵 × (Hy × Hw × Ha) => p.2.2.1)
    (f := fun y => g (Wr u y)) (by fun_prop) (hg.comp hWu).aestronglyMeasurable
  rw [← m1, ← m2, nW d hd z hz u]
lemma obs_to_struct {ε : ℝ} {Zε : Set 𝒵} (hZ : M.IsPlaceboSupport ε Zε) (hX : M.Exclusion ε Zε)
    (nYA : ∀ d ∈ Dnbhd M.dstar ε, ∀ z ∈ Zε, ∀ u,
      (M.noise (d, z, u)).map (fun η => (η.1, η.2.2)) =
        (M.lawDU d u).map (fun p => (p.2.1, p.2.2.2)))
    (nW : ∀ d ∈ Dnbhd M.dstar ε, ∀ z ∈ Zε, ∀ u,
      (M.noise (d, z, u)).map (fun η => η.2.1) = (M.lawDU d u).map (fun p => p.2.2.1))
    (h6 : M.Assumption6 ε Zε) (hobs : M.ObsIntegrable ε Zε)
    {d : ℝ} (hd : d ∈ Dnbhd M.dstar ε) (g : 𝒲 → ℝ) (hg : Measurable g) (C : ℝ)
    (hC : ∀ w, |g w| ≤ C)
    (heq : ∀ z ∈ Zε, M.EY_DZ d z = ∫ w, g w ∂(M.lawW_DZ d z)) :
    ∀ᵐ u ∂(M.lawU d), M.EY_DU d u = ∫ w, g w ∂(M.lawW_DU d u) := by
  set f : 𝒰 → ℝ := fun u => M.EY_DU d u - ∫ w, g w ∂(M.lawW_DU d u) with hf
  have hfm : Measurable f := (meas_EY_DU M d).sub (meas_intW M d g hg)
  have hW2 : ∀ z ∈ Zε, ∫ w, g w ∂(M.lawW_DZ d z) =
      ∫ u, (∫ w, g w ∂(M.lawW_DU d u)) ∂(M.uGivenDZ (d, z)) := by
    intro z hz
    unfold Model.lawW_DZ
    have hWm : Measurable (fun p : 𝒰 × (Hy × Hw × Ha) => M.Wof d z p.1 p.2) :=
      (meas_Wof M d).comp (show Measurable (fun p : 𝒰 × (Hy × Hw × Ha) => (z, p.1, p.2)) by fun_prop)
    rw [integral_map hWm.aemeasurable hg.aestronglyMeasurable, lawDZ_eq,
      Measure.integral_compProd]
    · refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      simp only [kN, Kernel.comap_apply]
      exact intW_noise M hZ hX nW hd hz u g hg
    · exact Integrable.of_bound (C := C) (hg.comp hWm).aestronglyMeasurable
        (Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using hC _)
  have hY2 : ∀ z ∈ Zε, Integrable (fun u => M.EY_DU d u) (M.uGivenDZ (d, z)) ∧
      M.EY_DZ d z = ∫ u, M.EY_DU d u ∂(M.uGivenDZ (d, z)) := by
    intro z hz
    have hI := hobs d hd z hz
    rw [lawDZ_eq] at hI
    have hrw : ∀ u, ∫ η, M.Yof d z u η ∂(kN M d z u) = M.EY_DU d u := fun u => by
      simp only [kN, Kernel.comap_apply]; exact intY_noise M hZ hX nYA hd hz u
    constructor
    · have h2 := ((Measure.integrable_compProd_iff hI.aestronglyMeasurable).1 hI).2
      refine Integrable.mono h2 (meas_EY_DU M d).aestronglyMeasurable
        (Eventually.of_forall fun u => ?_)
      rw [← hrw u]
      refine (norm_integral_le_integral_norm _).trans ?_
      exact le_of_eq (by rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)])
    · unfold Model.EY_DZ
      rw [lawDZ_eq, Measure.integral_compProd hI]
      exact integral_congr_ae (Eventually.of_forall fun u => hrw u)
  have hzero := h6 d hd f hfm (fun z hz => by
    obtain ⟨hI, hE⟩ := hY2 z hz
    have hIg : Integrable (fun u => ∫ w, g w ∂(M.lawW_DU d u)) (M.uGivenDZ (d, z)) :=
      Integrable.of_bound (C := C) (meas_intW M d g hg).aestronglyMeasurable
        (Eventually.of_forall fun u => by simpa [Real.norm_eq_abs] using abs_int_le C hC)
    refine ⟨hI.sub hIg, ?_⟩
    rw [hf, integral_sub hI hIg, ← hE, ← hW2 z hz, heq z hz, sub_self])
  filter_upwards [hzero] with u hu
  have : f u = 0 := hu
  rw [hf] at this
  linarith
lemma nYA_of_A2 {ε : ℝ} {Zε : Set 𝒵} (h2 : M.Assumption2 ε Zε) :
    ∀ d ∈ Dnbhd M.dstar ε, ∀ z ∈ Zε, ∀ u,
      (M.noise (d, z, u)).map (fun η => (η.1, η.2.2)) =
        (M.lawDU d u).map (fun p => (p.2.1, p.2.2.2)) := h2.1
lemma nW_of_A2 {ε : ℝ} {Zε : Set 𝒵} (hZ : M.IsPlaceboSupport ε Zε) (h2 : M.Assumption2 ε Zε) :
    ∀ d ∈ Dnbhd M.dstar ε, ∀ z ∈ Zε, ∀ u,
      (M.noise (d, z, u)).map (fun η => η.2.1) = (M.lawDU d u).map (fun p => p.2.2.1) := by
  obtain ⟨ν, hν⟩ := h2.2.1
  intro d hd z hz u
  rw [hν d hd z hz u]
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs, ← kDU_apply, kDU,
    Kernel.compProd_apply ((show Measurable (fun p : 𝒵 × (Hy × Hw × Ha) => p.2.2.1) by fun_prop) hs)]
  simp only [Kernel.comap_apply]
  have hz' : ∀ᵐ z' ∂(M.zGivenDU (d, u)), z' ∈ Zε := by rw [ae_iff]; exact hZ.2 d hd u
  have : ∀ᵐ z' ∂(M.zGivenDU (d, u)),
      (M.noise (d, z', u)) (Prod.mk z' ⁻¹' ((fun p : 𝒵 × (Hy × Hw × Ha) => p.2.2.1) ⁻¹' s)) = ν u s := by
    filter_upwards [hz'] with z' hz'
    rw [← hν d hd z' hz' u, Measure.map_apply (by fun_prop) hs]
    rfl
  rw [lintegral_congr_ae this, lintegral_const, measure_univ, mul_one]
lemma nYA_of_B1 {ε : ℝ} {Zε : Set 𝒵} (hB : M.AssumptionB1 ε Zε) :
    ∀ d ∈ Dnbhd M.dstar ε, ∀ z ∈ Zε, ∀ u,
      (M.noise (d, z, u)).map (fun η => (η.1, η.2.2)) =
        (M.lawDU d u).map (fun p => (p.2.1, p.2.2.2)) := by
  intro d hd z hz u
  rw [hB.1 d hd z hz u, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl
lemma nW_of_B1 {ε : ℝ} {Zε : Set 𝒵} (hB : M.AssumptionB1 ε Zε) :
    ∀ d ∈ Dnbhd M.dstar ε, ∀ z ∈ Zε, ∀ u,
      (M.noise (d, z, u)).map (fun η => η.2.1) = (M.lawDU d u).map (fun p => p.2.2.1) := by
  intro d hd z hz u
  rw [hB.1 d hd z hz u, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl
end PDDT1
namespace PDDT1
open PlaceboDiscontinuity
variable {𝒵 𝒰 𝒲 Hy Hw Ha : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒰]
    [MeasurableSpace 𝒲] [MeasurableSpace Hy] [MeasurableSpace Hw] [MeasurableSpace Ha]
    (M : Model 𝒵 𝒰 𝒲 Hy Hw Ha)
lemma bridgeP_facts {ε : ℝ} (hov : M.Overlap ε) (hW : M.PlaceboOutcomeAtCutoff ε)
    {h : ℝ → 𝒲 → ℝ} (hb : M.IsBridgePlus ε h) :
    ∃ C : ℝ, ∀ e ∈ Ioo (0 : ℝ) ε,
      (∀ᵐ u ∂(M.lawU M.dstar), |M.EY_DU (M.dstar + e) u| ≤ C) ∧
      ∫ w, h e w ∂(M.lawW_D M.dstar) = ∫ u, M.EY_DU (M.dstar + e) u ∂(M.lawU M.dstar) := by
  obtain ⟨hm, ⟨C, hC⟩, he⟩ := hb
  refine ⟨C, fun e hei => ?_⟩
  have hd : M.dstar + e ∈ Dnbhd M.dstar ε := Or.inr (plus_mem hei)
  have hC' : ∀ w, |h (M.dstar + e - M.dstar) w| ≤ C := fun w => by
    rw [add_sub_cancel_left]; exact hC e hei w
  refine ⟨bridge_bd M hov hd C hC' (he _ (plus_mem hei)), ?_⟩
  have := bridge_int M hov hW hm hd C hC' (he _ (plus_mem hei))
  rwa [add_sub_cancel_left] at this
lemma bridgeM_facts {ε : ℝ} (hov : M.Overlap ε) (hW : M.PlaceboOutcomeAtCutoff ε)
    {h : ℝ → 𝒲 → ℝ} (hb : M.IsBridgeMinus ε h) :
    ∃ C : ℝ, ∀ e ∈ Ioo (0 : ℝ) ε,
      (∀ᵐ u ∂(M.lawU M.dstar), |M.EY_DU (M.dstar - e) u| ≤ C) ∧
      ∫ w, h (-e) w ∂(M.lawW_D M.dstar) = ∫ u, M.EY_DU (M.dstar - e) u ∂(M.lawU M.dstar) := by
  obtain ⟨hm, ⟨C, hC⟩, he⟩ := hb
  refine ⟨C, fun e hei => ?_⟩
  have hd : M.dstar - e ∈ Dnbhd M.dstar ε := Or.inl (minus_mem hei)
  have hC' : ∀ w, |h (M.dstar - e - M.dstar) w| ≤ C := fun w => by
    rw [sub_sub_cancel_left]; exact hC (-e) ⟨by linarith [hei.2], by linarith [hei.1]⟩ w
  refine ⟨bridge_bd M hov hd C hC' (he _ (minus_mem hei)), ?_⟩
  have := bridge_int M hov hW hm hd C hC' (he _ (minus_mem hei))
  rwa [sub_sub_cancel_left] at this
lemma obsP_struct {ε : ℝ} {Zε : Set 𝒵} (hZ : M.IsPlaceboSupport ε Zε) (hX : M.Exclusion ε Zε)
    (nYA : ∀ d ∈ Dnbhd M.dstar ε, ∀ z ∈ Zε, ∀ u,
      (M.noise (d, z, u)).map (fun η => (η.1, η.2.2)) =
        (M.lawDU d u).map (fun p => (p.2.1, p.2.2.2)))
    (nW : ∀ d ∈ Dnbhd M.dstar ε, ∀ z ∈ Zε, ∀ u,
      (M.noise (d, z, u)).map (fun η => η.2.1) = (M.lawDU d u).map (fun p => p.2.2.1))
    (h6 : M.Assumption6 ε Zε) (hobs : M.ObsIntegrable ε Zε) {h : ℝ → 𝒲 → ℝ}
    (hb : M.IsObsBridgePlus ε Zε h) : M.IsBridgePlus ε h := by
  obtain ⟨hm, ⟨C, hC⟩, he⟩ := hb
  refine ⟨hm, ⟨C, hC⟩, fun d hd => ?_⟩
  have hd' : d ∈ Dnbhd M.dstar ε := Or.inr hd
  have ht : d - M.dstar ∈ Ioo (0 : ℝ) ε := by
    unfold Dplus at hd; constructor <;> linarith [hd.1, hd.2]
  exact obs_to_struct M hZ hX nYA nW h6 hobs hd' _ (meas_sec hm _) C (hC _ ht) (he d hd)
lemma obsM_struct {ε : ℝ} {Zε : Set 𝒵} (hZ : M.IsPlaceboSupport ε Zε) (hX : M.Exclusion ε Zε)
    (nYA : ∀ d ∈ Dnbhd M.dstar ε, ∀ z ∈ Zε, ∀ u,
      (M.noise (d, z, u)).map (fun η => (η.1, η.2.2)) =
        (M.lawDU d u).map (fun p => (p.2.1, p.2.2.2)))
    (nW : ∀ d ∈ Dnbhd M.dstar ε, ∀ z ∈ Zε, ∀ u,
      (M.noise (d, z, u)).map (fun η => η.2.1) = (M.lawDU d u).map (fun p => p.2.2.1))
    (h6 : M.Assumption6 ε Zε) (hobs : M.ObsIntegrable ε Zε) {h : ℝ → 𝒲 → ℝ}
    (hb : M.IsObsBridgeMinus ε Zε h) : M.IsBridgeMinus ε h := by
  obtain ⟨hm, ⟨C, hC⟩, he⟩ := hb
  refine ⟨hm, ⟨C, hC⟩, fun d hd => ?_⟩
  have hd' : d ∈ Dnbhd M.dstar ε := Or.inl hd
  have ht : d - M.dstar ∈ Ioo (-ε) 0 := by
    unfold Dminus at hd; constructor <;> linarith [hd.1, hd.2]
  exact obs_to_struct M hZ hX nYA nW h6 hobs hd' _ (meas_sec hm _) C (hC _ ht) (he d hd)
end PDDT1
namespace PDDT1
open PlaceboDiscontinuity
variable {𝒵 𝒰 𝒲 Hy Hw Ha : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒰]
    [MeasurableSpace 𝒲] [MeasurableSpace Hy] [MeasurableSpace Hw] [MeasurableSpace Ha]
    (M : Model 𝒵 𝒰 𝒲 Hy Hw Ha)
lemma compProd_map_eq {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) [IsProbabilityMeasure μ] (κ : Kernel α β) [IsMarkovKernel κ]
    (f : α → β → γ) (hf : Measurable (fun p : α × β => f p.1 p.2)) :
    (μ ⊗ₘ κ).map (fun p => f p.1 p.2) = μ.bind (fun a => (κ a).map (f a)) := by
  rw [Measure.compProd_eq_comp_prod]
  rw [map_bind' (Kernel.measurable _).aemeasurable hf]
  congr 1
  funext a
  rw [Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
    Measure.map_map hf (by fun_prop)]
  rfl
lemma lawDU_map_const {ε : ℝ} {Zε : Set 𝒵} (hZ : M.IsPlaceboSupport ε Zε) {d : ℝ}
    (hd : d ∈ Dnbhd M.dstar ε) (u : 𝒰) {β : Type*} [MeasurableSpace β]
    (F : 𝒵 → (Hy × Hw × Ha) → β) (hF : Measurable (fun p : 𝒵 × (Hy × Hw × Ha) => F p.1 p.2))
    (ρ : Measure β) (h : ∀ z ∈ Zε, (M.noise (d, z, u)).map (F z) = ρ) :
    (M.lawDU d u).map (fun p => F p.1 p.2) = ρ := by
  ext s hs
  rw [Measure.map_apply hF hs, ← kDU_apply, kDU, Kernel.compProd_apply (hF hs)]
  simp only [Kernel.comap_apply]
  have hz' : ∀ᵐ z' ∂(M.zGivenDU (d, u)), z' ∈ Zε := by rw [ae_iff]; exact hZ.2 d hd u
  have : ∀ᵐ z' ∂(M.zGivenDU (d, u)),
      (M.noise (d, z', u)) (Prod.mk z' ⁻¹' ((fun p : 𝒵 × (Hy × Hw × Ha) => F p.1 p.2) ⁻¹' s))
        = ρ s := by
    filter_upwards [hz'] with z' hz'
    have hm : Measurable (F z') := hF.comp measurable_prodMk_left
    rw [← h z' hz', Measure.map_apply hm hs]
    rfl
  rw [lintegral_congr_ae this, lintegral_const, measure_univ, mul_one]
lemma EY_DZ_eq {ε : ℝ} {Zε : Set 𝒵} (hobs : M.ObsIntegrable ε Zε) {d : ℝ}
    (hd : d ∈ Dnbhd M.dstar ε) {z : 𝒵} (hz : z ∈ Zε)
    (hYn : ∀ u, ∫ η, M.Yof d z u η ∂(M.noise (d, z, u)) = M.EY_DU d u) :
    Integrable (fun u => M.EY_DU d u) (M.uGivenDZ (d, z)) ∧
      M.EY_DZ d z = ∫ u, M.EY_DU d u ∂(M.uGivenDZ (d, z)) := by
  have hI := hobs d hd z hz
  rw [lawDZ_eq] at hI
  have hrw : ∀ u, ∫ η, M.Yof d z u η ∂(kN M d z u) = M.EY_DU d u := fun u => by
    simp only [kN, Kernel.comap_apply]; exact hYn u
  constructor
  · have h2 := ((Measure.integrable_compProd_iff hI.aestronglyMeasurable).1 hI).2
    refine Integrable.mono h2 (meas_EY_DU M d).aestronglyMeasurable
      (Eventually.of_forall fun u => ?_)
    rw [← hrw u]
    refine (norm_integral_le_integral_norm _).trans ?_
    exact le_of_eq (by rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)])
  · unfold Model.EY_DZ
    rw [lawDZ_eq, Measure.integral_compProd hI]
    exact integral_congr_ae (Eventually.of_forall fun u => hrw u)
lemma intW_DZ_eq {d : ℝ} {z : 𝒵} (g : 𝒲 → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ w, |g w| ≤ C)
    (hWn : ∀ u, ∫ η, g (M.Wof d z u η) ∂(M.noise (d, z, u)) = ∫ w, g w ∂(M.lawW_DU d u)) :
    ∫ w, g w ∂(M.lawW_DZ d z) = ∫ u, (∫ w, g w ∂(M.lawW_DU d u)) ∂(M.uGivenDZ (d, z)) := by
  unfold Model.lawW_DZ
  have hWm : Measurable (fun p : 𝒰 × (Hy × Hw × Ha) => M.Wof d z p.1 p.2) :=
    (meas_Wof M d).comp (show Measurable (fun p : 𝒰 × (Hy × Hw × Ha) => (z, p.1, p.2)) by fun_prop)
  rw [integral_map hWm.aemeasurable hg.aestronglyMeasurable, lawDZ_eq,
    Measure.integral_compProd]
  · refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [kN, Kernel.comap_apply]
    exact hWn u
  · exact Integrable.of_bound (C := C) (hg.comp hWm).aestronglyMeasurable
      (Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using hC _)
lemma obs_to_struct' {ε : ℝ} {Zε : Set 𝒵} (h6 : M.Assumption6 ε Zε) (hobs : M.ObsIntegrable ε Zε)
    {d : ℝ} (hd : d ∈ Dnbhd M.dstar ε) (g : 𝒲 → ℝ) (hg : Measurable g) (C : ℝ)
    (hC : ∀ w, |g w| ≤ C)
    (hYn : ∀ z ∈ Zε, ∀ u, ∫ η, M.Yof d z u η ∂(M.noise (d, z, u)) = M.EY_DU d u)
    (hWn : ∀ z ∈ Zε, ∀ u, ∫ η, g (M.Wof d z u η) ∂(M.noise (d, z, u)) = ∫ w, g w ∂(M.lawW_DU d u))
    (heq : ∀ z ∈ Zε, M.EY_DZ d z = ∫ w, g w ∂(M.lawW_DZ d z)) :
    ∀ᵐ u ∂(M.lawU d), M.EY_DU d u = ∫ w, g w ∂(M.lawW_DU d u) := by
  set f : 𝒰 → ℝ := fun u => M.EY_DU d u - ∫ w, g w ∂(M.lawW_DU d u) with hf
  have hfm : Measurable f := (meas_EY_DU M d).sub (meas_intW M d g hg)
  have hzero := h6 d hd f hfm (fun z hz => by
    obtain ⟨hI, hE⟩ := EY_DZ_eq M hobs hd hz (hYn z hz)
    have hIg : Integrable (fun u => ∫ w, g w ∂(M.lawW_DU d u)) (M.uGivenDZ (d, z)) :=
      Integrable.of_bound (C := C) (meas_intW M d g hg).aestronglyMeasurable
        (Eventually.of_forall fun u => by simpa [Real.norm_eq_abs] using abs_int_le C hC)
    refine ⟨hI.sub hIg, ?_⟩
    rw [hf, integral_sub hI hIg, ← hE, ← intW_DZ_eq M g hg C hC (hWn z hz), heq z hz, sub_self])
  filter_upwards [hzero] with u hu
  have : f u = 0 := hu
  rw [hf] at this
  linarith
lemma hYn_of_YIndepZ {ε : ℝ} {Zε : Set 𝒵} (h1a : M.YIndepZ ε Zε) {d : ℝ}
    (hd : d ∈ Dnbhd M.dstar ε) {z : 𝒵} (hz : z ∈ Zε) (u : 𝒰) :
    ∫ η, M.Yof d z u η ∂(M.noise (d, z, u)) = M.EY_DU d u := by
  have e1 : ∫ η, M.Yof d z u η ∂(M.noise (d, z, u)) = ∫ y, y ∂(M.lawY_DZU d z u) := by
    unfold Model.lawY_DZU
    exact (integral_map (meas_Yof_zu M d z u).aemeasurable (f := fun y : ℝ => y)
      aestronglyMeasurable_id).symm
  have e2 : M.EY_DU d u = ∫ y, y ∂(M.lawY_DU d u) := by
    unfold Model.lawY_DU Model.EY_DU
    exact (integral_map (meas_Yof_u M d u).aemeasurable (f := fun y : ℝ => y)
      aestronglyMeasurable_id).symm
  rw [e1, e2, h1a d hd z hz u]
lemma hWn_of_WIndepDZ {ε : ℝ} {Zε : Set 𝒵} (hZ : M.IsPlaceboSupport ε Zε)
    (h1b : M.WIndepDZ ε Zε) {d : ℝ} (hd : d ∈ Dnbhd M.dstar ε) {z : 𝒵} (hz : z ∈ Zε) (u : 𝒰)
    (g : 𝒲 → ℝ) (hg : Measurable g) :
    ∫ η, g (M.Wof d z u η) ∂(M.noise (d, z, u)) = ∫ w, g w ∂(M.lawW_DU d u) := by
  obtain ⟨ν, hν⟩ := h1b
  have hDU : M.lawW_DU d u = ν u := by
    unfold Model.lawW_DU
    refine lawDU_map_const M hZ hd u (fun z' η => M.Wof d z' u η) (meas_Wof_u M d u) (ν u)
      (fun z' hz' => ?_)
    rw [← hν d hd z' hz' u]; rfl
  rw [hDU, ← hν d hd z hz u]
  unfold Model.lawW_DZU
  rw [integral_map (meas_Wof_zu M d z u).aemeasurable hg.aestronglyMeasurable]
lemma lawW_DU_eq_of_WIndepDZ {ε : ℝ} {Zε : Set 𝒵} (hZ : M.IsPlaceboSupport ε Zε)
    {ν : 𝒰 → Measure 𝒲} (hν : ∀ d ∈ Dnbhd M.dstar ε, ∀ z ∈ Zε, ∀ u, M.lawW_DZU d z u = ν u)
    {d : ℝ} (hd : d ∈ Dnbhd M.dstar ε) (u : 𝒰) : M.lawW_DU d u = ν u := by
  unfold Model.lawW_DU
  refine lawDU_map_const M hZ hd u (fun z' η => M.Wof d z' u η) (meas_Wof_u M d u) (ν u)
    (fun z' hz' => ?_)
  rw [← hν d hd z' hz' u]; rfl
end PDDT1
namespace PDDT1
open PlaceboDiscontinuity
variable {𝒵 𝒰 𝒲 Hy Hw Ha : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒰]
    [MeasurableSpace 𝒲] [MeasurableSpace Hy] [MeasurableSpace Hw] [MeasurableSpace Ha]
    (M : Model 𝒵 𝒰 𝒲 Hy Hw Ha)
lemma yIndep {ε : ℝ} {Zε : Set 𝒵} (hZ : M.IsPlaceboSupport ε Zε) (hX : M.Exclusion ε Zε)
    (nYA : ∀ d ∈ Dnbhd M.dstar ε, ∀ z ∈ Zε, ∀ u,
      (M.noise (d, z, u)).map (fun η => (η.1, η.2.2)) =
        (M.lawDU d u).map (fun p => (p.2.1, p.2.2.2))) : M.YIndepZ ε Zε := by
  intro d hd z hz u
  obtain ⟨hAr, hAex⟩ := hX.2.2.choose_spec
  set Ar := hX.2.2.choose
  have hc := meas_clip Ar hAr d
  have h1 := meas_Yr_u M 1 d u
  have h0 := meas_Yr_u M 0 d u
  set G : Hy × Ha → ℝ := fun q => clip Ar d q.2 * M.Yr 1 d u q.1 + (1 - clip Ar d q.2) * M.Yr 0 d u q.1
    with hG
  have hGm : Measurable G := by rw [hG]; fun_prop
  unfold Model.lawY_DZU Model.lawY_DU
  rw [Measure.map_congr ((excl_pointwise M hX Ar hAex hd hz u).mono fun η h => h.2),
    Measure.map_congr (ae_Yof_lawDU M hZ hX Ar hAr hAex hd u)]
  change (M.noise (d, z, u)).map (G ∘ fun η => (η.1, η.2.2)) =
    (M.lawDU d u).map (G ∘ fun p => (p.2.1, p.2.2.2))
  rw [← Measure.map_map hGm (by fun_prop), ← Measure.map_map hGm (by fun_prop), nYA d hd z hz u]
lemma aIndep {ε : ℝ} {Zε : Set 𝒵} (hZ : M.IsPlaceboSupport ε Zε) (hX : M.Exclusion ε Zε)
    (h3 : M.Assumption3 ε) : M.AIndepU ε := by
  intro d hd u
  obtain ⟨hAr, hAex⟩ := hX.2.2.choose_spec
  set Ar := hX.2.2.choose
  have hc := meas_clip Ar hAr d
  have eDU : M.lawA_DU d u = ((M.lawDU d u).map (fun p => p.2.2.2)).map (clip Ar d) := by
    unfold Model.lawA_DU
    rw [Measure.map_map hc (by fun_prop)]
    refine Measure.map_congr (ae_lawDU M hZ hd u ?_ fun z hz => ?_)
    · exact measurableSet_eq_fun (meas_Aof_u M d u) (hc.comp (by fun_prop))
    · filter_upwards [excl_pointwise M hX Ar hAex hd hz u] with η h using h.1
  have eD : M.lawA_D d = ((M.lawD d).map (fun p => p.2.2.2.2)).map (clip Ar d) := by
    unfold Model.lawA_D
    rw [Measure.map_map hc (by fun_prop)]
    refine Measure.map_congr (ae_lawD M hZ hd ?_ fun u z hz => ?_)
    · exact measurableSet_eq_fun ((meas_Aof M d).comp
        (show Measurable (fun p : 𝒰 × 𝒵 × (Hy × Hw × Ha) => (p.2.1, p.1, p.2.2)) by fun_prop))
        ((hc).comp (by fun_prop))
    · filter_upwards [excl_pointwise M hX Ar hAex hd hz u] with η h using h.1
  have eM : (M.lawDU d u).map (fun p => p.2.2.2) = (M.lawD d).map (fun p => p.2.2.2.2) := by
    have hh := congrArg (Measure.map Prod.snd) (h3 d hd u)
    rw [Measure.map_map measurable_snd (by fun_prop), Measure.map_snd_prod] at hh
    have : IsProbabilityMeasure ((M.lawDU d u).map (fun p : 𝒵 × (Hy × Hw × Ha) => p.2.1)) :=
      Measure.isProbabilityMeasure_map (by fun_prop)
    calc (M.lawDU d u).map (fun p => p.2.2.2)
        = (M.lawDU d u).map (Prod.snd ∘ fun p : 𝒵 × (Hy × Hw × Ha) => (p.2.1, p.2.2.2)) := rfl
      _ = _ := by rw [hh]; simp
  rw [eDU, eD, eM]
lemma wlaw {ε : ℝ} {Zε : Set 𝒵} (hX : M.Exclusion ε Zε) {d : ℝ} (hd : d ∈ Dnbhd M.dstar ε)
    {z : 𝒵} (hz : z ∈ Zε) (u : 𝒰) :
    M.lawW_DZU d z u = ((M.noise (d, z, u)).map (fun η => η.2.1)).map (hX.2.1.choose u) := by
  obtain ⟨hWr, hWex⟩ := hX.2.1.choose_spec
  set Wr := hX.2.1.choose
  have hWu : Measurable (fun y : Hw => Wr u y) :=
    hWr.comp (show Measurable (fun y : Hw => (u, y)) by fun_prop)
  have key : ∀ᵐ η ∂(M.noise (d, z, u)), M.Wof d z u η = Wr u η.2.1 := by
    filter_upwards [hWex d hd z hz u 1 (by simp), hWex d hd z hz u 0 (by simp)] with η e1 e0
    unfold Model.Wof
    rcases M.A_binary d z u η.2.2 with h | h <;> simp [Model.Aof, h, e1, e0]
  unfold Model.lawW_DZU
  rw [Measure.map_congr key, Measure.map_map hWu (by fun_prop)]
  rfl
lemma wIndepZ {ε : ℝ} {Zε : Set 𝒵} (hZ : M.IsPlaceboSupport ε Zε) (hX : M.Exclusion ε Zε)
    (nW : ∀ d ∈ Dnbhd M.dstar ε, ∀ z ∈ Zε, ∀ u,
      (M.noise (d, z, u)).map (fun η => η.2.1) = (M.lawDU d u).map (fun p => p.2.2.1)) :
    M.WIndepZ ε Zε := by
  intro d hd z hz u
  have hρ : ∀ z' ∈ Zε, M.lawW_DZU d z' u =
      ((M.lawDU d u).map (fun p => p.2.2.1)).map (hX.2.1.choose u) := fun z' hz' => by
    rw [wlaw M hX hd hz' u, nW d hd z' hz' u]
  rw [hρ z hz]
  symm
  unfold Model.lawW_DU
  exact lawDU_map_const M hZ hd u (fun z' η => M.Wof d z' u η) (meas_Wof_u M d u) _
    (fun z' hz' => hρ z' hz')
lemma wIndepDZ {ε : ℝ} {Zε : Set 𝒵} (h2 : M.Assumption2 ε Zε) : M.WIndepDZ ε Zε := by
  obtain ⟨ν, hν⟩ := h2.2.1
  refine ⟨fun u => (ν u).map (h2.2.2.2.2.1.choose u), fun d hd z hz u => ?_⟩
  rw [wlaw M h2.2.2.2 hd hz u, hν d hd z hz u]
end PDDT1
open PlaceboDiscontinuity PDDT1
theorem solution {𝒵 𝒰 𝒲 Hy Hw Ha : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒰]
    [MeasurableSpace 𝒲] [MeasurableSpace Hy] [MeasurableSpace Hw] [MeasurableSpace Ha]
    (M : Model 𝒵 𝒰 𝒲 Hy Hw Ha) (ε : ℝ) (hε : 0 < ε)
    (Zε : Set 𝒵) (hZ : M.IsPlaceboSupport ε Zε) (hB1 : M.AssumptionB1 ε Zε) :
    (M.YIndepZ ε Zε ∧ M.WIndepZ ε Zε) ∧ (M.Assumption3 ε → M.AIndepU ε) :=
  ⟨⟨yIndep M hZ hB1.2.2 (nYA_of_B1 M hB1), wIndepZ M hZ hB1.2.2 (nW_of_B1 M hB1)⟩,
    fun h3 => aIndep M hZ hB1.2.2 h3⟩
