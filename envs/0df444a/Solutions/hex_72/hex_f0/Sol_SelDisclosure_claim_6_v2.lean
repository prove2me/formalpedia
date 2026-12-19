-- Prove2me | solution 1 for SelDisclosure.claim_6_v2
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:46:05.763588+00:00
-- url     : https://prove2.me/submissions/54d912ba-3980-4f81-be0b-a149d75f8ee9

import Mathlib
import Definitions.hex_d2.hex_9a.Def_SelDisclosure_MainTextData
import Definitions.hex_91.hex_83.Def_SelDisclosure_IsImitationEq_v2
open MeasureTheory ProbabilityTheory Filter Topology

open SelDisclosure

noncomputable section

open scoped ENNReal

variable {J : ℕ} {D : Type*} [Fintype D]
    {G : Game J D} {σ : Kernel (ℝ × Fin J) (D → ℝ)} {β : (D → ℝ) → Fin J → ℝ}

private instance finiteTypes (G : Game J D) : IsFiniteMeasure (typeLaw G) := by
  constructor
  rw [typeLaw, Measure.finsetSum_apply]
  apply ENNReal.sum_lt_top.mpr
  intro j _
  have := isFiniteMeasure_withDensity_ofReal (G.g_integrable j).hasFiniteIntegral
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

private instance finiteJoint (G : Game J D) (σ : Kernel (ℝ × Fin J) (D → ℝ))
    [IsMarkovKernel σ] : IsFiniteMeasure (jointLaw G σ) := by
  unfold jointLaw
  infer_instance

private theorem support (G : Game J D) : ∀ᵐ t ∂typeLaw G, t.1 ∈ Set.Ioc (0 : ℝ) 1 := by
  rw [typeLaw, ae_finsetSum_measure_iff]
  intro j _
  apply Measure.ae_smul_measure
  rw [ae_map_iff (by fun_prop) (show MeasurableSet {t : ℝ × Fin J | t.1 ∈ Set.Ioc (0 : ℝ) 1}
    from measurable_fst measurableSet_Ioc)]
  rw [ae_withDensity_iff' (G.g_integrable j).aemeasurable.ennreal_ofReal]
  have hz : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
  filter_upwards [hz] with x hx
  intro hd
  have h : x ∈ Set.Icc (0 : ℝ) 1 := by
    by_contra hn
    exact hd (by rw [G.g_support j x hn]; simp)
  exact ⟨lt_of_le_of_ne h.1 hx.symm, h.2⟩

private theorem upperMeas (G : Game J D) (M : Set (D → ℝ)) : MeasurableSet (upperSet G M) := by
  let S := fun j => {x : ℝ | (x,j) ∈ upperSet G M}
  have hS (j : Fin J) : Set.OrdConnected (S j) := by
    constructor
    rintro a ⟨ha,m,hm,h0,hma⟩ b hb x hx
    refine ⟨⟨ha.1.trans hx.1, hx.2.trans hb.1.2⟩, m, hm, h0, ?_⟩
    exact fun d => (hma d).trans (mul_le_mul_of_nonneg_right hx.1 (G.f_nonneg _ _))
  have e : upperSet G M = ⋃ j, S j ×ˢ ({j} : Set (Fin J)) := by
    ext ⟨x,j⟩
    simp [S]
  rw [e]
  exact MeasurableSet.iUnion fun j => (hS j).measurableSet.prod (measurableSet_singleton _)

private theorem stateInt {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (s : Set X) (k : X → Fin J) (hk : Measurable k) (θ : Fin J → ℝ) :
    ∫ x in s, θ (k x) ∂μ = ∑ j, θ j * (μ (s ∩ {x | k x = j})).toReal := by
  classical
  let f := fun j => {x | k x = j}.indicator (fun _ => θ j)
  have hc (j) : MeasurableSet {x | k x = j} := hk (measurableSet_singleton _)
  have hf : (fun x => θ (k x)) = fun x => ∑ j, f j x := by
    ext x
    rw [Finset.sum_eq_single (k x)]
    · simp [f]
    · intro j _ hj; simp [f, Ne.symm hj]
    · simp
  rw [hf, integral_finsetSum _ (fun j _ => (integrable_const _).indicator (hc j))]
  apply Finset.sum_congr rfl
  intro j _
  unfold f
  rw [setIntegral_indicator (hc j), setIntegral_const, smul_eq_mul, mul_comm]
  rfl

private theorem stateIntegrable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (k : X → Fin J) (hk : Measurable k) (θ : Fin J → ℝ) : Integrable (fun x => θ (k x)) μ := by
  apply Integrable.mono' (integrable_const (∑ j, ‖θ j‖))
  · exact ((measurable_of_finite θ).comp hk).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x =>
      Finset.single_le_sum (f := fun j => ‖θ j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ (k x))

private theorem pMeas (h : IsImitationEq_v2 G σ β) : Measurable (postMean G β) := by
  unfold postMean
  exact Finset.measurable_fun_sum _ (fun j _ => (h.1.2.2.1.1 j).mul measurable_const)

private theorem pInt (h : IsImitationEq_v2 G σ β) {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (k : X → D → ℝ) (hk : Measurable k) (j : Fin J) :
    Integrable (fun x => β (k x) j) μ := by
  apply Integrable.mono' (integrable_const (1 : ℝ)) ((h.1.2.2.1.1 j).comp hk).aestronglyMeasurable
  refine Filter.Eventually.of_forall fun x => ?_
  obtain ⟨hn,hs⟩ := h.1.2.1 (k x)
  change ‖β (k x) j‖ ≤ 1
  rw [Real.norm_of_nonneg (hn _), ← hs]
  exact Finset.single_le_sum (fun i _ => hn i) (Finset.mem_univ _)

private theorem balance (h : IsImitationEq_v2 G σ β) (A : Set (D → ℝ)) (hA : MeasurableSet A) :
    ∫ p in Prod.snd ⁻¹' A, (G.θ p.1.2 - postMean G β p.2) ∂jointLaw G σ = 0 := by
  have := h.1.1
  have hf := stateIntegrable (jointLaw G σ) (fun p => p.1.2) (by fun_prop) G.θ
  have hp : Integrable (fun p => postMean G β p.2) (jointLaw G σ) :=
    integrable_finsetSum _ fun j _ => (pInt h _ _ measurable_snd j).mul_const _
  rw [integral_sub hf.integrableOn hp.integrableOn, sub_eq_zero,
    stateInt (jointLaw G σ) _ (fun p => p.1.2) (by fun_prop),
    ← setIntegral_map hA (pMeas h).aestronglyMeasurable measurable_snd.aemeasurable]
  change _ = ∫ m in A, (∑ j, β m j * G.θ j) ∂msgLaw G σ
  have : IsFiniteMeasure (msgLaw G σ) := by unfold msgLaw; infer_instance
  rw [integral_finsetSum _ (f := fun j m => β m j * G.θ j)
    (fun j _ => (pInt h _ _ measurable_id j).mul_const _)]
  apply Finset.sum_congr rfl
  intro j _
  rw [Set.inter_comm, integral_mul_const, mul_comm (G.θ j),
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun m => (h.1.2.1 m).1 j)
      (h.1.2.2.1.1 j).aestronglyMeasurable]
  exact congrArg (fun x : ℝ≥0∞ => x.toReal * G.θ j) (h.1.2.2.1.2 j A hA)

private theorem massSupp (G : Game J D) (j : Fin J) :
    ∀ᵐ x ∂volume.withDensity (fun x => ENNReal.ofReal (G.g j x)), x ∈ Set.Ioc (0 : ℝ) 1 := by
  rw [ae_withDensity_iff' (G.g_integrable j).aemeasurable.ennreal_ofReal]
  have hz : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
  filter_upwards [hz] with x hx
  intro hd
  have h : x ∈ Set.Icc (0 : ℝ) 1 := by
    by_contra hn
    exact hd (by rw [G.g_support j x hn]; simp)
  exact ⟨lt_of_le_of_ne h.1 hx.symm, h.2⟩

private theorem positiveMean (G : Game J D) (k : Fin J) : 0 < ∫ x, x * G.g k x := by
  have i : Integrable (fun x => x * G.g k x) := by
    apply (G.g_integrable k).mono' (measurable_id.aestronglyMeasurable.mul
      (G.g_integrable k).aestronglyMeasurable)
    refine Eventually.of_forall fun x => ?_
    change ‖x * G.g k x‖ ≤ _
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [Real.norm_of_nonneg (mul_nonneg hx.1 (G.g_nonneg k x))]
      exact mul_le_of_le_one_left (G.g_nonneg _ _) hx.2
    · simp [G.g_support k x hx]
  have hn : 0 ≤ (fun x => x * G.g k x) := by
    intro x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · exact mul_nonneg hx.1 (G.g_nonneg _ _)
    · simp [G.g_support k x hx]
  rw [integral_pos_iff_support_of_nonneg hn i]
  have hpos : 0 < volume (Function.support (G.g k)) :=
    (integral_pos_iff_support_of_nonneg (G.g_nonneg k) (G.g_integrable k)).mp
      (by rw [G.g_total]; norm_num)
  refine lt_of_lt_of_le hpos (measure_mono_ae ?_)
  have hz : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
  filter_upwards [hz] with x hx hg
  exact mul_ne_zero hx hg

private theorem gap (G : Game J D) (hr : Regular G) {b : ℝ} (hb : 0 < b) :
    ∃ r : ℝ, 0 < r ∧ ∀ i j, i ≠ j → ∃ d, (b+r)*G.f i d < (b-r)*G.f j d := by
  have ev : ∀ᶠ r : ℝ in 𝓝 0, ∀ i j, i ≠ j → ∃ d, (b+r)*G.f i d < (b-r)*G.f j d := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    by_cases h : i = j
    · simp [h]
    have hd : ∃ d, G.f i d < G.f j d := by
      by_contra! hs
      obtain ⟨d,hd⟩ := Function.ne_iff.mp (hr.2.1.ne h)
      have ht := Finset.sum_lt_sum (s := Finset.univ) (fun d _ => hs d)
        ⟨d,Finset.mem_univ _,lt_of_le_of_ne (hs d) (Ne.symm hd)⟩
      rw [G.f_sum,G.f_sum] at ht
      exact lt_irrefl _ ht
    obtain ⟨d,hd⟩ := hd
    have he : ∀ᶠ r : ℝ in 𝓝 0, (b+r)*G.f i d < (b-r)*G.f j d :=
      (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (by simpa using mul_lt_mul_of_pos_left hd hb)
    exact he.mono fun r h' _ => ⟨d,h'⟩
  exact ((ev.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and self_mem_nhdsWithin).exists.imp
    fun _ h => h.symm

private theorem varInt (G : Game J D) (b : ℝ) :
    Integrable (fun t => (t.1-b)^2) (typeLaw G) := by
  apply Integrable.mono' (integrable_const ((1+|b|)^2)) (by fun_prop)
  filter_upwards [support G] with t ht
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  have ht' : |t.1| ≤ 1 := by rw [abs_of_pos ht.1]; exact ht.2
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith)) 2

private theorem varFormula (G : Game J D) (b : ℝ) :
    ∫ t, (t.1-b)^2 ∂typeLaw G = ∑ j, G.prior j * ∫ x, (x-b)^2 * G.g j x := by
  have hi := varInt G b
  rw [typeLaw] at hi ⊢
  rw [integral_finsetSum_measure (integrable_finsetSum_measure.mp hi)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (G.prior_nonneg j),
    integral_map (by fun_prop) (by fun_prop),
    integral_withDensity_eq_integral_toReal_smul₀ (G.g_integrable j).aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by simp [smul_eq_mul, ENNReal.toReal_ofReal (G.g_nonneg _ _), mul_comm]

private def tag (G : Game J D) (z v : ℝ) : Set (D → ℝ) :=
  ⋃ i : Fin J, {m | v ≤ G.θ i ∧ ∀ d, z * G.f i d ≤ m d}

private theorem tagMeas (G : Game J D) (z v : ℝ) : MeasurableSet (tag G z v) := by
  apply MeasurableSet.iUnion
  intro i
  refine MeasurableSet.inter (MeasurableSet.const (v ≤ G.θ i)) ?_
  change MeasurableSet {m : D → ℝ | ∀ d, z * G.f i d ≤ m d}
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun d => measurableSet_le measurable_const (measurable_pi_apply d)

private theorem nearBound {x y v δ c : ℝ} {P : Prop} [Decidable P] (hd : 0 < δ) (hc : 0 ≤ c)
    (h1 : P → v ≤ x) (h2 : ¬ P → v ≤ x → x < y) :
    (if x ≤ v-δ ∧ v ≤ y ∨ v+δ ≤ x ∧ ¬ v ≤ y then δ else 0) ≤
      c + ((if P then x-y else 0) - (if v ≤ y then x-y else 0)) := by
  split_ifs <;> grind

private theorem tagGood (h : IsImitationEq_v2 G σ β) (b r v : ℝ)
    (sep : ∀ i j, i ≠ j → ∃ d, (b+r)*G.f i d < (b-r)*G.f j d)
    (t : ℝ × Fin J) (ht : t.1 ∈ Set.Ioc (0 : ℝ) 1) :
    ∀ᵐ m ∂σ t, postMean G β m = outcomeAt G β (dataset G t) ∧
      (|t.1-b| < r → (m ∈ tag G (b-r) v → v ≤ G.θ t.2) ∧
        (m ∉ tag G (b-r) v → v ≤ G.θ t.2 → G.θ t.2 < postMean G β m)) := by
  have opt : ∀ᵐ m ∂σ t, CanSend (dataset G t) m ∧
      ∀ m', CanSend (dataset G t) m' → postMean G β m' ≤ postMean G β m :=
    h.1.2.2.2 t (Set.Ioc_subset_Icc_self ht)
  have honest : ∀ᵐ m ∂σ t, ¬ G.θ t.2 < outcomeAt G β (dataset G t) → m = dataset G t := by
    by_cases hx : G.θ t.2 < outcomeAt G β (dataset G t)
    · exact Eventually.of_forall fun _ hn => (hn hx).elim
    · rw [(h.2.2 t ht).2 hx]; simp
  filter_upwards [opt,honest] with m hm hh
  have he : outcomeAt G β (dataset G t) = postMean G β m := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨m, hm.1, rfl⟩, ?_⟩
    rintro _ ⟨m',hm',rfl⟩
    exact hm.2 _ hm'
  refine ⟨he.symm, fun hnear => ?_⟩
  obtain ⟨ha,hb⟩ := abs_lt.mp hnear
  constructor
  · intro hx
    obtain ⟨i,hv,hm'⟩ := Set.mem_iUnion.mp hx
    by_cases hi : t.2 = i
    · exact hi.symm ▸ hv
    obtain ⟨d,hd⟩ := sep _ _ hi
    exact (hd.not_ge ((hm' d).trans ((hm.1.2 d).trans
      (mul_le_mul_of_nonneg_right (by linarith) (G.f_nonneg _ _))))).elim
  · intro hn hv
    rw [← he]
    by_contra hx
    apply hn
    rw [hh hx]
    exact Set.mem_iUnion.mpr ⟨t.2,hv,fun d =>
      mul_le_mul_of_nonneg_right (by linarith) (G.f_nonneg _ _)⟩

private def miss (G : Game J D) (β : (D → ℝ) → Fin J → ℝ) (v δ : ℝ) : Set (ℝ × Fin J) :=
  let U := upperSet G {m | v ≤ postMean G β m}
  {t | (G.θ t.2 ≤ v-δ ∧ t ∈ U) ∨ (v+δ ≤ G.θ t.2 ∧ t ∉ U)}

private theorem missMeas (G : Game J D) (β : (D → ℝ) → Fin J → ℝ) (v δ : ℝ) :
    MeasurableSet (miss G β v δ) := by
  have hm : Measurable (fun t : ℝ × Fin J => G.θ t.2) := (measurable_of_finite G.θ).comp measurable_snd
  exact ((measurableSet_le hm measurable_const).inter (upperMeas _ _)).union
    ((measurableSet_le measurable_const hm).inter (upperMeas _ _).compl)

private theorem level (h : IsImitationEq_v2 G σ β) (v : ℝ) (t : ℝ × Fin J)
    (ht : t.1 ∈ Set.Icc (0 : ℝ) 1) : t ∈ upperSet G {m | v ≤ postMean G β m} ↔
      v ≤ outcomeAt G β (dataset G t) := by
  have := h.1.1
  obtain ⟨m,hm,hmax⟩ := (show ∀ᵐ m ∂σ t, CanSend (dataset G t) m ∧
    ∀ m', CanSend (dataset G t) m' → postMean G β m' ≤ postMean G β m from h.1.2.2.2 t ht).exists
  have he : outcomeAt G β (dataset G t) = postMean G β m := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨m,hm,rfl⟩,?_⟩
    rintro _ ⟨n,hn,rfl⟩
    exact hmax _ hn
  rw [he]
  constructor
  · rintro ⟨_,n,hv,hn⟩; exact LE.le.trans hv (hmax _ hn)
  · exact fun hv => ⟨ht,m,hv,hm⟩

private theorem estimate (h : IsImitationEq_v2 G σ β) (b v : ℝ) {δ r L : ℝ} (hd : 0 < δ)
    (hr : 0 < r) (hl : ∀ i, |G.θ i| ≤ L)
    (sep : ∀ i j, i ≠ j → ∃ d, (b+r)*G.f i d < (b-r)*G.f j d) :
    δ * (typeLaw G (miss G β v δ)).toReal ≤
      ((δ+2*L)/r^2) * ∫ t, (t.1-b)^2 ∂typeLaw G := by
  classical
  have := h.1.1
  let μ := jointLaw G σ
  let A := tag G (b-r) v
  let H := {m | v ≤ postMean G β m}
  let U := miss G β v δ
  let R : Set ((ℝ × Fin J) × (D → ℝ)) := Prod.fst ⁻¹' U
  let X := fun p : (ℝ × Fin J) × (D → ℝ) => G.θ p.1.2
  let Y := fun p : (ℝ × Fin J) × (D → ℝ) => postMean G β p.2
  let B := fun W : Set (D → ℝ) => (Prod.snd ⁻¹' W).indicator (fun p => X p - Y p)
  let C := (δ+2*L)/r^2
  let F := fun t : ℝ × Fin J => (t.1-b)^2
  let Q := R.indicator (fun _ => δ)
  have ma := tagMeas G (b-r) v
  have mh : MeasurableSet H := measurableSet_le measurable_const (pMeas h)
  have mu' := missMeas G β v δ
  have mr : MeasurableSet R := measurable_fst mu'
  have mx : Measurable X := (measurable_of_finite G.θ).comp (measurable_snd.comp measurable_fst)
  have my : Measurable Y := (pMeas h).comp measurable_snd
  have mb (W) (hw : MeasurableSet W) : Measurable (B W) := (mx.sub my).indicator (measurable_snd hw)
  have mf : Measurable F := by unfold F; fun_prop
  have ix : Integrable X μ := stateIntegrable μ _ (by fun_prop) _
  have iy : Integrable Y μ := integrable_finsetSum _ fun j _ =>
    (pInt h _ _ measurable_snd j).mul_const _
  have ib (W) (hw : MeasurableSet W) : Integrable (B W) μ := (ix.sub iy).indicator (measurable_snd hw)
  have bi (W) (hw : MeasurableSet W) : ∫ p, B W p ∂μ = 0 :=
    (integral_indicator (measurable_snd hw)).trans (balance h W hw)
  have mm : μ.map Prod.fst = typeLaw G := Measure.fst_compProd _ _
  have iv : Integrable (fun p => F p.1) μ := by
    have hi : Integrable F (μ.map Prod.fst) := by rw [mm]; exact varInt G b
    exact hi.comp_measurable measurable_fst
  have qi : ∫ p, Q p ∂μ = δ * (typeLaw G U).toReal := by
    rw [integral_indicator mr, setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
    have he : μ R = typeLaw G U := (Measure.map_apply measurable_fst mu').symm.trans
      (congrArg (fun ν : Measure (ℝ × Fin J) => ν U) mm)
    rw [he]
  have cmp : Q ≤ᵐ[μ] fun p => C * F p.1 + (B A p - B H p) := by
    apply Measure.ae_compProd_of_ae_ae (measurableSet_le (measurable_const.indicator mr)
      ((measurable_const.mul (mf.comp measurable_fst)).add ((mb A ma).sub (mb H mh))))
    filter_upwards [support G] with t ht
    filter_upwards [tagGood h b r v sep t ht] with m hg
    have he : (t,m) ∈ R ↔ (G.θ t.2 ≤ v-δ ∧ v ≤ postMean G β m) ∨
        (v+δ ≤ G.θ t.2 ∧ ¬v ≤ postMean G β m) := by
      simp only [R, U, miss, Set.mem_preimage, Set.mem_ofPred_eq,
        level h v t (Set.Ioc_subset_Icc_self ht), hg.1]
    have hi := hl t.2
    have hL : 0 ≤ L := (abs_nonneg _).trans hi
    have hc : 0 ≤ C * F t := by unfold C F; positivity
    have ha : (t,m) ∈ Prod.snd ⁻¹' A ↔ m ∈ tag G (b-r) v := Iff.rfl
    have hh : (t,m) ∈ Prod.snd ⁻¹' H ↔ v ≤ postMean G β m := Iff.rfl
    change Q (t,m) ≤ C * F t + (B A (t,m) - B H (t,m))
    simp only [Q, B, X, Y, Set.indicator, he, ha, hh]
    by_cases hn : |t.1-b| < r
    · exact nearBound hd hc (hg.2 hn).1 (hg.2 hn).2
    · have hcost : δ + 2*L ≤ C * F t := by
        have hz := pow_le_pow_left₀ hr.le (le_of_not_gt hn) 2
        rw [sq_abs] at hz
        unfold C F
        exact le_trans (le_of_eq (div_mul_cancel₀ _ (pow_ne_zero 2 hr.ne')).symm)
          (mul_le_mul_of_nonneg_left hz (by positivity))
      have hy : |postMean G β m| ≤ L := by
        obtain ⟨hnn,hsum⟩ := h.1.2.1 m
        apply le_trans (Finset.abs_sum_le_sum_abs _ _)
        calc
          _ ≤ ∑ i, β m i * L := by
            apply Finset.sum_le_sum
            intro i _
            rw [abs_mul,abs_of_nonneg (hnn i)]
            exact mul_le_mul_of_nonneg_left (hl i) (hnn i)
          _ = L := by rw [← Finset.sum_mul,hsum,one_mul]
      obtain ⟨hi1,hi2⟩ := abs_le.mp hi
      obtain ⟨hy1,hy2⟩ := abs_le.mp hy
      split_ifs <;> linarith
  have hi := integral_mono_ae ((integrable_const δ).indicator mr)
    ((iv.const_mul C).add ((ib A ma).sub (ib H mh))) cmp
  have vi := integral_map (μ := μ) measurable_fst.aemeasurable mf.aestronglyMeasurable
  rw [mm] at vi
  change (∫ p, Q p ∂μ) ≤ ∫ p, C * F p.1 + (B A p - B H p) ∂μ at hi
  have iC : Integrable (fun p => C * F p.1) μ := iv.const_mul C
  have iB : Integrable (fun p => B A p - B H p) μ := (ib A ma).sub (ib H mh)
  rw [qi, integral_add iC iB, integral_const_mul,
    integral_sub (ib A ma) (ib H mh), bi A ma, bi H mh, sub_zero, add_zero, ← vi] at hi
  exact hi

theorem solution {J : ℕ} {D : Type*} [Fintype D] (Gs : ℕ → Game J D)
    (hGs : ∀ l, MainTextData (Gs l)) (hreg : ∀ l, Regular (Gs l))
    (hθ : ∀ l, (Gs l).θ = (Gs 0).θ) (hp : ∀ l, (Gs l).prior = (Gs 0).prior)
    (hf : ∀ l, (Gs l).f = (Gs 0).f) (hdist : ∀ j k : Fin J, (Gs 0).θ j ≠ (Gs 0).θ k → (Gs 0).f j ≠ (Gs 0).f k)
    (μbar : ℝ) (hmean : ∀ l j, ∫ μ, μ * (Gs l).g j μ = μbar)
    (hvar : ∀ j, Tendsto (fun l => ∫ μ, (μ - μbar) ^ 2 * (Gs l).g j μ) atTop (𝓝 0))
    (σs : ℕ → Kernel (ℝ × Fin J) (D → ℝ)) (βs : ℕ → (D → ℝ) → Fin J → ℝ)
    (hσ : ∀ l, IsImitationEq_v2 (Gs l) (σs l) (βs l)) :
    ∀ k : Fin J, ∀ δ : ℝ, 0 < δ →
      Tendsto (fun l => (volume.withDensity (fun μ => ENNReal.ofReal ((Gs l).g k μ)))
        {μ | δ < |uhat (Gs l) (βs l) k μ - (Gs 0).θ k|}) atTop (𝓝 0) := by
  intro k δ hd
  have hb : 0 < μbar := (hmean 0 k) ▸ positiveMean (Gs 0) k
  obtain ⟨r,hr,sep⟩ := gap _ (hreg 0) hb
  let L := ∑ j, |(Gs 0).θ j|
  let C := (δ+2*L)/r^2
  let V := fun l => ∑ j, (Gs 0).prior j * ∫ x, (x-μbar)^2 * (Gs l).g j x
  have vl : Tendsto V atTop (𝓝 0) := by
    simpa [V] using tendsto_finsetSum Finset.univ (fun j _ => (hvar j).const_mul ((Gs 0).prior j))
  have hl (l) (j) : |(Gs l).θ j| ≤ L := by
    rw [hθ l]
    exact Finset.single_le_sum (f := fun i => |(Gs 0).θ i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  have ppos := (hreg 0).1 k
  let B := fun l => ENNReal.ofReal ((2 * (C * V l / δ)) / (Gs 0).prior k)
  have bl : Tendsto B atTop (𝓝 0) := by
    simpa [B] using ENNReal.tendsto_ofReal
      ((((vl.const_mul C).div_const δ).const_mul 2).div_const ((Gs 0).prior k))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds bl
    (fun l => bot_le) ?_
  intro l
  let Dens := volume.withDensity (fun x => ENNReal.ofReal ((Gs l).g k x))
  let H := miss (Gs l) (βs l) ((Gs 0).θ k + δ) δ
  let K := miss (Gs l) (βs l) ((Gs 0).θ k - δ) δ
  let A := H ∪ K
  have ma : MeasurableSet A := (missMeas _ _ _ _).union (missMeas _ _ _ _)
  have ha : Dens {x | δ < |uhat (Gs l) (βs l) k x - (Gs 0).θ k|} ≤
      Dens ((fun x => (x,k)) ⁻¹' A) := by
    apply measure_mono_ae
    filter_upwards [massSupp (Gs l) k] with x hx he
    change δ < |outcomeAt (Gs l) (βs l) (dataset (Gs l) (x,k)) - (Gs 0).θ k| at he
    have lev (v) := level (hσ l) v (x,k) (Set.Ioc_subset_Icc_self hx)
    rcases lt_abs.mp he with hi|hi
    · exact Or.inl (Or.inl ⟨by simp [hθ l], (lev _).mpr (by linarith)⟩)
    · exact Or.inr (Or.inr ⟨by simp [hθ l], mt (lev _).mp (by linarith)⟩)
  have hb' : ENNReal.ofReal ((Gs l).prior k) * Dens ((fun x => (x,k)) ⁻¹' A) ≤ typeLaw (Gs l) A := by
    rw [typeLaw, Measure.finsetSum_apply]
    apply le_trans _ (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ k))
    rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply (by fun_prop) ma]
  have ub (v) : (typeLaw (Gs l) (miss (Gs l) (βs l) v δ)).toReal ≤ C * V l / δ := by
    have he := estimate (hσ l) μbar v hd hr (hl l) (by rw [hf l]; exact sep)
    rw [varFormula,hp l] at he
    exact (le_div_iff₀ hd).mpr (by rw [mul_comm]; exact he)
  have ua : (typeLaw (Gs l) A).toReal ≤ 2 * (C * V l / δ) := by
    have hm := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,measure_ne_top _ _⟩)
      (measure_union_le (μ := typeLaw (Gs l)) H K)
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hm
    exact hm.trans (by rw [two_mul]; exact add_le_add (ub _) (ub _))
  have := isFiniteMeasure_withDensity_ofReal ((Gs l).g_integrable k).hasFiniteIntegral
  have hmul := ENNReal.toReal_mono (measure_ne_top _ _) hb'
  rw [ENNReal.toReal_mul,hp l,ENNReal.toReal_ofReal ppos.le] at hmul
  apply ha.trans
  rw [← ENNReal.ofReal_toReal (measure_ne_top Dens _)]
  apply ENNReal.ofReal_le_ofReal
  exact (le_div_iff₀ ppos).mpr (by rw [mul_comm]; exact hmul.trans ua)
