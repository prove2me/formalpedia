-- Prove2me | solution 1 for DownstreamSwap.one_round
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:39:48.186632+00:00
-- url     : https://prove2.me/submissions/410004a1-d103-464a-b728-e05b4c01bf98

import Definitions.hex_51.hex_6e.Def_DownstreamSwap_Model
import Definitions.hex_dc.hex_19.Def_DownstreamSwap_Protocol
open DownstreamSwap Finset MeasureTheory ProbabilityTheory
open scoped ENNReal
private abbrev V (d : ℕ) := Fin d → ℝ

private lemma uniform_homothety {d : ℕ} (C : Set (V d)) (hne : C.Nonempty)
    (hc : Convex ℝ C) (hk : IsCompact C) :
    ∃ μ : Measure (V d), IsProbabilityMeasure μ ∧ μ Cᶜ = 0 ∧
      ∀ y ∈ C, ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
        ENNReal.ofReal (r ^ Module.finrank ℝ (vectorSpan ℝ C)) ≤
        μ ((fun z => r • z + (1-r) • y) '' C) := by
  classical
  obtain ⟨o,ho⟩ := hne
  let H := affineSpan ℝ C
  let o' : H := ⟨o,subset_affineSpan ℝ C ho⟩
  haveI : Nonempty H := ⟨o'⟩
  let E := H.direction
  let e : E ≃ᵃⁱ[ℝ] H := AffineIsometryEquiv.vaddConst ℝ o'
  let f (v : E) : V d := (e v : H).val
  have hf : Continuous f := continuous_subtype_val.comp e.continuous
  let K := f ⁻¹' C
  have emb : Topology.IsClosedEmbedding (fun z : H => (z : V d)) :=
    H.closed_of_finiteDimensional.isClosedEmbedding_subtypeVal
  have hk' : IsCompact K := e.toHomeomorph.isCompact_preimage.mpr (emb.isCompact_preimage hk)
  have hne' : (interior K).Nonempty := by
    obtain ⟨z,hz⟩ := Set.Nonempty.intrinsicInterior hc (show C.Nonempty from ⟨o,ho⟩)
    obtain ⟨x,hx,-⟩ := mem_intrinsicInterior.mp hz
    exact ⟨e.symm x, by
      change e.symm x ∈ interior (e.toHomeomorph ⁻¹' ((fun z : H => z.val) ⁻¹' C))
      rw [← e.toHomeomorph.preimage_interior]
      simpa using hx⟩
  let ν := (Module.finBasis ℝ E).addHaar
  have hν : ν K ≠ 0 := ne_of_gt ((isOpen_interior.measure_pos ν hne').trans_le (measure_mono interior_subset))
  have ht : ν K ≠ ⊤ := hk'.measure_ne_top
  let ν' := (ν K)⁻¹ • ν.restrict K
  haveI hprob : IsProbabilityMeasure ν' := ⟨by simpa [ν'] using ENNReal.inv_mul_cancel hν ht⟩
  refine ⟨ν'.map f, Measure.isProbabilityMeasure_map hf.aemeasurable, ?_, ?_⟩
  · rw [Measure.map_apply hf.measurable hk.isClosed.measurableSet.compl]
    change ((ν K)⁻¹ • ν.restrict K) Kᶜ = 0
    rw [Measure.smul_apply,Measure.restrict_apply hk'.isClosed.measurableSet.compl]
    simp
  · intro y hy r hr hr'
    let c : E := e.symm ⟨y,subset_affineSpan ℝ C hy⟩
    let g (z : V d) := r • z + (1-r) • y
    have hg : Continuous g := by fun_prop
    have hsub : AffineMap.homothety c r '' K ⊆ (f ⁻¹' (g '' C)) ∩ K := by
      rintro _ ⟨v,hv,rfl⟩
      have hfid : f (AffineMap.homothety c r v) = g (f v) := by
        have hfc : f c = y := by simp [f,c]
        have htranslate (w : E) : f w = (w : V d) + o := rfl
        simp only [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, htranslate,
          Submodule.coe_add, Submodule.coe_smul_of_tower, Submodule.coe_sub, g] at *
        rw [← hfc]
        module
      exact ⟨⟨f v,hv,hfid.symm⟩, show f _ ∈ C by rw [hfid]; exact hc hv hy hr (by linarith) (by ring)⟩
    change _ ≤ ν'.map f (g '' C)
    have mg := (hk.image hg).isClosed.measurableSet
    rw [Measure.map_apply hf.measurable mg, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply (mg.preimage hf.measurable)]
    have hbound := measure_mono (μ := ν) hsub
    rw [Measure.addHaar_image_homothety, abs_of_nonneg (pow_nonneg hr _)] at hbound
    have hdim : Module.finrank ℝ E = Module.finrank ℝ (vectorSpan ℝ C) := by
      exact congrArg (fun M : Submodule ℝ (V d) => Module.finrank ℝ M) (direction_affineSpan ℝ C)
    rw [← hdim]
    calc
      _ = (ν K)⁻¹ * (ENNReal.ofReal (r ^ Module.finrank ℝ E) * ν K) := by
        rw [mul_left_comm, ENNReal.inv_mul_cancel hν ht, mul_one]
      _ ≤ _ := mul_le_mul_right hbound _

private lemma response_max {A : Type*} [Fintype A] [Nonempty A] [LinearOrder A] {d : ℕ} (u : A → (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) (a : A) : u a x ≤ u (br u x) x := by
  classical
  have h : br u x ∈ univ.filter (fun b => ∀ c, u c x ≤ u b x) := min'_mem _ _
  exact (mem_filter.mp h).2 a

private lemma one_regret {d : ℕ} {C : Set (V d)} (y z : V d) (hy : y ∈ C) (hz : z ∈ C)
    (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) (k : ℕ) [NeZero k]
    (π : Fin 1 → V d × V d) (hx : (π 0).1 = r • z + (1-r) • y) (hoy : (π 0).2 = y) :
    mdsr C k π ≤ 2*r := by
  classical
  haveI : Nonempty {u : Fin k → V d → ℝ // IsUtility C u} :=
    ⟨⟨fun _ _ => 0, fun _ => ⟨by intro x hx y hy θ hθ hθ'; simp, by simp⟩⟩⟩
  apply ciSup_le; intro u
  apply ciSup_le; intro φ
  rw [Fin.sum_univ_one, hoy]
  let x := (π 0).1
  let a := br u.val x
  have hb : u.val (φ a) x ≤ u.val a x := response_max _ _ _
  have near (b : Fin k) : |u.val b x - u.val b y| ≤ r := by
    rw [show x = _ from hx, (u.property b).1 z hz y hy r hr hr']
    have hz' := (u.property b).2 z hz
    have hy' := (u.property b).2 y hy
    apply abs_le.mpr
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hz'.1 hr,mul_le_mul_of_nonneg_left hz'.2 hr,
      mul_le_mul_of_nonneg_left hy'.1 hr,mul_le_mul_of_nonneg_left hy'.2 hr]
  change u.val (φ a) y - u.val a y ≤ _
  linarith [(abs_le.mp (near a)).2, (abs_le.mp (near (φ a))).1]

theorem solution (d : ℕ) (hd : 1 ≤ d) (C : Set (V d)) (hne : C.Nonempty)
    (hc : Convex ℝ C) (hk : IsCompact C)
    (hdim : Module.finrank ℝ (vectorSpan ℝ C) ≤ 2) :
    ∃ F : Strategy d, IsStrategyIn C F ∧ ∀ A : Strategy d, IsStrategyIn C A →
      ∀ δ : ℝ, 0 < δ →
        law F A 1 {π | ¬ ((∀ t, (π t).1 ∈ C ∧ (π t).2 ∈ C) ∧
          ∀ (k : ℕ) [NeZero k], mdsr C k π ≤ 2 * Real.sqrt (Real.log (1/δ)))} ≤ ENNReal.ofReal δ := by
  classical
  obtain ⟨μ,hμ,hsupp,hmass⟩ := uniform_homothety C hne hc hk
  let F : Strategy d := fun _ => Kernel.const _ μ
  have hF : IsStrategyIn C F := fun t => ⟨inferInstanceAs (IsMarkovKernel (Kernel.const _ μ)),fun _ => hsupp⟩
  refine ⟨F,hF,?_⟩
  intro A hA δ hδ
  haveI := (hF 0).1
  haveI := (hA 0).1
  haveI : IsProbabilityMeasure (law F A 0) := by unfold law; infer_instance
  haveI : IsProbabilityMeasure (law F A 1) :=
    Measure.isProbabilityMeasure_map (measurable_append 0).aemeasurable
  by_cases hδ1 : 1 ≤ δ
  · exact prob_le_one.trans (by simpa using ENNReal.ofReal_le_ofReal hδ1)
  let r := Real.sqrt (1-δ)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr' : r ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hrsq : r^2 = 1-δ := Real.sq_sqrt (by linarith)
  have hrlog : r ≤ Real.sqrt (Real.log (1/δ)) := by
    apply Real.sqrt_le_sqrt
    rw [one_div,Real.log_inv]
    linarith [Real.log_le_sub_one_of_pos hδ]
  let G : Set (V d × V d) := (fun p : V d × V d => (r • p.1 + (1-r) • p.2,p.2)) '' (C ×ˢ C)
  have hG : MeasurableSet G := ((hk.prod hk).image (by fun_prop)).isClosed.measurableSet
  have hsub : {π | ¬ ((∀ t, (π t).1 ∈ C ∧ (π t).2 ∈ C) ∧
          ∀ (k : ℕ) [NeZero k], mdsr C k π ≤ 2 * Real.sqrt (Real.log (1/δ)))} ⊆
      (fun π : Fin 1 → V d × V d => π 0) ⁻¹' Gᶜ := by
    intro π hbad hg
    obtain ⟨⟨z,y⟩,⟨hz,hy⟩,he⟩ := hg
    change (r • z + (1-r) • y,y) = π 0 at he
    have hx := congrArg Prod.fst he
    have hoy := congrArg Prod.snd he
    apply hbad
    constructor
    · intro t; rw [Subsingleton.elim t 0, ← he]
      exact ⟨hc hz hy hr (by linarith) (by ring),hy⟩
    · intro k _
      exact (one_regret y z hy hz r hr hr' k π hx.symm hoy.symm).trans (by linarith)
  apply (measure_mono hsub).trans
  rw [law, Measure.map_apply (measurable_append _) (hG.compl.preimage (measurable_pi_apply _))]
  let A₀ := A 0 (fun i => Fin.elim0 i)
  haveI : IsProbabilityMeasure A₀ := inferInstanceAs (IsProbabilityMeasure (A 0 _))
  have eq : (fun p : (Fin 0 → V d × V d) × (V d × V d) => Fin.snoc p.1 p.2) ⁻¹'
      ((fun π : Fin 1 → V d × V d => π 0) ⁻¹' Gᶜ) = Prod.snd ⁻¹' Gᶜ := by
    ext x
    change (Fin.snoc x.1 x.2 : Fin 1 → V d × V d) (Fin.last 0) ∈ Gᶜ ↔ _
    rw [Fin.snoc_last]
    rfl
  rw [eq,Measure.compProd_apply (hG.compl.preimage measurable_snd),law]
  simp only [lintegral_dirac,Kernel.prod_apply, F, Kernel.const_apply]
  change μ.prod A₀ Gᶜ ≤ _
  rw [Measure.prod_apply_symm hG.compl]
  calc
    _ ≤ ∫⁻ _, ENNReal.ofReal δ ∂A₀ := by
      apply lintegral_mono_ae
      filter_upwards [show ∀ᵐ y ∂A₀, y ∈ C from (hA 0).2 _] with y hy
      let B := (fun z : V d => r • z + (1-r) • y) '' C
      have hB : MeasurableSet B := (hk.image (by fun_prop)).isClosed.measurableSet
      have hss : (fun x => (x,y)) ⁻¹' Gᶜ ⊆ Bᶜ := by
        rintro x hn ⟨z,hz,rfl⟩; exact hn ⟨(z,y),⟨hz,hy⟩,rfl⟩
      apply (measure_mono hss).trans
      rw [prob_compl_eq_one_sub hB]
      apply tsub_le_iff_right.mpr
      have he : ENNReal.ofReal (1-δ) ≤ μ B := calc
        _ = ENNReal.ofReal (r^2) := by rw [hrsq]
        _ ≤ _ := (ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one hr hr' hdim)).trans (hmass y hy r hr hr')
      calc
        1 = ENNReal.ofReal δ + ENNReal.ofReal (1-δ) := by rw [← ENNReal.ofReal_add hδ.le (by linarith)]; simp
        _ ≤ _ := by gcongr
    _ = _ := by simp
