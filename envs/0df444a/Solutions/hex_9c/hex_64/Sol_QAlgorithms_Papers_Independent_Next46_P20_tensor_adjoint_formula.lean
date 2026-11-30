-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Next46.P20.tensor_adjoint_formula
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-20T17:25:35.930879+00:00
-- url     : https://prove2.me/submissions/f57624cd-028e-4b62-8fd0-2be65145a09f

import Definitions.hex_8d.hex_bf.Def_QAlgorithms_Papers_Independent_Next46_P20
noncomputable section

attribute [local instance] Classical.propDecidable

open MeasureTheory

open scoped BigOperators

open QAlgorithms.Papers.Independent.Next46.P20

open QAlgorithms.Papers.Independent.Claimed50.P10 (Configuration coordinateDot)

open QAlgorithms.Papers.Independent.Claimed50.P05 (restrictGraph)

open QAlgorithms.Papers.Independent.Claimed50.P37 (PhaseCoordinates)

/-! ### g62h tensor library: tensorEmbedding is the genuine L2 tensor map -/

def g62h_idx (n : ℕ) : Fin n × Fin 2 ≃ Fin n ⊕ Fin n where
  toFun q := if q.2 = 0 then Sum.inl q.1 else Sum.inr q.1
  invFun s := Sum.elim (fun j => (j, 0)) (fun j => (j, 1)) s
  left_inv q := by rcases q with ⟨j, a⟩; fin_cases a <;> rfl
  right_inv s := by rcases s with j | j <;> rfl

def g62h_e (n : ℕ) : PhaseCoordinates n ≃ᵐ Configuration n × Configuration n :=
  (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (g62h_idx n)).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ))

lemma g62h_e_apply {n : ℕ} (z : PhaseCoordinates n) :
    g62h_e n z = (phasePosition z, phaseMomentum z) := by
  ext j
  · show (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (g62h_idx n) z) (Sum.inl j) = z (j, 0)
    have : (Sum.inl j : Fin n ⊕ Fin n) = g62h_idx n (j, 0) := rfl
    rw [this, MeasurableEquiv.piCongrLeft_apply_apply]
  · show (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (g62h_idx n) z) (Sum.inr j) = z (j, 1)
    have : (Sum.inr j : Fin n ⊕ Fin n) = g62h_idx n (j, 1) := rfl
    rw [this, MeasurableEquiv.piCongrLeft_apply_apply]

lemma g62h_e_mp (n : ℕ) : MeasurePreserving (g62h_e n) volume volume :=
  (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n => ℝ)).comp
    (volume_measurePreserving_piCongrLeft (fun _ => ℝ) (g62h_idx n))

lemma g62h_qmp_pos (n : ℕ) :
    Measure.QuasiMeasurePreserving (phasePosition (n := n)) volume volume := by
  have h := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Configuration n)))
    (ν := (volume : Measure (Configuration n)))).comp (g62h_e_mp n).quasiMeasurePreserving
  have e : (Prod.fst ∘ g62h_e n) = phasePosition := by funext z; simp [g62h_e_apply]
  rw [e] at h; exact h

lemma g62h_qmp_mom (n : ℕ) :
    Measure.QuasiMeasurePreserving (phaseMomentum (n := n)) volume volume := by
  have h := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Configuration n)))
    (ν := (volume : Measure (Configuration n)))).comp (g62h_e_mp n).quasiMeasurePreserving
  have e : (Prod.snd ∘ g62h_e n) = phaseMomentum := by funext z; simp [g62h_e_apply]
  rw [e] at h; exact h

def g62h_G {n : ℕ} (chi psi : ConfigurationL2 n) : Configuration n × Configuration n → ℂ :=
  fun q => psi q.1 * star (chi q.2)

def g62h_F {n : ℕ} (chi psi : ConfigurationL2 n) : PhaseCoordinates n → ℂ :=
  fun z => psi (phasePosition z) * star (chi (phaseMomentum z))

lemma g62h_F_eq {n : ℕ} (chi psi : ConfigurationL2 n) : g62h_F chi psi = g62h_G chi psi ∘ g62h_e n := by
  funext z; simp [g62h_F, g62h_G, g62h_e_apply]

lemma g62h_G_memLp {n : ℕ} (chi psi : ConfigurationL2 n) :
    MemLp (g62h_G chi psi) 2 (volume : Measure (Configuration n × Configuration n)) := by
  have hm : AEStronglyMeasurable (g62h_G chi psi)
      (volume : Measure (Configuration n × Configuration n)) :=
    (Lp.aestronglyMeasurable psi).comp_fst.mul (Lp.aestronglyMeasurable chi).comp_snd.star
  rw [memLp_two_iff_integrable_sq_norm hm]
  have h1 := (Lp.memLp psi).integrable_norm_pow (p := 2) (by norm_num)
  have h2 := (Lp.memLp chi).integrable_norm_pow (p := 2) (by norm_num)
  have := h1.mul_prod h2
  refine this.congr (Filter.Eventually.of_forall (fun q => ?_))
  simp [g62h_G, mul_pow]

lemma g62h_F_memLp {n : ℕ} (chi psi : ConfigurationL2 n) :
    MemLp (g62h_F chi psi) 2 (volume : Measure (PhaseCoordinates n)) := by
  rw [g62h_F_eq]; exact (g62h_G_memLp chi psi).comp_measurePreserving (g62h_e_mp n)

lemma g62h_F_inner {n : ℕ} (chi psi chi' psi' : ConfigurationL2 n) :
    ∫ z, star (g62h_F chi psi z) * g62h_F chi' psi' z =
      inner ℂ psi psi' * inner ℂ chi' chi := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  have h3 := (g62h_e_mp n).integral_comp' (G := ℂ) (fun q : Configuration n × Configuration n =>
        (star (psi q.1) * psi' q.1) * (star (chi' q.2) * chi q.2))
  simp only [g62h_e_apply] at h3
  have h4 : ∫ z, star (g62h_F chi psi z) * g62h_F chi' psi' z =
      ∫ z, (star (psi (phasePosition z)) * psi' (phasePosition z)) *
        (star (chi' (phaseMomentum z)) * chi (phaseMomentum z)) := by
    congr 1; funext z; simp [g62h_F]; ring
  rw [h4, h3]
  have h := integral_prod_mul (μ := (volume : Measure (Configuration n)))
    (ν := (volume : Measure (Configuration n)))
    (fun x => star (psi x) * psi' x) (fun p => star (chi' p) * chi p)
  simp only [RCLike.inner_apply, starRingEnd_apply]
  refine h.trans ?_
  congr 1 <;> (congr 1; funext x; ring)

def g62h_Tl {n : ℕ} (chi : ConfigurationL2 n) : ConfigurationL2 n →ₗ[ℂ] PhaseL2 n where
  toFun psi := MemLp.toLp _ (g62h_F_memLp chi psi)
  map_add' psi phi := by
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    filter_upwards [(g62h_qmp_pos n).ae (Lp.coeFn_add psi phi)] with z hz
    simp only [g62h_F, Pi.add_apply]; rw [hz]; simp only [Pi.add_apply]; ring
  map_smul' c psi := by
    rw [← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    filter_upwards [(g62h_qmp_pos n).ae (Lp.coeFn_smul c psi)] with z hz
    simp only [g62h_F, Pi.smul_apply]; rw [hz]; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma g62h_Tl_ae {n : ℕ} (chi psi : ConfigurationL2 n) :
    (g62h_Tl chi psi : PhaseCoordinates n → ℂ) =ᵐ[volume] g62h_F chi psi :=
  MemLp.coeFn_toLp (g62h_F_memLp chi psi)

lemma g62h_Tl_inner {n : ℕ} (chi psi chi' psi' : ConfigurationL2 n) :
    inner ℂ (g62h_Tl chi psi) (g62h_Tl chi' psi') = inner ℂ psi psi' * inner ℂ chi' chi := by
  rw [MeasureTheory.L2.inner_def, ← g62h_F_inner]
  apply integral_congr_ae
  filter_upwards [g62h_Tl_ae chi psi, g62h_Tl_ae chi' psi'] with z h1 h2
  rw [RCLike.inner_apply, h1, h2]; simp only [starRingEnd_apply]; ring

lemma g62h_Tl_norm {n : ℕ} (chi psi : ConfigurationL2 n) :
    ‖g62h_Tl chi psi‖ = ‖psi‖ * ‖chi‖ := by
  have h := g62h_Tl_inner chi psi chi psi
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h' : ‖g62h_Tl chi psi‖ ^ 2 = (‖psi‖ * ‖chi‖) ^ 2 := by
    rw [mul_pow]; exact_mod_cast h
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h'

def g62h_T {n : ℕ} (chi : ConfigurationL2 n) : ConfigurationL2 n →L[ℂ] PhaseL2 n :=
  (g62h_Tl chi).mkContinuous ‖chi‖ (fun psi => by rw [g62h_Tl_norm, mul_comm])

lemma g62h_T_realizes {n : ℕ} (chi : ConfigurationL2 n) : RealizesTensor chi (g62h_T chi) :=
  fun psi => g62h_Tl_ae chi psi

lemma g62h_tensor_eq {n : ℕ} (chi : ConfigurationL2 n) : tensorEmbedding chi = g62h_T chi := by
  have hex : ∃ T : ConfigurationL2 n →L[ℂ] PhaseL2 n, RealizesTensor chi T :=
    ⟨_, g62h_T_realizes chi⟩
  unfold tensorEmbedding
  rw [dif_pos hex]
  ext1 psi
  apply Lp.ext
  filter_upwards [Classical.choose_spec hex psi, g62h_T_realizes chi psi] with z h1 h2
  rw [h1, h2]

lemma g62h_tensor_ae {n : ℕ} (chi psi : ConfigurationL2 n) :
    (tensorEmbedding chi psi : PhaseCoordinates n → ℂ) =ᵐ[volume] g62h_F chi psi := by
  rw [g62h_tensor_eq]; exact g62h_T_realizes chi psi

lemma g62h_tensor_realizes {n : ℕ} (chi : ConfigurationL2 n) :
    RealizesTensor chi (tensorEmbedding chi) := by
  rw [g62h_tensor_eq]; exact g62h_T_realizes chi

lemma g62h_tensor_inner {n : ℕ} (chi psi chi' psi' : ConfigurationL2 n) :
    inner ℂ (tensorEmbedding chi psi) (tensorEmbedding chi' psi') =
      inner ℂ psi psi' * inner ℂ chi' chi := by
  rw [g62h_tensor_eq, g62h_tensor_eq]; exact g62h_Tl_inner chi psi chi' psi'

lemma g62h_tensor_norm {n : ℕ} (chi psi : ConfigurationL2 n) :
    ‖tensorEmbedding chi psi‖ = ‖psi‖ * ‖chi‖ := by
  rw [g62h_tensor_eq]; exact g62h_Tl_norm chi psi

lemma g62h_inner1 {n : ℕ} (chi : ConfigurationL2 n) (hchi : ‖chi‖ = 1) (psi phi : ConfigurationL2 n) :
    inner ℂ (tensorEmbedding chi psi) (tensorEmbedding chi phi) = inner ℂ psi phi := by
  rw [g62h_tensor_inner, inner_self_eq_norm_sq_to_K, hchi]; simp

lemma g62h_norm1 {n : ℕ} (chi : ConfigurationL2 n) (hchi : ‖chi‖ = 1) (psi : ConfigurationL2 n) :
    ‖tensorEmbedding chi psi‖ = ‖psi‖ := by
  rw [g62h_tensor_norm, hchi, mul_one]

lemma g62h_inj {n : ℕ} (chi : ConfigurationL2 n) (hchi : ‖chi‖ = 1) :
    Function.Injective (tensorEmbedding chi) := by
  intro a b h
  have : ‖tensorEmbedding chi (a - b)‖ = 0 := by rw [map_sub, h, sub_self, norm_zero]
  rw [g62h_norm1 chi hchi] at this
  exact sub_eq_zero.mp (norm_eq_zero.mp this)

lemma g62h_adj_T {n : ℕ} (chi : ConfigurationL2 n) (hchi : ‖chi‖ = 1) (psi : ConfigurationL2 n) :
    (tensorEmbedding chi).adjoint (tensorEmbedding chi psi) = psi := by
  apply ext_inner_right ℂ
  intro phi
  rw [ContinuousLinearMap.adjoint_inner_left, g62h_inner1 chi hchi]

lemma g62h_adj_comp {n : ℕ} (chi : ConfigurationL2 n) (hchi : ‖chi‖ = 1) :
    (tensorEmbedding chi).adjoint.comp (tensorEmbedding chi) = 1 := by
  ext1 psi; simp [g62h_adj_T chi hchi]

lemma g62h_T_adj_mem {n : ℕ} (chi : ConfigurationL2 n) (hchi : ‖chi‖ = 1) (Psi : PhaseL2 n)
    (h : Psi ∈ windowSpace chi) : tensorEmbedding chi ((tensorEmbedding chi).adjoint Psi) = Psi := by
  obtain ⟨psi, rfl⟩ := h
  simp [g62h_adj_T chi hchi]

def g62h_Ui {n : ℕ} (chi : ConfigurationL2 n) (hchi : ‖chi‖ = 1) :
    ConfigurationL2 n →ₗᵢ[ℂ] windowSpace chi where
  toLinearMap := (tensorEmbedding chi).toLinearMap.rangeRestrict
  norm_map' psi := by
    show ‖tensorEmbedding chi psi‖ = ‖psi‖
    exact g62h_norm1 chi hchi psi

def g62h_U {n : ℕ} (chi : ConfigurationL2 n) (hchi : ‖chi‖ = 1) :
    ConfigurationL2 n ≃ₗᵢ[ℂ] windowSpace chi :=
  LinearIsometryEquiv.ofSurjective (g62h_Ui chi hchi) (LinearMap.surjective_rangeRestrict _)

lemma g62h_U_apply {n : ℕ} (chi : ConfigurationL2 n) (hchi : ‖chi‖ = 1) (psi : ConfigurationL2 n) :
    (g62h_U chi hchi psi : PhaseL2 n) = tensorEmbedding chi psi := rfl

lemma g62h_U_symm {n : ℕ} (chi : ConfigurationL2 n) (hchi : ‖chi‖ = 1) (Psi : windowSpace chi) :
    (g62h_U chi hchi).symm Psi = (tensorEmbedding chi).adjoint Psi := by
  apply (g62h_U chi hchi).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply Subtype.ext
  rw [g62h_U_apply, g62h_T_adj_mem chi hchi _ Psi.2]

lemma g62h_tG_mem {n : ℕ} (chi : ConfigurationL2 n) (hchi : ‖chi‖ = 1)
    (G : Set (ConfigurationL2 n × ConfigurationL2 n)) (psi eta : ConfigurationL2 n) :
    (tensorEmbedding chi psi, tensorEmbedding chi eta) ∈ transportGraph chi G ↔ (psi, eta) ∈ G := by
  constructor
  · rintro ⟨u, v, h, h1, h2⟩
    rw [g62h_inj chi hchi h1, g62h_inj chi hchi h2] at h; exact h
  · intro h; exact ⟨psi, eta, h, rfl, rfl⟩

lemma g62h_tG_eq {n : ℕ} (chi : ConfigurationL2 n)
    (G : Set (ConfigurationL2 n × ConfigurationL2 n)) :
    transportGraph chi G = Prod.map (tensorEmbedding chi) (tensorEmbedding chi) '' G := by
  ext ⟨a, b⟩
  simp only [transportGraph, Set.mem_setOf_eq, Set.mem_image, Prod.exists, Prod.map, Prod.mk.injEq]

lemma g62h_iso {n : ℕ} (chi : ConfigurationL2 n) (hchi : ‖chi‖ = 1) :
    Isometry (tensorEmbedding chi) :=
  AddMonoidHomClass.isometry_of_norm _ (g62h_norm1 chi hchi)

lemma g62h_window_coe {n : ℕ} (chi : ConfigurationL2 n) :
    (windowSpace chi : Set (PhaseL2 n)) = tensorEmbedding chi '' Set.univ := by
  rw [Set.image_univ]; rfl

lemma g62h_adjG {n : ℕ} (chi : ConfigurationL2 n) (hchi : ‖chi‖ = 1)
    (G : Set (ConfigurationL2 n × ConfigurationL2 n)) :
    adjointGraphOn (windowSpace chi) (Prod.map (tensorEmbedding chi) (tensorEmbedding chi) '' G) =
      Prod.map (tensorEmbedding chi) (tensorEmbedding chi) ''
        adjointGraphOn (⊤ : Submodule ℂ (ConfigurationL2 n)) G := by
  ext ⟨a, b⟩
  constructor
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩, h⟩
    have hx' : tensorEmbedding chi x = a := hx
    have hy' : tensorEmbedding chi y = b := hy
    refine ⟨(x, y), ⟨trivial, trivial, fun u v huv => ?_⟩, ?_⟩
    · have := h (tensorEmbedding chi u) (tensorEmbedding chi v) ⟨(u, v), huv, rfl⟩
      simp only at this
      rwa [← hx', ← hy', g62h_inner1 chi hchi, g62h_inner1 chi hchi] at this
    · simp [Prod.map, ← hx', ← hy']
  · rintro ⟨⟨x, y⟩, ⟨-, -, h⟩, hq⟩
    simp only [Prod.map, Prod.mk.injEq] at hq
    obtain ⟨rfl, rfl⟩ := hq
    refine ⟨⟨x, rfl⟩, ⟨y, rfl⟩, ?_⟩
    rintro _ _ ⟨⟨u, v⟩, huv, hh⟩
    simp only [Prod.map, Prod.mk.injEq] at hh
    obtain ⟨rfl, rfl⟩ := hh
    simp only
    rw [g62h_inner1 chi hchi, g62h_inner1 chi hchi]
    exact h u v huv

lemma g62h_pp {n : ℕ} (z : PhaseCoordinates n) : phasePoint (phasePosition z) (phaseMomentum z) = z := by
  funext j
  rcases j with ⟨j, a⟩
  fin_cases a <;> rfl

lemma g62h_e_symm {n : ℕ} (x p : Configuration n) : (g62h_e n).symm (x, p) = phasePoint x p := by
  rw [MeasurableEquiv.symm_apply_eq, g62h_e_apply]; rfl

theorem solution {n : ℕ} (hn : 0 < n)
    (chi : ConfigurationL2 n) (hchi : ‖chi‖ = 1) (Psi : PhaseL2 n) :
    ∀ᵐ x : Configuration n,
      Integrable (fun p : Configuration n => Psi (phasePoint x p) * chi p) ∧
      (tensorEmbedding chi).adjoint Psi x =
        ∫ p : Configuration n, Psi (phasePoint x p) * chi p := by
  set Ψ' : Configuration n × Configuration n → ℂ := fun q => Psi (phasePoint q.1 q.2) with hΨ'def
  have hΨ' : MemLp Ψ' 2 ((volume : Measure (Configuration n)).prod volume) := by
    have := (Lp.memLp Psi).comp_measurePreserving ((g62h_e_mp n).symm (g62h_e n))
    have e : Ψ' = Psi ∘ (g62h_e n).symm := by
      funext q; rcases q with ⟨x, p⟩; simp [Ψ', g62h_e_symm]
    rw [e]; exact this
  set g : Configuration n → ℂ := fun x => ∫ p : Configuration n, Psi (phasePoint x p) * chi p with hg
  -- claim 1: sections integrable
  have hsec : ∀ᵐ x : Configuration n,
      Integrable (fun p : Configuration n => Psi (phasePoint x p) * chi p) := by
    have hsq : Integrable (fun q => ‖Ψ' q‖ ^ 2) ((volume : Measure (Configuration n)).prod volume) :=
      hΨ'.integrable_norm_pow two_ne_zero
    filter_upwards [hsq.prod_right_ae, hΨ'.1.prodMk_left] with x hx hm
    have hL : MemLp (fun p => Ψ' (x, p)) 2 volume := (memLp_two_iff_integrable_sq_norm hm).2 hx
    exact hL.integrable_mul (Lp.memLp chi)
  -- claim 2: set integrals agree
  have hkey : ∀ S : Set (Configuration n), MeasurableSet S → volume S < ⊤ →
      IntegrableOn g S ∧
      ∫ x in S, (tensorEmbedding chi).adjoint Psi x = ∫ x in S, g x := by
    intro S hS hμS
    set φ : ConfigurationL2 n := indicatorConstLp 2 hS hμS.ne (1 : ℂ)
    set H : Configuration n × Configuration n → ℂ :=
      fun q => star (g62h_G chi φ q) * Ψ' q with hH
    have hHint : Integrable H ((volume : Measure (Configuration n)).prod volume) := by
      have h1 : MemLp (fun q => star (g62h_G chi φ q)) 2
          ((volume : Measure (Configuration n)).prod volume) := (g62h_G_memLp chi φ).star
      exact h1.integrable_mul hΨ'
    have hsecH : (fun x => ∫ p, H (x, p)) =ᵐ[volume] S.indicator g := by
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hS) (hμs := hμS.ne) (c := (1 : ℂ))]
        with x hx
      have : ∀ p, H (x, p) = star (φ x) * (Psi (phasePoint x p) * chi p) := by
        intro p; simp [H, g62h_G, Ψ']; ring
      simp_rw [this]
      rw [integral_const_mul, hx]
      by_cases hxS : x ∈ S
      · simp [hxS, g]
      · simp [hxS]
    have hinner : inner ℂ (tensorEmbedding chi φ) Psi = ∫ q, H q
        ∂((volume : Measure (Configuration n)).prod volume) := by
      rw [MeasureTheory.L2.inner_def]
      have h1 : ∫ z, inner ℂ ((tensorEmbedding chi φ : PhaseCoordinates n → ℂ) z) (Psi z) =
          ∫ z, H (g62h_e n z) := by
        apply integral_congr_ae
        filter_upwards [g62h_tensor_ae chi φ] with z hz
        rw [hz, RCLike.inner_apply]
        simp only [H, g62h_F, g62h_G, Ψ', g62h_e_apply, g62h_pp, starRingEnd_apply]
        ring
      rw [h1]
      exact (g62h_e_mp n).integral_comp' (G := ℂ) _
    refine ⟨?_, ?_⟩
    · have := hHint.integral_prod_left
      rw [← integrable_indicator_iff hS]
      exact this.congr hsecH
    · rw [← L2.inner_indicatorConstLp_one hS hμS.ne, ContinuousLinearMap.adjoint_inner_right]
      show inner ℂ (tensorEmbedding chi φ) Psi = _
      rw [hinner, integral_prod _ hHint, ← integral_indicator hS]
      exact integral_congr_ae hsecH
  have hae : ((tensorEmbedding chi).adjoint Psi : Configuration n → ℂ) =ᵐ[volume] g :=
    ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun s hs hμs => by
        haveI := isFiniteMeasure_restrict.mpr hμs.ne
        exact ((Lp.memLp _).restrict s).integrable (by norm_num))
      (fun s hs hμs => (hkey s hs hμs).1)
      (fun s hs hμs => (hkey s hs hμs).2)
  filter_upwards [hsec, hae] with x h1 h2
  exact ⟨h1, h2⟩
