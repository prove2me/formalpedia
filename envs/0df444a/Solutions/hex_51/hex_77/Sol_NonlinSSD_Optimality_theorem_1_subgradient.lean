-- Prove2me | solution 1 for NonlinSSD.Optimality.theorem_1_subgradient
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:45:36.951126+00:00
-- url     : https://prove2.me/submissions/d314693e-7e77-4769-b852-7fb1d7b04be2

import Mathlib
import Definitions.hex_05.hex_30.Def_NonlinSSD_Optimality_Basic

open MeasureTheory Filter NonlinSSD.Optimality

/-- the inclusion L² → L¹ on a probability space -/
noncomputable def nlB_incl {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] :
    Lp ℝ 2 P →L[ℝ] Lp ℝ 1 P :=
  LinearMap.mkContinuous
    { toFun := fun h => ((Lp.memLp h).mono_exponent (by norm_num)).toLp h
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (f + g)).mono_exponent (p := 1) (by norm_num)),
          MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent (p := 1) (by norm_num)),
          MemLp.coeFn_toLp ((Lp.memLp g).mono_exponent (p := 1) (by norm_num)),
          Lp.coeFn_add f g,
          Lp.coeFn_add (((Lp.memLp f).mono_exponent (p := 1) (by norm_num)).toLp f)
            (((Lp.memLp g).mono_exponent (p := 1) (by norm_num)).toLp g)] with ω h1 h2 h3 h4 h5
        rw [h1, h5, h4, Pi.add_apply, Pi.add_apply, h2, h3]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (c • f)).mono_exponent (p := 1) (by norm_num)),
          MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent (p := 1) (by norm_num)),
          Lp.coeFn_smul c f,
          Lp.coeFn_smul c (((Lp.memLp f).mono_exponent (p := 1) (by norm_num)).toLp f)]
          with ω h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h4, h3, Pi.smul_apply, Pi.smul_apply, h2] }
    1 (fun h => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp _)]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top h)
        (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) (Lp.aestronglyMeasurable h)))

theorem nlB_incl_coeFn {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Lp ℝ 2 P) : (nlB_incl P h : Ω → ℝ) =ᵐ[P] h := by
  simp only [nlB_incl, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact MemLp.coeFn_toLp _

theorem nlB_L1_dual_scalar {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (lam : Lp ℝ 1 P →L[ℝ] ℝ) :
    ∃ θ : Ω → ℝ, MemLp θ ⊤ P ∧ ∀ f : Lp ℝ 1 P, lam f = ∫ ω, θ ω * f ω ∂P := by
  set ψ : Lp ℝ 2 P →L[ℝ] ℝ := lam.comp (nlB_incl P) with hψ
  set g : Lp ℝ 2 P := (InnerProductSpace.toDual ℝ (Lp ℝ 2 P)).symm ψ with hg
  have hrep : ∀ h : Lp ℝ 2 P, ψ h = ∫ ω, g ω * h ω ∂P := by
    intro h
    rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := h) (y := ψ), ← hg, L2.inner_def]
    refine integral_congr_ae (ae_of_all _ (fun ω => ?_))
    simp [mul_comm]
  set θ : Ω → ℝ := (g : Ω → ℝ) with hθ
  have hθint : Integrable θ P :=
    memLp_one_iff_integrable.1 ((Lp.memLp g).mono_exponent (by norm_num))
  set C : ℝ := ‖lam‖ with hC
  -- set integral bound
  have hset : ∀ s, MeasurableSet s → |∫ ω in s, θ ω ∂P| ≤ C * P.real s := by
    intro s hs
    have hμs : P s ≠ ⊤ := measure_ne_top P s
    set h : Lp ℝ 2 P := indicatorConstLp 2 hs hμs (1 : ℝ)
    have h1 : nlB_incl P h = indicatorConstLp 1 hs hμs (1 : ℝ) := by
      apply Lp.ext
      filter_upwards [nlB_incl_coeFn P h, indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs)
        (c := (1 : ℝ)), indicatorConstLp_coeFn (p := 1) (hs := hs) (hμs := hμs) (c := (1 : ℝ))]
        with ω a b c
      rw [a, b, c]
    have h2 : ψ h = ∫ ω in s, θ ω ∂P := by
      rw [hrep, ← integral_indicator hs]
      refine integral_congr_ae ?_
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs) (c := (1 : ℝ))]
        with ω a
      rw [a]
      by_cases hω : ω ∈ s <;> simp [hω, θ]
    have h3 : |ψ h| ≤ C * P.real s := by
      have := lam.le_opNorm (nlB_incl P h)
      rw [h1, norm_indicatorConstLp (by norm_num) (by norm_num)] at this
      simpa [hψ, h1, Real.norm_eq_abs] using this
    rwa [h2] at h3
  have hup : ∀ᵐ ω ∂P, θ ω ≤ C := by
    refine ae_le_of_forall_setIntegral_le hθint (integrable_const C) (fun s hs _ => ?_)
    rw [setIntegral_const, smul_eq_mul, mul_comm]
    exact (le_abs_self _).trans (hset s hs)
  have hlo : ∀ᵐ ω ∂P, -C ≤ θ ω := by
    have : ∀ᵐ ω ∂P, (fun ω => -θ ω) ω ≤ C := by
      refine ae_le_of_forall_setIntegral_le hθint.neg (integrable_const C) (fun s hs _ => ?_)
      rw [setIntegral_const, smul_eq_mul, mul_comm, integral_neg]
      exact (neg_le_abs _).trans (hset s hs)
    filter_upwards [this] with ω h
    linarith
  have hθmem : MemLp θ ⊤ P := by
    refine memLp_top_of_bound (Lp.aestronglyMeasurable g) C ?_
    filter_upwards [hup, hlo] with ω a b
    rw [Real.norm_eq_abs, abs_le]; exact ⟨b, a⟩
  refine ⟨θ, hθmem, fun f => ?_⟩
  -- continuity of the pairing
  set Θ : Lp ℝ ⊤ P := hθmem.toLp θ
  set B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hpair : ∀ f : Lp ℝ 1 P, B.lpPairing P ⊤ 1 Θ f = ∫ ω, θ ω * f ω ∂P := by
    intro f
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hθmem] with ω a
    simp [B, Θ, a]
  have hint : ∀ f : Lp ℝ 1 P, Integrable (fun ω => θ ω * f ω) P := fun f =>
    hθmem.integrable_mul (Lp.memLp f)
  revert f
  refine Lp.induction (p := 1) (by norm_num) (fun f => lam f = ∫ ω, θ ω * f ω ∂P) ?_ ?_ ?_
  · intro c s hs hμs
    rw [Lp.simpleFunc.coe_indicatorConst]
    have h1 : nlB_incl P (indicatorConstLp 2 hs hμs.ne c) = indicatorConstLp 1 hs hμs.ne c := by
      apply Lp.ext
      filter_upwards [nlB_incl_coeFn P (indicatorConstLp 2 hs hμs.ne c),
        indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs.ne) (c := c),
        indicatorConstLp_coeFn (p := 1) (hs := hs) (hμs := hμs.ne) (c := c)] with ω a b d
      rw [a, b, d]
    have h2 := hrep (indicatorConstLp 2 hs hμs.ne c)
    simp only [hψ, ContinuousLinearMap.comp_apply, h1] at h2
    rw [h2]
    refine integral_congr_ae ?_
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs.ne) (c := c),
        indicatorConstLp_coeFn (p := 1) (hs := hs) (hμs := hμs.ne) (c := c)] with ω b d
    rw [b, d]
  · intro f1 f2 hf1 hf2 _ e1 e2
    rw [map_add, e1, e2, ← integral_add (hint _) (hint _)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add (hf1.toLp f1) (hf2.toLp f2)] with ω a
    rw [a, Pi.add_apply, mul_add]
  · have : {f : Lp ℝ 1 P | lam f = ∫ ω, θ ω * f ω ∂P} = {f | lam f = B.lpPairing P ⊤ 1 Θ f} := by
      ext f; simp only [Set.mem_ofPred_eq, hpair]
    rw [this]
    exact isClosed_eq lam.continuous (B.lpPairing P ⊤ 1 Θ).continuous

theorem nlB_L1_dual_rep {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ) (ℓ : Lp (Fin n → ℝ) 1 P →L[ℝ] ℝ) :
    ∃ θ : Ω → Fin n → ℝ, MemLp θ ⊤ P ∧
      ∀ d : Ω → Fin n → ℝ, ∀ hd : Integrable d P,
        ℓ (hd.toL1 d) = ∫ ω, ∑ k, θ ω k * d ω k ∂P := by
  set S : Fin n → ((ℝ) →L[ℝ] (Fin n → ℝ)) := fun k => ContinuousLinearMap.single ℝ (fun _ : Fin n => ℝ) k
  have hθ : ∀ k : Fin n, ∃ θ : Ω → ℝ, MemLp θ ⊤ P ∧ ∀ f : Lp ℝ 1 P,
      (ℓ.comp (ContinuousLinearMap.compLpL 1 P (S k))) f = ∫ ω, θ ω * f ω ∂P :=
    fun k => nlB_L1_dual_scalar P _
  choose θk hθk hrepk using hθ
  refine ⟨fun ω k => θk k ω, memLp_pi_iff.2 (fun k => hθk k), fun d hd => ?_⟩
  have hdk : ∀ k, Integrable (fun ω => d ω k) P := fun k => by
    simpa using (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k).integrable_comp hd
  have hsk : ∀ k, Integrable (fun ω => Pi.single k (d ω k) : Ω → Fin n → ℝ) P := fun k => by
    simpa [S] using (S k).integrable_comp (hdk k)
  have hterm : ∀ k, ℓ ((hsk k).toL1 _) = ∫ ω, θk k ω * d ω k ∂P := by
    intro k
    have h1 : ContinuousLinearMap.compLpL 1 P (S k) ((hdk k).toL1 _) = (hsk k).toL1 _ := by
      apply Lp.ext
      filter_upwards [ContinuousLinearMap.coeFn_compLpL (p := 1) (μ := P) (S k) ((hdk k).toL1 _),
        Integrable.coeFn_toL1 (hdk k), Integrable.coeFn_toL1 (hsk k)] with ω a b c
      rw [a, b, c]; rfl
    have h2 := hrepk k ((hdk k).toL1 _)
    rw [ContinuousLinearMap.comp_apply, h1] at h2
    rw [h2]
    refine integral_congr_ae ?_
    filter_upwards [Integrable.coeFn_toL1 (hdk k)] with ω a
    rw [a]
  have hθint : ∀ k, Integrable (fun ω => θk k ω * d ω k) P := fun k =>
    (hθk k).integrable_mul (memLp_one_iff_integrable.2 (hdk k))
  have key : ∀ s : Finset (Fin n),
      ∀ h : Integrable (fun ω => ∑ k ∈ s, (Pi.single k (d ω k) : Fin n → ℝ)) P,
      ℓ (h.toL1 _) = ∑ k ∈ s, ∫ ω, θk k ω * d ω k ∂P := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro h
      have : h.toL1 (fun ω => ∑ k ∈ (∅ : Finset (Fin n)), (Pi.single k (d ω k) : Fin n → ℝ)) = 0 := by
        apply Lp.ext
        filter_upwards [Integrable.coeFn_toL1 h, Lp.coeFn_zero (Fin n → ℝ) 1 P] with ω a b
        rw [a, b]; simp
      rw [this, map_zero, Finset.sum_empty]
    | insert j s hj ih =>
      intro h
      have hs : Integrable (fun ω => ∑ k ∈ s, (Pi.single k (d ω k) : Fin n → ℝ)) P :=
        integrable_finsetSum _ (fun k _ => hsk k)
      have e : h.toL1 _ = (hsk j).toL1 _ + hs.toL1 _ := by
        rw [← Integrable.toL1_add]
        congr 1
        funext ω
        rw [Finset.sum_insert hj]; rfl
      rw [e, map_add, hterm, ih hs, Finset.sum_insert hj]
  have hdeq : d = fun ω => ∑ k, (Pi.single k (d ω k) : Fin n → ℝ) := by
    funext ω; exact (Finset.univ_sum_single (d ω)).symm
  have h := key Finset.univ (hdeq ▸ hd)
  have e2 : hd.toL1 d = (hdeq ▸ hd).toL1 (fun ω => ∑ k, (Pi.single k (d ω k) : Fin n → ℝ)) := by
    congr 1
  rw [e2, h, ← integral_finsetSum _ (fun k _ => hθint k)]

theorem nl1_clm_sum {n : ℕ} (α : (Fin n → ℝ) →L[ℝ] ℝ) (v : Fin n → ℝ) :
    α v = ∑ i, v i * α (Pi.single i 1) := by
  have hv : v = ∑ i, v i • (Pi.single i (1 : ℝ) : Fin n → ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp [map_sum, map_smul]

theorem nl1_superdiff_nonempty {n : ℕ} (f : (Fin n → ℝ) → ℝ) (hf : ConcaveOn ℝ Set.univ f)
    (y : Fin n → ℝ) : ∃ θ, θ ∈ superdiff f y := by
  have hcont : Continuous f := hf.locallyLipschitz.continuous
  set S : Set ((Fin n → ℝ) × ℝ) := {p | p.2 < f p.1} with hS
  have hSo : IsOpen S := isOpen_lt continuous_snd (hcont.comp continuous_fst)
  have hSc : Convex ℝ S := by
    intro p hp q hq s t hs ht hst
    simp only [hS, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul] at hp hq ⊢
    have h1 := hf.2 (Set.mem_univ p.1) (Set.mem_univ q.1) hs ht hst
    have h2 : s * p.2 + t * q.2 < s * f p.1 + t * f q.1 := by
      rcases hs.lt_or_eq with hs' | hs'
      · nlinarith [mul_lt_mul_of_pos_left hp hs', mul_le_mul_of_nonneg_left hq.le ht]
      · have ht' : 0 < t := by rw [← hs'] at hst; linarith
        nlinarith [mul_lt_mul_of_pos_left hq ht', mul_le_mul_of_nonneg_left hp.le hs]
    simp only [smul_eq_mul] at h1
    linarith
  have hy : (y, f y) ∉ S := by simp [hS]
  obtain ⟨ψ, hψ⟩ := geometric_hahn_banach_open_point hSc hSo hy
  set β : ℝ := ψ ((0 : Fin n → ℝ), (1 : ℝ)) with hβdef
  have hsplit : ∀ (x : Fin n → ℝ) (r : ℝ), ψ (x, r) = ψ (x, 0) + r * β := by
    intro x r
    have : (x, r) = (x, (0 : ℝ)) + r • ((0 : Fin n → ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [this, map_add, map_smul, smul_eq_mul]
  have hβ : 0 < β := by
    have := hψ (y, f y - 1) (by simp [hS])
    rw [hsplit, hsplit y (f y)] at this
    linarith
  set α : (Fin n → ℝ) →L[ℝ] ℝ := ψ.comp (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ) with hαdef
  have hα : ∀ x, α x = ψ (x, 0) := fun x => rfl
  refine ⟨fun i => -α (Pi.single i 1) / β, fun x => ?_⟩
  have hkey : β * (f x - f y) ≤ α y - α x := by
    refine le_of_forall_pos_lt_add (fun ε hε => ?_)
    have := hψ (x, f x - ε / β) (by
      simp only [hS, Set.mem_ofPred_eq]
      have : 0 < ε / β := div_pos hε hβ
      linarith)
    rw [hsplit, hsplit y (f y), ← hα, ← hα] at this
    have e : (f x - ε / β) * β = f x * β - ε := by field_simp
    nlinarith
  have hsum : ∑ i, (-α (Pi.single i 1) / β) * (x i - y i) = (α y - α x) / β := by
    have h1 : α x - α y = ∑ i, (x i - y i) * α (Pi.single i 1) := by
      rw [← map_sub, nl1_clm_sum α (x - y)]
      simp
    rw [show α y - α x = -(α x - α y) by ring, h1, neg_div, Finset.sum_div,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  rw [hsum]
  have : f x - f y ≤ (α y - α x) / β := by
    rw [le_div_iff₀ hβ]; linarith
  linarith

theorem nl1_lip_one {n : ℕ} (f : (Fin n → ℝ) → ℝ) (hf : ConcaveOn ℝ Set.univ f) (c : ℝ)
    (hc : ∀ y (θ : Fin n → ℝ), θ ∈ superdiff f y → ‖θ‖ ≤ c) (y y' : Fin n → ℝ) :
    f y' - f y ≤ n * c * ‖y' - y‖ := by
  obtain ⟨θ, hθ⟩ := nl1_superdiff_nonempty f hf y
  have h1 := hθ y'
  have h2 : ∑ i, θ i * (y' i - y i) ≤ ∑ _i : Fin n, c * ‖y' - y‖ :=
    Finset.sum_le_sum fun i _ => by
      have a := (norm_le_pi_norm θ i).trans (hc y θ hθ)
      have b := norm_le_pi_norm (y' - y) i
      rw [Real.norm_eq_abs] at a b
      simp only [Pi.sub_apply] at b
      calc θ i * (y' i - y i) ≤ |θ i| * |y' i - y i| := by
            rw [← abs_mul]; exact le_abs_self _
        _ ≤ c * ‖y' - y‖ := mul_le_mul a b (abs_nonneg _) (le_trans (abs_nonneg _) a)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  linarith

theorem nl1_lip {n : ℕ} (f : (Fin n → ℝ) → ℝ) (hf : ConcaveOn ℝ Set.univ f) (c : ℝ)
    (hc : ∀ y (θ : Fin n → ℝ), θ ∈ superdiff f y → ‖θ‖ ≤ c) (y y' : Fin n → ℝ) :
    |f y' - f y| ≤ n * c * ‖y' - y‖ := by
  rw [abs_le]
  constructor
  · have := nl1_lip_one f hf c hc y' y
    rw [norm_sub_rev] at this
    linarith
  · exact nl1_lip_one f hf c hc y y'

set_option linter.unusedSectionVars false

section L1part
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}

theorem nl1_comp_integrable (f : (Fin n → ℝ) → ℝ) (hfc : Continuous f) (K : ℝ)
    (hK : ∀ y y' : Fin n → ℝ, |f y' - f y| ≤ K * ‖y' - y‖)
    {g : Ω → Fin n → ℝ} (hg : Integrable g P) : Integrable (fun ω => f (g ω)) P := by
  refine Integrable.mono' ((integrable_const |f 0|).add (hg.norm.const_mul K))
    (hfc.comp_aestronglyMeasurable hg.1) (ae_of_all _ (fun ω => ?_))
  have := hK 0 (g ω)
  rw [sub_zero] at this
  simp only [Real.norm_eq_abs, Pi.add_apply]
  have := abs_sub_abs_le_abs_sub (f (g ω)) (f 0)
  linarith

theorem nl1_coord_integrable {g : Ω → Fin n → ℝ} (hg : Integrable g P) (k : Fin n) :
    Integrable (fun ω => g ω k) P := by
  simpa using (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k).integrable_comp hg

theorem nl1_coord_memLp {θ : Ω → Fin n → ℝ} (hθ : MemLp θ ⊤ P) (k : Fin n) :
    MemLp (fun ω => θ ω k) ⊤ P :=
  MemLp.of_le hθ ((continuous_apply k).comp_aestronglyMeasurable hθ.1)
    (ae_of_all _ (fun ω => norm_le_pi_norm (θ ω) k))

theorem nl1_dot_integrable {θ g : Ω → Fin n → ℝ} (hθ : MemLp θ ⊤ P) (hg : Integrable g P) :
    Integrable (fun ω => ∑ k, θ ω k * g ω k) P :=
  integrable_finsetSum _ (fun k _ =>
    (nl1_coord_memLp hθ k).integrable_mul (memLp_one_iff_integrable.2 (nl1_coord_integrable hg k)))

/-- the expected value functional on L¹ -/
noncomputable def nl1F (f : (Fin n → ℝ) → ℝ) (v : Lp (Fin n → ℝ) 1 P) : ℝ := ∫ ω, f (v ω) ∂P

theorem nl1F_lip (f : (Fin n → ℝ) → ℝ) (hfc : Continuous f) (K : ℝ)
    (hK : ∀ y y' : Fin n → ℝ, |f y' - f y| ≤ K * ‖y' - y‖) (v w : Lp (Fin n → ℝ) 1 P) :
    |nl1F f v - nl1F f w| ≤ K * ‖v - w‖ := by
  have hv := nl1_comp_integrable f hfc K hK (L1.integrable_coeFn v)
  have hw := nl1_comp_integrable f hfc K hK (L1.integrable_coeFn w)
  unfold nl1F
  rw [← integral_sub hv hw, L1.norm_eq_integral_norm, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono_ae (hv.sub hw).abs
    ((L1.integrable_coeFn (v - w)).norm.const_mul K) ?_)
  filter_upwards [Lp.coeFn_sub v w] with ω hω
  rw [hω, Pi.sub_apply]
  exact hK (w ω) (v ω)

theorem nl1F_cont (f : (Fin n → ℝ) → ℝ) (hfc : Continuous f) (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ y y' : Fin n → ℝ, |f y' - f y| ≤ K * ‖y' - y‖) :
    Continuous (nl1F (P := P) f) := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨K, hK0⟩) (fun v w => ?_)).continuous
  rw [Real.dist_eq, dist_eq_norm]
  exact nl1F_lip f hfc K hK v w

end L1part

section Sep
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}

theorem nl1F_concave (f : (Fin n → ℝ) → ℝ) (hf : ConcaveOn ℝ Set.univ f) (K : ℝ)
    (hK : ∀ y y' : Fin n → ℝ, |f y' - f y| ≤ K * ‖y' - y‖)
    (a b : Lp (Fin n → ℝ) 1 P) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    s * nl1F f a + t * nl1F f b ≤ nl1F f (s • a + t • b) := by
  have hfc : Continuous f := hf.locallyLipschitz.continuous
  have ha := nl1_comp_integrable f hfc K hK (L1.integrable_coeFn a)
  have hb := nl1_comp_integrable f hfc K hK (L1.integrable_coeFn b)
  have hab := nl1_comp_integrable f hfc K hK (L1.integrable_coeFn (s • a + t • b))
  unfold nl1F
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (ha.const_mul s) (hb.const_mul t)]
  refine integral_mono_ae ((ha.const_mul s).add (hb.const_mul t)) hab ?_
  filter_upwards [Lp.coeFn_add (s • a) (t • b), Lp.coeFn_smul s a, Lp.coeFn_smul t b]
    with ω h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3]
  have := hf.2 (Set.mem_univ (a ω)) (Set.mem_univ (b ω)) hs ht hst
  simpa [smul_eq_mul] using this

/-- The separation step: a continuous linear functional on `L¹` dominating the increments of the
expected value and nonpositive on admissible directions. -/
theorem nl1_separation {𝒵 : Type*} [AddCommGroup 𝒵] [Module ℝ 𝒵]
    (φ : 𝒵 → Ω → Fin n → ℝ) (hφ_int : ∀ z, Integrable (φ z) P)
    (hφ_conc : ∀ᵐ ω ∂P, ConcaveOn ℝ Set.univ (fun z => φ z ω))
    (f : (Fin n → ℝ) → ℝ) (hf : ConcaveOn ℝ Set.univ f) (hfm : Monotone f)
    (K : ℝ) (hK0 : 0 ≤ K) (hK : ∀ y y' : Fin n → ℝ, |f y' - f y| ≤ K * ‖y' - y‖)
    (Z : Set 𝒵) (hZ : Convex ℝ Z) (zhat : 𝒵) (hzhat : zhat ∈ Z)
    (hopt : ∀ z ∈ Z, (∫ ω, f (φ z ω) ∂P) ≤ ∫ ω, f (φ zhat ω) ∂P) :
    ∃ ℓ : Lp (Fin n → ℝ) 1 P →L[ℝ] ℝ,
      (∀ d, nl1F f ((hφ_int zhat).toL1 (φ zhat) + d) - nl1F f ((hφ_int zhat).toL1 (φ zhat))
        ≤ ℓ d) ∧
      (∀ d, (∃ z ∈ Z, (fun ω => ((hφ_int zhat).toL1 (φ zhat) + d) ω) ≤ᵐ[P] φ z) → ℓ d ≤ 0) := by
  classical
  have hfc : Continuous f := hf.locallyLipschitz.continuous
  set y : Lp (Fin n → ℝ) 1 P := (hφ_int zhat).toL1 (φ zhat) with hydef
  have hFy : nl1F f y = ∫ ω, f (φ zhat ω) ∂P := by
    unfold nl1F
    refine integral_congr_ae ?_
    filter_upwards [(hφ_int zhat).coeFn_toL1] with ω hω
    rw [hω]
  have hFc := nl1F_cont (P := P) f hfc K hK0 hK
  set H : Set (Lp (Fin n → ℝ) 1 P × ℝ) := {p | p.2 < nl1F f (y + p.1) - nl1F f y} with hHdef
  set B : Set (Lp (Fin n → ℝ) 1 P × ℝ) :=
    {p | (∃ z ∈ Z, (fun ω => (y + p.1) ω) ≤ᵐ[P] φ z) ∧ 0 ≤ p.2} with hBdef
  have hHo : IsOpen H := isOpen_lt continuous_snd
    ((hFc.comp (continuous_const.add continuous_fst)).sub continuous_const)
  have hHc : Convex ℝ H := by
    intro p hp q hq s t hs ht hst
    simp only [hHdef, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul] at hp hq ⊢
    have e : y + (s • p.1 + t • q.1) = s • (y + p.1) + t • (y + q.1) := by
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hst, one_smul]
    rw [e]
    have h1 := nl1F_concave f hf K hK (y + p.1) (y + q.1) s t hs ht hst
    have h2 : s * p.2 + t * q.2 < s * (nl1F f (y + p.1) - nl1F f y) +
        t * (nl1F f (y + q.1) - nl1F f y) := by
      rcases hs.lt_or_eq with hs' | hs'
      · nlinarith [mul_lt_mul_of_pos_left hp hs', mul_le_mul_of_nonneg_left hq.le ht]
      · have ht' : 0 < t := by rw [← hs'] at hst; linarith
        nlinarith [mul_lt_mul_of_pos_left hq ht', mul_le_mul_of_nonneg_left hp.le hs]
    have e2 : nl1F f y = s * nl1F f y + t * nl1F f y := by rw [← add_mul, hst, one_mul]
    linarith
  have hBc : Convex ℝ B := by
    rintro p ⟨⟨z1, hz1, h1⟩, hp⟩ q ⟨⟨z2, hz2, h2⟩, hq⟩ s t hs ht hst
    refine ⟨⟨s • z1 + t • z2, hZ hz1 hz2 hs ht hst, ?_⟩, ?_⟩
    · have e : y + (s • p + t • q).1 = s • (y + p.1) + t • (y + q.1) := by
        simp only [Prod.fst_add, Prod.smul_fst]
        rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hst, one_smul]
      rw [e]
      filter_upwards [Lp.coeFn_add (s • (y + p.1)) (t • (y + q.1)), Lp.coeFn_smul s (y + p.1),
        Lp.coeFn_smul t (y + q.1), h1, h2, hφ_conc] with ω e1 e2 e3 g1 g2 hc
      rw [e1, Pi.add_apply, e2, e3, Pi.smul_apply, Pi.smul_apply]
      calc s • (y + p.1) ω + t • (y + q.1) ω ≤ s • φ z1 ω + t • φ z2 ω :=
            add_le_add (smul_le_smul_of_nonneg_left g1 hs) (smul_le_smul_of_nonneg_left g2 ht)
        _ ≤ φ (s • z1 + t • z2) ω := hc.2 (Set.mem_univ z1) (Set.mem_univ z2) hs ht hst
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      positivity
  have hdisj : Disjoint H B := by
    rw [Set.disjoint_left]
    rintro p hpH ⟨⟨z, hz, hle⟩, hp2⟩
    simp only [hHdef, Set.mem_ofPred_eq] at hpH
    have hI := nl1_comp_integrable f hfc K hK (L1.integrable_coeFn (y + p.1))
    have h1 : nl1F f (y + p.1) ≤ ∫ ω, f (φ z ω) ∂P :=
      integral_mono_ae hI (nl1_comp_integrable f hfc K hK (hφ_int z))
        (hle.mono (fun ω hω => hfm hω))
    have h2 := hopt z hz
    linarith
  obtain ⟨Ψ, u, hH, hB⟩ := geometric_hahn_banach_open hHc hHo hBc hdisj
  set β : ℝ := Ψ ((0 : Lp (Fin n → ℝ) 1 P), (1 : ℝ)) with hβdef
  set α : Lp (Fin n → ℝ) 1 P →L[ℝ] ℝ := Ψ.comp (ContinuousLinearMap.inl ℝ _ ℝ) with hαdef
  have hsplit : ∀ d (r : ℝ), Ψ (d, r) = α d + r * β := by
    intro d r
    have : (d, r) = (d, (0 : ℝ)) + r • ((0 : Lp (Fin n → ℝ) 1 P), (1 : ℝ)) := by
      ext <;> simp
    rw [this, map_add, map_smul, smul_eq_mul]
    rfl
  have h00 : ((0 : Lp (Fin n → ℝ) 1 P), (0 : ℝ)) ∈ B := by
    refine ⟨⟨zhat, hzhat, ?_⟩, le_rfl⟩
    rw [add_zero]
    filter_upwards [(hφ_int zhat).coeFn_toL1] with ω hω
    rw [hω]
  have hu0 : u ≤ 0 := by
    have := hB _ h00
    rw [show ((0 : Lp (Fin n → ℝ) 1 P), (0 : ℝ)) = 0 from rfl, map_zero] at this
    exact this
  have hneg : ∀ ε > 0, -ε * β < u := by
    intro ε hε
    have hm : ((0 : Lp (Fin n → ℝ) 1 P), -ε) ∈ H := by
      simp only [hHdef, Set.mem_ofPred_eq, add_zero, sub_self]
      linarith
    have := hH _ hm
    rw [hsplit, map_zero, zero_add] at this
    exact this
  have hβ : 0 < β := by
    have := hneg 1 one_pos
    linarith
  have hu : u = 0 := by
    refine le_antisymm hu0 ?_
    by_contra hlt
    push Not at hlt
    have := hneg (-u / (2 * β)) (div_pos (by linarith) (by linarith))
    have e : -(-u / (2 * β)) * β = u / 2 := by field_simp
    linarith
  refine ⟨(-(1 / β)) • α, fun d => ?_, fun d hd => ?_⟩
  · simp only [ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul]
    have hkey : β * (nl1F f (y + d) - nl1F f y) ≤ -α d := by
      refine le_of_forall_pos_lt_add (fun ε hε => ?_)
      have hm : (d, nl1F f (y + d) - nl1F f y - ε / β) ∈ H := by
        simp only [hHdef, Set.mem_ofPred_eq]
        have : 0 < ε / β := div_pos hε hβ
        linarith
      have := hH _ hm
      rw [hsplit, hu] at this
      have e : (nl1F f (y + d) - nl1F f y - ε / β) * β =
          β * (nl1F f (y + d) - nl1F f y) - ε := by field_simp
      linarith
    have : nl1F f (y + d) - nl1F f y ≤ -α d / β := by
      rw [le_div_iff₀ hβ]; linarith
    calc nl1F f (y + d) - nl1F f y ≤ -α d / β := this
      _ = -(1 / β) * α d := by ring
  · simp only [ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul]
    have := hB (d, 0) ⟨hd, le_rfl⟩
    rw [hsplit, hu, zero_mul, add_zero] at this
    have h1 : 0 ≤ 1 / β := by positivity
    nlinarith

end Sep

theorem solution
    {Ω 𝒵 : Type*} [MeasurableSpace Ω]
    [AddCommGroup 𝒵] [Module ℝ 𝒵] [TopologicalSpace 𝒵]
    [IsTopologicalAddGroup 𝒵] [ContinuousSMul ℝ 𝒵]
    [LocallyConvexSpace ℝ 𝒵] [T2Space 𝒵]
    [TopologicalSpace.SeparableSpace 𝒵]
    (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ)
    (φ : 𝒵 → Ω → Fin n → ℝ)
    (hφ_int : ∀ z, Integrable (φ z) P)
    (hφ_cont : ∀ z₀, Tendsto
      (fun z => ∫ ω, ‖φ z ω - φ z₀ ω‖ ∂P) (nhds z₀) (nhds 0))
    (hφ_sample : ∀ᵐ ω ∂P,
      ConcaveOn ℝ Set.univ (fun z => φ z ω) ∧
      Continuous (fun z => φ z ω))
    (f : (Fin n → ℝ) → ℝ)
    (hf_concave : ConcaveOn ℝ Set.univ f)
    (hf_monotone : Monotone f)
    (hf_bound : ∃ c : ℝ, 0 ≤ c ∧
      ∀ y (θ : Fin n → ℝ), θ ∈ superdiff f y → ‖θ‖ ≤ c)
    (Z : Set 𝒵) (hZ : Convex ℝ Z) (zhat : 𝒵) (hzhat : zhat ∈ Z) :
    (∀ z ∈ Z,
      (∫ ω, f (φ z ω) ∂P) ≤ ∫ ω, f (φ zhat ω) ∂P) ↔
    ∃ θ : Ω → Fin n → ℝ,
      MemLp θ ⊤ P ∧
      (∀ᵐ ω ∂P, θ ω ∈ superdiff f (φ zhat ω)) ∧
      ∀ z ∈ Z,
        (∫ ω, ∑ i : Fin n, θ ω i * φ z ω i ∂P) ≤
          ∫ ω, ∑ i : Fin n, θ ω i * φ zhat ω i ∂P := by
  obtain ⟨c, hc0, hc⟩ := hf_bound
  have hfc : Continuous f := hf_concave.locallyLipschitz.continuous
  have hK0 : 0 ≤ (n : ℝ) * c := by positivity
  have hK : ∀ y y' : Fin n → ℝ, |f y' - f y| ≤ (n * c) * ‖y' - y‖ :=
    nl1_lip f hf_concave c hc
  have hφconc : ∀ᵐ ω ∂P, ConcaveOn ℝ Set.univ (fun z => φ z ω) :=
    hφ_sample.mono (fun ω h => h.1)
  constructor
  · intro hopt
    obtain ⟨ℓ, hℓ1, hℓ2⟩ := nl1_separation φ hφ_int hφconc f hf_concave hf_monotone
      (n * c) hK0 hK Z hZ zhat hzhat hopt
    obtain ⟨θ, hθmem, hθrep⟩ := nlB_L1_dual_rep P n ℓ
    set y : Lp (Fin n → ℝ) 1 P := (hφ_int zhat).toL1 (φ zhat) with hydef
    have hq : ∀ q : Fin n → ℝ, ∀ᵐ ω ∂P,
        f q - f (φ zhat ω) ≤ ∑ k, θ ω k * (q k - φ zhat ω k) := by
      intro q
      have hIq : Integrable (fun ω => q - φ zhat ω) P := (integrable_const q).sub (hφ_int zhat)
      have hI1 : Integrable (fun ω => f q - f (φ zhat ω)) P :=
        (integrable_const _).sub (nl1_comp_integrable f hfc _ hK (hφ_int zhat))
      have hI2 : Integrable (fun ω => ∑ k, θ ω k * (q k - φ zhat ω k)) P := by
        simpa using nl1_dot_integrable hθmem hIq
      refine ae_le_of_forall_setIntegral_le hI1 hI2 (fun A hA _ => ?_)
      set d : Ω → Fin n → ℝ := A.indicator (fun ω => q - φ zhat ω) with hddef
      have hd : Integrable d P := hIq.indicator hA
      have h1 := hℓ1 (hd.toL1 d)
      rw [hθrep d hd] at h1
      have hL : nl1F f (y + hd.toL1 d) - nl1F f y = ∫ ω in A, (f q - f (φ zhat ω)) ∂P := by
        rw [← integral_indicator hA]
        unfold nl1F
        rw [← integral_sub (nl1_comp_integrable f hfc _ hK (L1.integrable_coeFn (y + hd.toL1 d)))
          (nl1_comp_integrable f hfc _ hK (L1.integrable_coeFn y))]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add y (hd.toL1 d), (hφ_int zhat).coeFn_toL1, hd.coeFn_toL1]
          with ω e1 e2 e3
        rw [e1, Pi.add_apply, e2, e3]
        by_cases hω : ω ∈ A
        · simp [d, hω]
        · simp [d, hω]
      have hR : (∫ ω, ∑ k, θ ω k * d ω k ∂P) =
          ∫ ω in A, ∑ k, θ ω k * (q k - φ zhat ω k) ∂P := by
        rw [← integral_indicator hA]
        congr 1
        funext ω
        by_cases hω : ω ∈ A
        · simp [d, hω]
        · simp [d, hω]
      linarith
    obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Fin n → ℝ)
    have : Countable D := hDc.to_subtype
    have hall : ∀ᵐ ω ∂P, ∀ q : D,
        f q - f (φ zhat ω) ≤ ∑ k, θ ω k * ((q : Fin n → ℝ) k - φ zhat ω k) :=
      ae_all_iff.2 (fun q => hq q)
    have hsd : ∀ᵐ ω ∂P, θ ω ∈ superdiff f (φ zhat ω) := by
      filter_upwards [hall] with ω hω
      intro y'
      have hcl : IsClosed {q : Fin n → ℝ |
          f q - f (φ zhat ω) ≤ ∑ k, θ ω k * (q k - φ zhat ω k)} :=
        isClosed_le (hfc.sub continuous_const) (continuous_finset_sum _
          (fun k _ => continuous_const.mul ((continuous_apply k).sub continuous_const)))
      have hsub : D ⊆ {q : Fin n → ℝ |
          f q - f (φ zhat ω) ≤ ∑ k, θ ω k * (q k - φ zhat ω k)} :=
        fun q hqD => hω ⟨q, hqD⟩
      have hcm := closure_minimal hsub hcl
      rw [hDd.closure_eq] at hcm
      have h := hcm (Set.mem_univ y')
      simp only [Set.mem_ofPred_eq] at h
      linarith
    refine ⟨θ, hθmem, hsd, fun z hz => ?_⟩
    have hd : Integrable (fun ω => φ z ω - φ zhat ω) P := (hφ_int z).sub (hφ_int zhat)
    have h2 := hℓ2 (hd.toL1 _) ⟨z, hz, by
      filter_upwards [Lp.coeFn_add y (hd.toL1 _), (hφ_int zhat).coeFn_toL1, hd.coeFn_toL1]
        with ω e1 e2 e3
      rw [e1, Pi.add_apply, e2, e3]
      simp⟩
    rw [hθrep _ hd] at h2
    have e : (∫ ω, ∑ k, θ ω k * (φ z ω - φ zhat ω) k ∂P) =
        (∫ ω, ∑ k, θ ω k * φ z ω k ∂P) - ∫ ω, ∑ k, θ ω k * φ zhat ω k ∂P := by
      rw [← integral_sub (nl1_dot_integrable hθmem (hφ_int z))
        (nl1_dot_integrable hθmem (hφ_int zhat))]
      congr 1
      funext ω
      simp [mul_sub, Finset.sum_sub_distrib]
    linarith
  · rintro ⟨θ, hθmem, hsd, hlin⟩ z hz
    have hA := nl1_dot_integrable hθmem (hφ_int z)
    have hB := nl1_dot_integrable hθmem (hφ_int zhat)
    have hfz := nl1_comp_integrable f hfc _ hK (hφ_int z)
    have hfzh := nl1_comp_integrable f hfc _ hK (hφ_int zhat)
    have h1 : ∀ᵐ ω ∂P, f (φ z ω) ≤ f (φ zhat ω) +
        ((∑ k, θ ω k * φ z ω k) - ∑ k, θ ω k * φ zhat ω k) := by
      filter_upwards [hsd] with ω hω
      have := hω (φ z ω)
      simp only [mul_sub, Finset.sum_sub_distrib] at this
      linarith
    have h2 : (∫ ω, f (φ z ω) ∂P) ≤ ∫ ω, (f (φ zhat ω) +
        ((∑ k, θ ω k * φ z ω k) - ∑ k, θ ω k * φ zhat ω k)) ∂P :=
      integral_mono_ae hfz (hfzh.add (hA.sub hB)) h1
    have hAB : Integrable (fun ω => (∑ k, θ ω k * φ z ω k) - ∑ k, θ ω k * φ zhat ω k) P :=
      hA.sub hB
    rw [integral_add hfzh hAB, integral_sub hA hB] at h2
    have h3 := hlin z hz
    linarith
