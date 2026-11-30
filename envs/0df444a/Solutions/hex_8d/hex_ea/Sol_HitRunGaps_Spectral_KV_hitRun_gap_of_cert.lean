-- Prove2me | solution 1 for HitRunGaps.Spectral.KV.hitRun_gap_of_cert
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:20:05.99071+00:00
-- url     : https://prove2.me/submissions/846a6a46-4147-4f1d-90dc-b595ad794107

import Definitions.hex_21.hex_ab.Def_HitRunGaps_Spectral_KV_Cert
import Theorems.hex_d2.hex_05.Thm_HitRunGaps_Spectral_KV_chord_lemma
import Theorems.hex_67.hex_fd.Thm_HitRunGaps_Spectral_KV_sphere_moments

open MeasureTheory Filter
open scoped Topology ENNReal

noncomputable section

namespace KVAux_gap
open HitRunGaps.Spectral HitRunGaps.Spectral.KV

variable {n : ℕ}

lemma vol_ne_zero {K : Set (Space n)} (hopen : IsOpen K) (hne : K.Nonempty) : volume K ≠ 0 :=
  hopen.measure_ne_zero volume hne

lemma vol_ne_top {K : Set (Space n)} (hbdd : Bornology.IsBounded K) : volume K ≠ ⊤ :=
  hbdd.measure_lt_top.ne

lemma isProb {K : Set (Space n)} (hopen : IsOpen K) (hbdd : Bornology.IsBounded K)
    (hne : K.Nonempty) : IsProbabilityMeasure (uniform K) := by
  constructor
  simp only [uniform, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (vol_ne_zero hopen hne) (vol_ne_top hbdd)

lemma inner_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α} (F G : Lp ℝ 2 μ) :
    inner ℝ F G = ∫ x, F x * G x ∂μ := by
  rw [L2.inner_def]; congr 1; ext x; simp [mul_comm]

lemma norm_sq_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α} (F : Lp ℝ 2 μ) :
    ‖F‖ ^ 2 = ∫ x, F x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_integral]; congr 1; ext x; ring

lemma inner_toLp {α : Type*} [MeasurableSpace α] {μ : Measure α} (F : Lp ℝ 2 μ) {h : α → ℝ}
    (hh : MemLp h 2 μ) : inner ℝ F hh.toLp = ∫ x, F x * h x ∂μ := by
  rw [inner_eq_integral]; apply integral_congr_ae
  filter_upwards [hh.coeFn_toLp] with x hx; rw [hx]

lemma norm_toLp_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {h : α → ℝ}
    (hh : MemLp h 2 μ) : ‖hh.toLp‖ ^ 2 = ∫ x, h x ^ 2 ∂μ := by
  rw [norm_sq_eq_integral]; apply integral_congr_ae
  filter_upwards [hh.coeFn_toLp] with x hx; rw [hx]

lemma test_add {K : Set (Space n)} {φ ψ : Space n → ℝ} (h1 : HunterPDE.Shared.IsTestFunction K φ)
    (h2 : HunterPDE.Shared.IsTestFunction K ψ) : HunterPDE.Shared.IsTestFunction K (φ + ψ) :=
  ⟨h1.1.add h2.1, h1.2.1.add h2.2.1,
    ((closure_mono (Function.support_add _ _)).trans closure_union.subset).trans
      (Set.union_subset h1.2.2 h2.2.2)⟩

lemma test_const_mul {K : Set (Space n)} {φ : Space n → ℝ} (h : HunterPDE.Shared.IsTestFunction K φ)
    (c : ℝ) : HunterPDE.Shared.IsTestFunction K (fun x => c * φ x) :=
  ⟨contDiff_const.mul h.1, HasCompactSupport.mul_left (f := fun _ => c) h.2.1,
    (tsupport_mul_subset_right (f := fun _ => c)).trans h.2.2⟩

lemma test_zero (K : Set (Space n)) : HunterPDE.Shared.IsTestFunction K (0 : Space n → ℝ) :=
  ⟨contDiff_const, HasCompactSupport.zero, by simp⟩

lemma test_sum {K : Set (Space n)} {ι : Type*} (s : Finset ι) (φ : ι → Space n → ℝ)
    (h : ∀ i, HunterPDE.Shared.IsTestFunction K (φ i)) :
    HunterPDE.Shared.IsTestFunction K (∑ i ∈ s, φ i) :=
  Finset.sum_induction _ _ (fun _ _ ha hb => test_add ha hb) (test_zero K) (fun i _ => h i)

lemma clm_apply_eq_sum (L : Space n →L[ℝ] ℝ) (θ : Space n) :
    L θ = ∑ j, θ j * L (EuclideanSpace.single j 1) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr θ]
  simp [map_sum, map_smul, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]

lemma tendsto_eLpNorm_finsum {α ι : Type*} [MeasurableSpace α] {μ : Measure α} (s : Finset ι)
    (F : ℕ → ι → α → ℝ) (hF : ∀ k i, AEStronglyMeasurable (F k i) μ)
    (h : ∀ i, Tendsto (fun k => eLpNorm (F k i) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (fun x => ∑ i ∈ s, F k i x) 2 μ) atTop (𝓝 0) := by
  have hsum : Tendsto (fun k => ∑ i ∈ s, eLpNorm (F k i) 2 μ) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum s (fun i _ => h i)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) (fun k => ?_)
  have : (fun x => ∑ i ∈ s, F k i x) = ∑ i ∈ s, F k i := by ext x; simp [Finset.sum_apply]
  rw [this]; exact eLpNorm_sum_le (fun i _ => hF k i) (by norm_num)

lemma tendsto_eLpNorm_const_mul {α : Type*} [MeasurableSpace α] {μ : Measure α} (c : ℝ)
    (F : ℕ → α → ℝ) (h : Tendsto (fun k => eLpNorm (F k) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (fun x => c * F k x) 2 μ) atTop (𝓝 0) := by
  have : ∀ k, eLpNorm (fun x => c * F k x) 2 μ = ‖c‖ₑ * eLpNorm (F k) 2 μ := fun k => by
    rw [← eLpNorm_const_smul]; rfl
  simp_rw [this]
  simpa using ENNReal.Tendsto.const_mul h (Or.inr enorm_ne_top)

lemma dir_bound {K : Set (Space n)} (hopen : IsOpen K) (hbdd : Bornology.IsBounded K)
    (hconv : Convex ℝ K) (hne : K.Nonempty) (f : Lp ℝ 2 (uniform K))
    (u : Fin n → Fin n → Space n → ℝ) (hum : ∀ i j, StronglyMeasurable (u i j))
    (hu : ∀ i j, MemLp (u i j) 2 (uniform K))
    (φ : ℕ → Fin n → Space n → ℝ) (hφ : ∀ k i, HunterPDE.Shared.IsTestFunction K (φ k i))
    (hlim : ∀ i j, Tendsto (fun k => eLpNorm
      (fun x => HunterPDE.Shared.partialDeriv (φ k i) j x - u i j x) 2 (uniform K)) atTop (𝓝 0))
    {θ : Space n} (hθ : ‖θ‖ = 1) (w : Fin n → ℝ) :
    ENNReal.ofReal ((∫ x, f x * (∑ i, ∑ j, w i * θ j * u i j x) ∂uniform K) ^ 2) ≤
      2 * chordForm K θ f *
        ENNReal.ofReal (∫ x, (∑ i, ∑ j, w i * θ j * u i j x) ^ 2 ∂uniform K) := by
  have := isProb hopen hbdd hne
  set g : Space n → ℝ := fun x => ∑ i, ∑ j, w i * θ j * u i j x with hg
  let ψ : ℕ → Space n → ℝ := fun k => ∑ i, (fun x => w i * φ k i x)
  have hψ : ∀ k, HunterPDE.Shared.IsTestFunction K (ψ k) := fun k =>
    test_sum _ _ (fun i => test_const_mul (hφ k i) (w i))
  let h : ℕ → Space n → ℝ := fun k x => fderiv ℝ (ψ k) x θ
  have hdiff : ∀ k i, Differentiable ℝ (φ k i) := fun k i =>
    (hφ k i).1.differentiable (by simp)
  have hh_eq : ∀ k x, h k x = ∑ i, ∑ j, w i * θ j * HunterPDE.Shared.partialDeriv (φ k i) j x := by
    intro k x
    have hd : HasFDerivAt (ψ k) (∑ i, w i • fderiv ℝ (φ k i) x) x :=
      HasFDerivAt.sum (fun i _ => ((hdiff k i) x).hasFDerivAt.const_mul (w i))
    simp only [h, hd.fderiv, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [clm_apply_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [HunterPDE.Shared.partialDeriv]; ring
  have hcontpd : ∀ k i j, Continuous (HunterPDE.Shared.partialDeriv (φ k i) j) := fun k i j =>
    ((hφ k i).1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hmemh : ∀ k, MemLp (h k) 2 (uniform K) := fun k =>
    Continuous.memLp_of_hasCompactSupport
      (((hψ k).1.continuous_fderiv (by simp)).clm_apply continuous_const)
      (((hψ k).2.1.fderiv ℝ).comp_left (g := fun L : Space n →L[ℝ] ℝ => L θ) (by simp))
  have hmemg : MemLp g 2 (uniform K) :=
    memLp_finsetSum _ (fun i _ => memLp_finsetSum _ (fun j _ => (hu i j).const_mul _))
  have hconvg : Tendsto (fun k => eLpNorm (h k - g) 2 (uniform K)) atTop (𝓝 0) := by
    have : ∀ k, h k - g = fun x => ∑ i, ∑ j,
        w i * θ j * (HunterPDE.Shared.partialDeriv (φ k i) j x - u i j x) := by
      intro k; ext x
      simp only [Pi.sub_apply, hh_eq, g, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    simp_rw [this]
    apply tendsto_eLpNorm_finsum
    · intro k i
      exact (Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
        (((hcontpd k i j).measurable.sub (hum i j).measurable).const_mul _).aestronglyMeasurable)
    · intro i
      apply tendsto_eLpNorm_finsum
      · intro k j
        exact (((hcontpd k i j).measurable.sub (hum i j).measurable).const_mul _).aestronglyMeasurable
      · intro j
        exact tendsto_eLpNorm_const_mul _ _ (hlim i j)
  have hLp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' h hmemh g hmemg).2 hconvg
  have hin : Tendsto (fun k => inner ℝ f ((hmemh k).toLp)) atTop (𝓝 (inner ℝ f hmemg.toLp)) :=
    tendsto_const_nhds.inner hLp
  have hno : Tendsto (fun k => ‖(hmemh k).toLp‖ ^ 2) atTop (𝓝 (‖hmemg.toLp‖ ^ 2)) :=
    ((continuous_norm.tendsto _).comp hLp).pow 2
  rw [← inner_toLp f hmemg, ← norm_toLp_sq hmemg]
  have hk : ∀ k, ENNReal.ofReal ((inner ℝ f (hmemh k).toLp) ^ 2) ≤
      2 * chordForm K θ f * ENNReal.ofReal (‖(hmemh k).toLp‖ ^ 2) := by
    intro k; rw [inner_toLp, norm_toLp_sq]
    exact chord_lemma hopen hbdd hconv hne hθ f (Lp.stronglyMeasurable f).measurable
      (Lp.memLp f) (ψ k) (hψ k)
  by_cases hG : ‖hmemg.toLp‖ = 0
  · rw [norm_eq_zero.1 hG, inner_zero_right]; simp
  · apply le_of_tendsto_of_tendsto' ((ENNReal.continuous_ofReal.tendsto _).comp (hin.pow 2)) ?_ hk
    apply ENNReal.Tendsto.const_mul ((ENNReal.continuous_ofReal.tendsto _).comp hno)
    left; simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity

lemma cert_transfer {K : Set (Space n)} (hopen : IsOpen K) (hbdd : Bornology.IsBounded K)
    (hne : K.Nonempty) {A B : ℝ} (hcert : CertBound K A B) (f : Lp ℝ 2 (uniform K))
    (hf0 : ∫ x, f x ∂uniform K = 0) :
    ∃ u : Fin n → Fin n → Space n → ℝ, (∀ i j, StronglyMeasurable (u i j)) ∧
      (∀ i j, MemLp (u i j) 2 (uniform K)) ∧
      (∃ φ : ℕ → Fin n → Space n → ℝ, (∀ k i, HunterPDE.Shared.IsTestFunction K (φ k i)) ∧
        ∀ i j, Tendsto (fun k => eLpNorm
          (fun x => HunterPDE.Shared.partialDeriv (φ k i) j x - u i j x) 2 (uniform K))
          atTop (𝓝 0)) ∧
      ∫ x, f x ^ 2 ∂uniform K ≤ A * ∫ x, f x * ∑ i, u i i x ∂uniform K ∧
      ∑ i, ∑ j, ∫ x, u i j x ^ 2 ∂uniform K ≤ B * ∫ x, f x * ∑ i, u i i x ∂uniform K ∧
      ∫ x, (∑ i, u i i x) ^ 2 ∂uniform K ≤ ∑ i, ∑ j, ∫ x, u i j x ^ 2 ∂uniform K := by
  have h0 := vol_ne_zero hopen hne
  have ht := vol_ne_top hbdd
  have hcinv : (volume K)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 h0
  have hμ : volume.restrict K = volume K • uniform K := by
    simp only [uniform]; rw [smul_smul, ENNReal.mul_inv_cancel h0 ht, one_smul]
  have hcpos : 0 < (volume K).toReal := ENNReal.toReal_pos h0 ht
  have hint : ∀ F : Space n → ℝ, ∫ x, F x ∂volume.restrict K =
      (volume K).toReal * ∫ x, F x ∂uniform K := by
    intro F; rw [hμ, integral_smul_measure, smul_eq_mul]
  have hae : ∀ {p : Space n → Prop}, (∀ᵐ x ∂volume.restrict K, p x) → ∀ᵐ x ∂uniform K, p x :=
    fun h => Measure.ae_smul_measure h _
  have hf' : MemLp f 2 (volume.restrict K) := by rw [hμ]; exact (Lp.memLp f).smul_measure ht
  set F : L2 K := hf'.toLp with hFdef
  have hFae : (F : Space n → ℝ) =ᵐ[volume.restrict K] f := hf'.coeFn_toLp
  have hcent : centered F := by
    unfold centered; rw [integral_congr_ae hFae, hint, hf0, mul_zero]
  obtain ⟨U, ⟨φ, hφ, hlim⟩, h1, h2, h3⟩ := hcert F hcent
  have htr : (tr U : Space n → ℝ) =ᵐ[volume.restrict K] fun x => ∑ i, U i i x := by
    unfold tr; exact Lp.coeFn_fun_finsetSum _ _
  have eF : ‖F‖ ^ 2 = (volume K).toReal * ∫ x, f x ^ 2 ∂uniform K := by
    rw [norm_sq_eq_integral, ← hint]; apply integral_congr_ae
    filter_upwards [hFae] with x hx; rw [hx]
  have eI : inner ℝ F (tr U) = (volume K).toReal * ∫ x, f x * ∑ i, U i i x ∂uniform K := by
    rw [inner_eq_integral, ← hint]; apply integral_congr_ae
    filter_upwards [hFae, htr] with x hx hy; rw [hx, hy]
  have eU : ∀ i j, ‖U i j‖ ^ 2 = (volume K).toReal * ∫ x, U i j x ^ 2 ∂uniform K := by
    intro i j; rw [norm_sq_eq_integral, ← hint]
  have eT : ‖tr U‖ ^ 2 = (volume K).toReal * ∫ x, (∑ i, U i i x) ^ 2 ∂uniform K := by
    rw [norm_sq_eq_integral, ← hint]; apply integral_congr_ae
    filter_upwards [htr] with x hy; rw [hy]
  have eFr : frob U = (volume K).toReal * ∑ i, ∑ j, ∫ x, U i j x ^ 2 ∂uniform K := by
    unfold frob; simp_rw [eU, Finset.mul_sum]
  rw [eF, eI] at h1; rw [eFr, eI] at h2; rw [eT, eFr] at h3
  refine ⟨fun i j => U i j, fun i j => Lp.stronglyMeasurable _, fun i j => ?_, ⟨φ, hφ, fun i j => ?_⟩,
    ?_, ?_, ?_⟩
  · simp only [uniform]; exact (Lp.memLp _).smul_measure hcinv
  · simp only [uniform]
    simp_rw [eLpNorm_smul_measure_of_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤), smul_eq_mul]
    have hc : ((volume K)⁻¹) ^ (1 / (2 : ℝ≥0∞)).toReal ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) hcinv
    simpa using ENNReal.Tendsto.const_mul (hlim i j) (Or.inr hc)
  · exact le_of_mul_le_mul_left (by linarith) hcpos
  · exact le_of_mul_le_mul_left (by linarith) hcpos
  · exact le_of_mul_le_mul_left h3 hcpos

lemma le_gap {K : Set (Space n)} (form : (Space n → ℝ) → ℝ≥0∞) (M : ℝ) (hM : 0 < M)
    (h : ∀ f : Lp ℝ 2 (uniform K), ∫ x, f x ∂uniform K = 0 → f ≠ 0 →
      ENNReal.ofReal (‖f‖ ^ 2) ≤ ENNReal.ofReal M * form f) :
    ENNReal.ofReal (1 / M) ≤ gap K form := by
  unfold gap
  refine le_iInf fun f => le_iInf fun hf0 => le_iInf fun hfne => ?_
  have hpos : 0 < ‖f‖ ^ 2 := by have := norm_pos_iff.2 hfne; positivity
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact hpos)) (Or.inl ENNReal.ofReal_ne_top)]
  calc ENNReal.ofReal (1 / M) * ENNReal.ofReal (‖f‖ ^ 2)
      ≤ ENNReal.ofReal (1 / M) * (ENNReal.ofReal M * form f) := by gcongr; exact h f hf0 hfne
    _ = form f := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), one_div, inv_mul_cancel₀ hM.ne',
        ENNReal.ofReal_one, one_mul]

lemma amgm_enn {a s lam : ℝ} {E : ℝ≥0∞} (hs : 0 ≤ s) (hl : 0 < lam)
    (h : ENNReal.ofReal (a ^ 2) ≤ 2 * E * ENNReal.ofReal s) :
    ENNReal.ofReal a ≤ ENNReal.ofReal lam * E + ENNReal.ofReal (s / (2 * lam)) := by
  by_cases hE : E = ⊤
  · rw [hE, ENNReal.mul_top (by simpa using hl)]; simp
  · have hE' : E = ENNReal.ofReal E.toReal := (ENNReal.ofReal_toReal hE).symm
    have he : 0 ≤ E.toReal := ENNReal.toReal_nonneg
    rw [hE', ← ENNReal.ofReal_mul hl.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [hE', show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
    set e := E.toReal
    set x := s / (2 * lam) with hxdef
    have hx : 0 ≤ x := by positivity
    have hs' : s = 2 * lam * x := by rw [hxdef]; field_simp
    rw [hs'] at h
    by_contra hcon
    push Not at hcon
    have hle : 0 ≤ lam * e + x := by positivity
    nlinarith [sq_nonneg (lam * e - x), mul_le_mul hcon.le hcon.le hle (by linarith)]

lemma ofReal_sum_le {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    ENNReal.ofReal (∑ i ∈ s, a i) ≤ ∑ i ∈ s, ENNReal.ofReal (a i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact ENNReal.ofReal_add_le.trans (add_le_add le_rfl ih)

lemma finish {t q A B : ℝ} {S : ℝ≥0∞} (hA : 0 < A) (hB : 0 < B) (hq : q ≤ A * t)
    (hq0 : 0 ≤ q) (hS : ENNReal.ofReal t ≤ ENNReal.ofReal B * S + ENNReal.ofReal (t / 2)) :
    ENNReal.ofReal q ≤ ENNReal.ofReal (2 * A * B) * S := by
  have ht0 : 0 ≤ t := by nlinarith
  by_cases hSt : S = ⊤
  · rw [hSt, ENNReal.mul_top (by simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity)]
    exact le_top
  · have hs0 : 0 ≤ S.toReal := ENNReal.toReal_nonneg
    rw [← ENNReal.ofReal_toReal hSt, ← ENNReal.ofReal_mul hB.le,
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hS
    rw [← ENNReal.ofReal_toReal hSt, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h2 : t ≤ 2 * B * S.toReal := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h2 hA.le]

lemma ofReal_integral_le_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α} {a : α → ℝ}
    (ha : Integrable a μ) :
    ENNReal.ofReal (∫ x, a x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (a x) ∂μ := by
  calc ENNReal.ofReal (∫ x, a x ∂μ) ≤ ENNReal.ofReal (∫ x, max (a x) 0 ∂μ) :=
        ENNReal.ofReal_le_ofReal (integral_mono ha ha.pos_part fun x => le_max_left _ _)
    _ = ∫⁻ x, ENNReal.ofReal (max (a x) 0) ∂μ :=
        ofReal_integral_eq_lintegral_ofReal ha.pos_part
          (Eventually.of_forall fun x => le_max_right _ _)
    _ = ∫⁻ x, ENNReal.ofReal (a x) ∂μ := by
        congr 1; ext x; simp [ENNReal.ofReal_max]

lemma abs_coord_le (θ : Space n) (i : Fin n) : |θ i| ≤ ‖θ‖ := by
  simpa using PiLp.norm_apply_le θ i

lemma abs_coord_le_one {θ : Space n} (hθ : ‖θ‖ = 1) (i : Fin n) : |θ i| ≤ 1 :=
  hθ ▸ abs_coord_le θ i

lemma integrable_coord_mul (σ : Measure (Space n)) [IsFiniteMeasure σ]
    (hunit : ∀ᵐ θ ∂σ, ‖θ‖ = 1) (i j : Fin n) : Integrable (fun θ : Space n => θ i * θ j) σ := by
  refine Integrable.of_bound (by fun_prop) 1 ?_
  filter_upwards [hunit] with θ hθ
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_one₀ (abs_coord_le_one hθ i) (abs_nonneg _) (abs_coord_le_one hθ j)

theorem hr_main {n : ℕ} (hn : 1 ≤ n) {K : Set (Space n)} (hopen : IsOpen K)
    (hbdd : Bornology.IsBounded K) (hconv : Convex ℝ K) (hne : K.Nonempty)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (hcert : CertBound K A B) :
    ENNReal.ofReal (1 / (6 * A * B)) ≤ hitRunGap K := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have := isProb hopen hbdd hne
  obtain ⟨hσP, hunit, hmom2, hmom4⟩ := sphere_moments hn
  set σ := SmithHitAndRun.RandomDir.sphereUniform n with hσ
  unfold hitRunGap
  apply le_gap (hitRunForm K) (6 * A * B) (by positivity)
  intro f hf0 _
  obtain ⟨u, hum, hu, ⟨φ, hφ, hlim⟩, h1, h2, h3⟩ := cert_transfer hopen hbdd hne hcert f hf0
  set t := ∫ x, f x * ∑ i, u i i x ∂uniform K with ht_def
  set Fr := ∑ i, ∑ j, ∫ x, u i j x ^ 2 ∂uniform K with hFr
  set c : Fin n → Fin n → ℝ := fun i j => ∫ x, f x * u i j x ∂uniform K with hc
  set G : Space n → Space n → ℝ := fun θ x => ∑ i, ∑ j, (n * θ i) * θ j * u i j x with hG
  have hfu : ∀ i j, Integrable (fun x => f x * u i j x) (uniform K) := fun i j =>
    (Lp.memLp f).integrable_mul (hu i j)
  have hGm : ∀ θ, MemLp (G θ) 2 (uniform K) := fun θ =>
    memLp_finsetSum _ (fun i _ => memLp_finsetSum _ (fun j _ => (hu i j).const_mul _))
  -- the pairing is a quadratic polynomial in θ
  have ha : ∀ θ, ∫ x, f x * G θ x ∂uniform K = ∑ i, ∑ j, (n * θ i) * θ j * c i j := by
    intro θ
    have : ∀ x, f x * G θ x = ∑ i, ∑ j, (n * θ i) * θ j * (f x * u i j x) := by
      intro x; simp only [hG, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp_rw [this]
    rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _
      (fun j _ => (hfu i j).const_mul _))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finset_sum _ (fun j _ => (hfu i j).const_mul _)]
    exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  have hPint : Integrable (fun θ : Space n => ∑ i, ∑ j, (n * θ i) * θ j * c i j) σ := by
    refine integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => ?_
    have := ((integrable_coord_mul σ hunit i j).const_mul (n : ℝ)).mul_const (c i j)
    refine this.congr (Eventually.of_forall fun θ => ?_)
    simp only; ring
  have hPmean : ∫ θ, (∑ i, ∑ j, (n * θ i) * θ j * c i j) ∂σ = t := by
    rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
      (((integrable_coord_mul σ hunit i j).const_mul (n : ℝ)).mul_const (c i j)).congr
        (Eventually.of_forall fun θ => by simp only; ring)]
    have e1 : ∀ i j, ∫ θ, (n * θ i) * θ j * c i j ∂σ = n * c i j * (if i = j then 1 / (n : ℝ) else 0) := by
      intro i j
      rw [← hmom2 i j, ← integral_const_mul]
      congr 1; ext θ; ring
    have e2 : ∀ i, ∫ θ, (∑ j, (n * θ i) * θ j * c i j) ∂σ = c i i := by
      intro i
      rw [integral_finset_sum _ fun j _ =>
        (((integrable_coord_mul σ hunit i j).const_mul (n : ℝ)).mul_const (c i j)).congr
          (Eventually.of_forall fun θ => by simp only; ring)]
      simp_rw [e1]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      field_simp
    simp_rw [e2]
    rw [ht_def, ← integral_finset_sum _ (fun i _ => hfu i i)]
    congr 1; ext x; rw [Finset.mul_sum]
  -- measurability of the quadratic form in (θ, x)
  have hcoord : ∀ i : Fin n, Measurable (fun θ : Space n => θ i) := fun i => by fun_prop
  have hJm : Measurable (fun p : Space n × Space n => (G p.1 p.2) ^ 2) := by
    refine Measurable.pow_const ?_ 2
    refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
    exact ((((hcoord i).comp measurable_fst).const_mul (n : ℝ)).mul
      ((hcoord j).comp measurable_fst)).mul ((hum i j).measurable.comp measurable_snd)
  set lam : ℝ := 3 * B with hlam
  have hlam0 : 0 < lam := by positivity
  set s : Space n → ℝ := fun θ => ∫ x, (G θ x) ^ 2 ∂uniform K with hs
  have hsm : Measurable s := by
    have := StronglyMeasurable.integral_prod_right (ν := uniform K)
      (f := fun θ x => (G θ x) ^ 2) hJm.stronglyMeasurable
    exact this.measurable
  -- per-direction bound
  have hdir : ∀ᵐ θ ∂σ, ENNReal.ofReal (∑ i, ∑ j, (n * θ i) * θ j * c i j) ≤
      ENNReal.ofReal lam * chordForm K θ f + ENNReal.ofReal (s θ / (2 * lam)) := by
    filter_upwards [hunit] with θ hθ
    rw [← ha θ]
    exact amgm_enn (integral_nonneg fun x => sq_nonneg _) hlam0
      (dir_bound hopen hbdd hconv hne f u hum hu φ hφ hlim hθ (fun i => n * θ i))
  -- second-moment bound
  have hQint : Integrable (fun x => (∑ i, u i i x) ^ 2 + 2 * ∑ i, ∑ j, u i j x ^ 2)
      (uniform K) := by
    refine Integrable.add ?_ ((integrable_finset_sum _ fun i _ => integrable_finset_sum _
      fun j _ => (hu i j).integrable_sq).const_mul 2)
    exact (memLp_finsetSum _ (fun i _ => hu i i)).integrable_sq
  have hinner : ∀ x, ∫⁻ θ, ENNReal.ofReal ((G θ x) ^ 2) ∂σ ≤
      ENNReal.ofReal ((∑ i, u i i x) ^ 2 + 2 * ∑ i, ∑ j, u i j x ^ 2) := by
    intro x
    have hbd : Integrable (fun θ => (G θ x) ^ 2) σ := by
      refine Integrable.of_bound (hJm.comp measurable_prodMk_right).aestronglyMeasurable
        ((∑ i, ∑ j, n * |u i j x|) ^ 2) ?_
      filter_upwards [hunit] with θ hθ
      rw [Real.norm_eq_abs, abs_pow]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hnpos]
      have hi := abs_coord_le_one hθ i
      have hj := abs_coord_le_one hθ j
      have hu0 := abs_nonneg (u i j x)
      have hi0 := abs_nonneg (θ i)
      have hj0 := abs_nonneg (θ j)
      calc n * |θ i| * |θ j| * |u i j x| ≤ n * 1 * 1 * |u i j x| := by gcongr
        _ = n * |u i j x| := by ring
    rw [← ofReal_integral_eq_lintegral_ofReal hbd (Eventually.of_forall fun θ => sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hm := hmom4 (fun i j => n * u i j x)
    have heq : ∫ θ, (G θ x) ^ 2 ∂σ =
        ∫ θ, (∑ i, ∑ j, (fun i j => n * u i j x) i j * θ i * θ j) ^ 2 ∂σ := by
      congr 1; ext θ; congr 1
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp only; ring
    rw [heq]; refine hm.trans ?_
    have hT : (∑ i, (n : ℝ) * u i i x) = n * ∑ i, u i i x := by rw [Finset.mul_sum]
    have hF : (∑ i, ∑ j, ((n : ℝ) * u i j x) ^ 2) = n ^ 2 * ∑ i, ∑ j, u i j x ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [hT, hF, div_le_iff₀ (by positivity)]
    have hQ0 : 0 ≤ (∑ i, u i i x) ^ 2 + 2 * ∑ i, ∑ j, u i j x ^ 2 := by positivity
    nlinarith [mul_nonneg hnpos.le hQ0]
  have hslint : ∫⁻ θ, ENNReal.ofReal (s θ) ∂σ ≤ ENNReal.ofReal (3 * B * t) := by
    calc ∫⁻ θ, ENNReal.ofReal (s θ) ∂σ
        = ∫⁻ θ, ∫⁻ x, ENNReal.ofReal ((G θ x) ^ 2) ∂uniform K ∂σ := by
          refine lintegral_congr fun θ => ?_
          exact ofReal_integral_eq_lintegral_ofReal (hGm θ).integrable_sq
            (Eventually.of_forall fun x => sq_nonneg _)
      _ = ∫⁻ x, ∫⁻ θ, ENNReal.ofReal ((G θ x) ^ 2) ∂σ ∂uniform K := by
          apply lintegral_lintegral_swap
          exact (hJm.ennreal_ofReal).aemeasurable
      _ ≤ ∫⁻ x, ENNReal.ofReal ((∑ i, u i i x) ^ 2 + 2 * ∑ i, ∑ j, u i j x ^ 2) ∂uniform K :=
          lintegral_mono hinner
      _ = ENNReal.ofReal (∫ x, (∑ i, u i i x) ^ 2 + 2 * ∑ i, ∑ j, u i j x ^ 2 ∂uniform K) :=
          (ofReal_integral_eq_lintegral_ofReal hQint
            (Eventually.of_forall fun x => by positivity)).symm
      _ ≤ ENNReal.ofReal (3 * B * t) := by
          apply ENNReal.ofReal_le_ofReal
          rw [integral_add (memLp_finsetSum _ (fun i _ => hu i i)).integrable_sq
            ((integrable_finset_sum _ fun i _ => integrable_finset_sum _
              fun j _ => (hu i j).integrable_sq).const_mul 2), integral_const_mul,
            integral_finset_sum _ fun i _ => integrable_finset_sum _
              fun j _ => (hu i j).integrable_sq]
          have : (∑ i, ∫ x, ∑ j, u i j x ^ 2 ∂uniform K) = Fr := by
            rw [hFr]; exact Finset.sum_congr rfl fun i _ =>
              integral_finset_sum _ fun j _ => (hu i j).integrable_sq
          rw [this]; linarith
  have hsumS : ENNReal.ofReal t ≤ ENNReal.ofReal lam * hitRunForm K f + ENNReal.ofReal (t / 2) := by
    calc ENNReal.ofReal t = ENNReal.ofReal (∫ θ, (∑ i, ∑ j, (n * θ i) * θ j * c i j) ∂σ) := by
          rw [hPmean]
      _ ≤ ∫⁻ θ, ENNReal.ofReal (∑ i, ∑ j, (n * θ i) * θ j * c i j) ∂σ :=
          ofReal_integral_le_lintegral hPint
      _ ≤ ∫⁻ θ, (ENNReal.ofReal lam * chordForm K θ f + ENNReal.ofReal (s θ / (2 * lam))) ∂σ :=
          lintegral_mono_ae hdir
      _ = ENNReal.ofReal lam * hitRunForm K f + ∫⁻ θ, ENNReal.ofReal (s θ / (2 * lam)) ∂σ := by
          rw [lintegral_add_right' _ (hsm.div_const _).ennreal_ofReal.aemeasurable,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          rfl
      _ ≤ ENNReal.ofReal lam * hitRunForm K f + ENNReal.ofReal (t / 2) := by
          refine add_le_add le_rfl ?_
          have e : ∀ θ, ENNReal.ofReal (s θ / (2 * lam)) =
              ENNReal.ofReal (s θ) * ENNReal.ofReal ((2 * lam)⁻¹) := fun θ => by
            rw [div_eq_mul_inv, ENNReal.ofReal_mul (integral_nonneg fun x => sq_nonneg _)]
          simp_rw [e]
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
          calc (∫⁻ θ, ENNReal.ofReal (s θ) ∂σ) * ENNReal.ofReal ((2 * lam)⁻¹)
              ≤ ENNReal.ofReal (3 * B * t) * ENNReal.ofReal ((2 * lam)⁻¹) := by gcongr
            _ = ENNReal.ofReal (t / 2) := by
              have ht0 : 0 ≤ t := by
                have : 0 ≤ ∫ x, f x ^ 2 ∂uniform K := integral_nonneg fun x => sq_nonneg (f x)
                nlinarith
              rw [← ENNReal.ofReal_mul (by positivity)]
              congr 1; rw [hlam]; field_simp
  have key := finish (q := ‖f‖ ^ 2) hA hlam0 (by rw [norm_sq_eq_integral]; exact h1)
    (by positivity) hsumS
  rw [show 6 * A * B = 2 * A * lam by rw [hlam]; ring]
  exact key

end KVAux_gap

open HitRunGaps.Spectral HitRunGaps.Spectral.KV

theorem solution {n : ℕ} (hn : 1 ≤ n) {K : Set (Space n)} (hopen : IsOpen K)
    (hbdd : Bornology.IsBounded K) (hconv : Convex ℝ K) (hne : K.Nonempty)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (hcert : CertBound K A B) :
    ENNReal.ofReal (1 / (6 * A * B)) ≤ hitRunGap K :=
  KVAux_gap.hr_main hn hopen hbdd hconv hne hA hB hcert
