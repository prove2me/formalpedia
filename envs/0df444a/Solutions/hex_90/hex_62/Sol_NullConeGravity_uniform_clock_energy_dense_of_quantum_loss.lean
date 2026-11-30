-- Prove2me | solution 1 for NullConeGravity.uniform_clock_energy_dense_of_quantum_loss
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T22:55:53.882949+00:00
-- url     : https://prove2.me/submissions/83d64a0c-c1b2-49d6-8e3f-c0077e6e42d5

import Theorems.hex_51.hex_91.Thm_NullConeGravity_cutoff_clock_form_bounds
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open MeasureTheory Set Filter NullConeGravity
open scoped Topology InnerProductSpace
noncomputable section

variable {Y H : Type*} [MeasurableSpace Y] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {μ : Measure Y} [IsFiniteMeasure μ] {ε : ℝ}

private abbrev integrand (D : FixedAreaClockSector μ ε H) (c : ℝ) (x : D.formDomain)
    (p : Y × ℝ) : ℝ :=
  cutoffFocusingEnergy c (D.heat p.1 p.2) (D.density p.1 (D.inverseDensityRoot x))

omit [CompleteSpace H] in
private theorem root_add (R : H →ₗ.[ℂ] H) {x y : H} (hx : x ∈ R.domain) (hy : y ∈ R.domain) :
    angularRootAction R (x+y) = angularRootAction R x + angularRootAction R y := by
  classical
  simp only [angularRootAction, dif_pos hx, dif_pos hy, dif_pos (R.domain.add_mem hx hy)]
  exact R.toFun.map_add ⟨x,hx⟩ ⟨y,hy⟩

omit [CompleteSpace H] in
private theorem root_smul (R : H →ₗ.[ℂ] H) (z : ℂ) {x : H} (hx : x ∈ R.domain) :
    angularRootAction R (z • x) = z • angularRootAction R x := by
  classical
  simp only [angularRootAction, dif_pos hx, dif_pos (R.domain.smul_mem z hx)]
  exact R.toFun.map_smul z ⟨x,hx⟩

omit [IsFiniteMeasure μ] in
private theorem form_nonneg (D : FixedAreaClockSector μ ε H) (c : ℝ) (x : D.formDomain) :
    0 ≤ cutoffClockForm D c x := integral_nonneg fun _ => sq_nonneg _

private theorem form_zero (D : FixedAreaClockSector μ ε H) (he : ε ∈ Icc 0 1)
    {c : ℝ} (hc : 0 ≤ c) : cutoffClockForm D c 0 = 0 := by
  apply le_antisymm _ (form_nonneg ..)
  simpa using ((cutoff_clock_form_bounds D he c hc).2.2.2.2 0).2.2.2

private theorem form_add_le (D : FixedAreaClockSector μ ε H) (he : ε ∈ Icc 0 1)
    {c : ℝ} (hc : 0 ≤ c) (x y : D.formDomain) :
    cutoffClockForm D c (x+y) ≤ 2 * cutoffClockForm D c x + 2 * cutoffClockForm D c y := by
  let ν := volume.restrict (Ioc ε (1 : ℝ))
  have hI (u : D.formDomain) : Integrable (integrand D c u) (μ.prod ν) :=
    ((cutoff_clock_form_bounds D he c hc).2.2.2.2 u).2.1
  have hρ : ∀ᵐ b ∂μ, D.density b (D.inverseDensityRoot x + D.inverseDensityRoot y) =
      D.density b (D.inverseDensityRoot x) + D.density b (D.inverseDensityRoot y) := by
    filter_upwards [D.squareDomain (D.inverseDensityRoot x), D.squareDomain (D.inverseDensityRoot y)]
      with b hx hy
    unfold FixedAreaClockSector.density angularDensityAction
    rw [root_add _ hx.1 hy.1, root_add _ hx.2 hy.2]
  have bound (u v : H) : ‖u+v‖^2 ≤ 2*‖u‖^2 + 2*‖v‖^2 := by
    have hp := (sq_le_sq₀ (norm_nonneg (u+v)) (add_nonneg (norm_nonneg u) (norm_nonneg v))).mpr
      (norm_add_le u v)
    nlinarith [sq_nonneg (‖u‖-‖v‖)]
  calc
    _ ≤ ∫ p, (2 * integrand D c x p + 2 * integrand D c y p) ∂μ.prod ν := by
      apply integral_mono_ae (hI _) (((hI x).const_mul 2).add ((hI y).const_mul 2))
      filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).tendsto_ae hρ] with p hp
      change D.density p.1 (D.inverseDensityRoot x + D.inverseDensityRoot y) =
        D.density p.1 (D.inverseDensityRoot x) + D.density p.1 (D.inverseDensityRoot y) at hp
      simp only [Pi.add_apply, integrand, map_add, hp, cutoffFocusingEnergy]
      exact bound _ _
    _ = _ := by
      rw [integral_add ((hI x).const_mul 2) ((hI y).const_mul 2), integral_const_mul, integral_const_mul] <;> rfl

private theorem form_smul (D : FixedAreaClockSector μ ε H)
    (c : ℝ) (z : ℂ) (x : D.formDomain) :
    cutoffClockForm D c (z • x) = ‖z‖^2 * cutoffClockForm D c x := by
  let ν := volume.restrict (Ioc ε (1 : ℝ))
  have hρ : ∀ᵐ b ∂μ, D.density b (z • D.inverseDensityRoot x) =
      z • D.density b (D.inverseDensityRoot x) := by
    filter_upwards [D.squareDomain (D.inverseDensityRoot x)] with b hx
    unfold FixedAreaClockSector.density angularDensityAction
    rw [root_smul _ z hx.1, root_smul _ z hx.2]
  calc
    _ = ∫ p, ‖z‖^2 * integrand D c x p ∂μ.prod ν := by
      apply integral_congr_ae
      filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).tendsto_ae hρ] with p hp
      change D.density p.1 (z • D.inverseDensityRoot x) =
        z • D.density p.1 (D.inverseDensityRoot x) at hp
      simp only [integrand, map_smul, hp, cutoffFocusingEnergy, norm_smul, mul_pow]
    _ = _ := integral_const_mul ..

private theorem symbol_cont (c : ℝ) : Continuous (cutoffClockSymbol c) := by
  change Continuous (fun t : ℝ => (max t (Real.exp (-c)))⁻¹)
  exact (continuous_id.max continuous_const).inv₀ fun _ => ((Real.exp_pos _).trans_le (le_max_right ..)).ne'

private theorem energy_expectation (c : ℝ) (T : H →L[ℂ] H) (x : H) :
    (inner ℂ x ((cfc (cutoffClockSymbol c) T) x)).re = cutoffFocusingEnergy c T x := by
  let W := cfc (cutoffClockSymbol c) T
  let S := CFC.sqrt W
  have hW : 0 ≤ W := cfc_nonneg fun t _ => inv_nonneg.mpr
    ((Real.exp_pos (-c)).le.trans (le_max_right t _))
  have hS : S.adjoint = S := ContinuousLinearMap.isSelfAdjoint_iff'.mp
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg W))
  have h : S.adjoint * S = W := by rw [hS]; exact CFC.sqrt_mul_sqrt_self W hW
  calc
    _ = (inner ℂ x (S.adjoint (S x))).re :=
      congrArg (fun B : H →L[ℂ] H => (inner ℂ x (B x)).re) h.symm
    _ = (inner ℂ (S x) (S x)).re := congrArg Complex.re (S.adjoint_inner_right x (S x))
    _ = _ := inner_self_eq_norm_sq (𝕜 := ℂ) (S x)

private theorem form_mono (D : FixedAreaClockSector μ ε H) (he : ε ∈ Icc 0 1)
    {c d : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d) (x : D.formDomain) :
    cutoffClockForm D c x ≤ cutoffClockForm D d x := by
  apply integral_mono (((cutoff_clock_form_bounds D he c hc).2.2.2.2 x).2.1)
    (((cutoff_clock_form_bounds D he d (hc.trans hcd)).2.2.2.2 x).2.1)
  intro p
  let T := D.heat p.1 p.2
  let u := D.density p.1 (D.inverseDensityRoot x)
  have h : cfc (cutoffClockSymbol c) T ≤ cfc (cutoffClockSymbol d) T := by
    apply cfc_mono _ (symbol_cont c).continuousOn (symbol_cont d).continuousOn
    intro t _
    apply (inv_le_inv₀ ((Real.exp_pos _).trans_le (le_max_right t _))
      ((Real.exp_pos _).trans_le (le_max_right t _))).mpr
    exact max_le_max_left t (Real.exp_le_exp.mpr (neg_le_neg hcd))
  have hp := ((ContinuousLinearMap.le_def _ _).mp h).re_inner_nonneg_right u
  change 0 ≤ (inner ℂ u ((cfc (cutoffClockSymbol d) T - cfc (cutoffClockSymbol c) T) u)).re at hp
  simpa only [sub_apply, inner_sub_right, Complex.sub_re, sub_nonneg, energy_expectation] using hp

/-- The energy bound may depend on the state and must work for every real cutoff. -/
private def boundedStates (D : FixedAreaClockSector μ ε H) (he : ε ∈ Icc 0 1) : Submodule ℂ H where
  carrier := {v : H | ∃ x : D.formDomain, (x : H) = v ∧
    ∃ B : ℝ, ∀ c : ℝ, 0 ≤ c → cutoffClockForm D c x ≤ B}
  zero_mem' := ⟨0, rfl, 0, fun _ hc => (form_zero D he hc).le⟩
  add_mem' := by
    rintro _ _ ⟨x, rfl, B, hB⟩ ⟨y, rfl, C, hC⟩
    refine ⟨x+y, rfl, 2*B+2*C, fun c hc => (form_add_le D he hc x y).trans ?_⟩
    linarith [hB c hc, hC c hc]
  smul_mem' := by
    rintro z _ ⟨x, rfl, B, hB⟩
    refine ⟨z • x, rfl, ‖z‖^2 * B, fun c hc => ?_⟩
    rw [form_smul]
    exact mul_le_mul_of_nonneg_left (hB c hc) (sq_nonneg _)

/-- At fixed resolvent scale the C.11 lower bound makes the inverse-density coordinates
Cauchy. The upper bound then controls the energy of their limit at every real cutoff. -/
private theorem cutoff_limit (D : FixedAreaClockSector μ ε H) (he : ε ∈ Icc 0 1)
    (he' : ε < 1) (ω : H) (hω : ‖ω‖ = 1) (t : ℝ) (ht : 0 < t)
    (r : ℕ → D.formDomain)
    (res : ∀ (k : ℕ) (y : D.formDomain), ‖(y : H)-ω‖^2 + cutoffClockForm D (k:ℝ) y / t =
      (1-(inner ℂ ω (r k : H)).re) + ‖(y:H)-(r k:H)‖^2 +
        cutoffClockForm D (k:ℝ) (y-r k)/t) :
    ∃ ψ ∈ boundedStates D he, ‖ψ-ω‖^2 ≤ ⨆ k : ℕ, 1-(inner ℂ ω (r k:H)).re := by
  let K := (1-ε)*D.area
  let φ (k : ℕ) := D.inverseDensityRoot (r k)
  let g (k : ℕ) := 1-(inner ℂ ω (r k:H)).re
  have hK : 0 < K := mul_pos (sub_pos.mpr he') D.area_pos
  have hself (n : ℕ) : ‖(r n:H)-ω‖^2 + cutoffClockForm D (n:ℝ) (r n)/t = g n := by
    simpa only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero,
      form_zero D he (Nat.cast_nonneg n), zero_div] using res n (r n)
  have hub (n : ℕ) : g n ≤ 1 := by
    have h := res n 0
    simp only [Submodule.coe_zero, zero_sub, norm_neg, hω, one_pow,
      form_zero D he (Nat.cast_nonneg n), zero_div, add_zero] at h
    dsimp only [g]
    linarith [sq_nonneg ‖(r n:H)‖, div_nonneg (form_nonneg D (n:ℝ) (-(r n))) ht.le]
  -- Compare the two minimizers in the weaker cutoff form, then apply C.11.
  have hgap {k n : ℕ} (hkn : k ≤ n) : K * ‖φ n-φ k‖^2 ≤ (g n-g k)*t := by
    have hmon := div_le_div_of_nonneg_right
      (form_mono D he (Nat.cast_nonneg k) (Nat.cast_le.mpr hkn) (r n)) ht.le
    have h := res k (r n)
    change _ = g k + _ + _ at h
    have hsmall : cutoffClockForm D (k:ℝ) (r n-r k)/t ≤ g n-g k := by
      linarith [hself n, sq_nonneg ‖(r n:H)-(r k:H)‖]
    have lower := ((cutoff_clock_form_bounds D he (k:ℝ) (Nat.cast_nonneg k)).2.2.2.2
      (r n-r k)).2.2.1
    rw [map_sub] at lower
    exact lower.trans ((div_le_iff₀ ht).mp hsmall)
  have hm : Monotone g := by
    intro k n hkn
    exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_right ht).mp
      ((mul_nonneg hK.le (sq_nonneg _)).trans (hgap hkn)))
  have hg : Tendsto g atTop (𝓝 (⨆ n, g n)) :=
    tendsto_atTop_ciSup hm ⟨1, by rintro _ ⟨n,rfl⟩; exact hub n⟩
  have hc : CauchySeq φ := by
    apply Metric.cauchySeq_iff'.mpr
    intro η hη
    have hδ : 0 < K*η^2/t := div_pos (mul_pos hK (sq_pos_of_pos hη)) ht
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff'.mp hg.cauchySeq _ hδ
    refine ⟨N, fun n hn => ?_⟩
    have hdist := hN n hn
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hm hn))] at hdist
    have hs := (hgap hn).trans_lt ((lt_div_iff₀ ht).mp hdist)
    rw [dist_eq_norm]
    exact (sq_lt_sq₀ (norm_nonneg _) hη.le).mp ((mul_lt_mul_iff_right₀ hK).mp hs)
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hc
  let A := CFC.sqrt D.totalDensity
  let ψ : D.formDomain := A.toLinearMap.rangeRestrict u
  have hdata := cutoff_clock_form_bounds D he (0:ℝ) le_rfl
  have right_inv (x : D.formDomain) : A (D.inverseDensityRoot x) = (x:H) :=
    (hdata.2.2.2.2 x).1
  have hinv : D.inverseDensityRoot ψ = u := hdata.2.2.1 (right_inv ψ)
  have hr : Tendsto (fun n => (r n:H)) atTop (𝓝 (ψ:H)) :=
    ((A.continuous.tendsto u).comp hu).congr' (Eventually.of_forall fun n => right_inv (r n))
  have hd : ‖(ψ:H)-ω‖^2 ≤ ⨆ n, g n := by
    apply le_of_tendsto_of_tendsto' ((hr.sub tendsto_const_nhds).norm.pow 2) hg
    intro n
    linarith [hself n, div_nonneg (form_nonneg D (n:ℝ) (r n)) ht.le]
  refine ⟨(ψ:H), ⟨ψ,rfl,2+2*t,?_⟩, hd⟩
  intro c hpos
  -- Fix the real cutoff first. Choose an integer cutoff beyond it with small inverse-coordinate error.
  obtain ⟨N,hN⟩ := exists_nat_ge c
  have htail : Tendsto (fun n => K*Real.exp c*‖u-φ n‖^2) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := K*Real.exp c)).mul
      (((tendsto_const_nhds (x := u)).sub hu).norm.pow 2)
  obtain ⟨n, hn, hsmall⟩ := ((eventually_ge_atTop N).and
    (htail.eventually_lt_const (by norm_num : (0:ℝ) < 1))).exists
  have hcn : c ≤ (n:ℝ) := hN.trans (Nat.cast_le.mpr hn)
  have hpart : cutoffClockForm D c (r n) ≤ t := by
    apply (form_mono D he hpos hcn (r n)).trans
    have hdiv : cutoffClockForm D (n:ℝ) (r n)/t ≤ 1 := by
      linarith [hself n, hub n, sq_nonneg ‖(r n:H)-ω‖]
    simpa using (div_le_iff₀ ht).mp hdiv
  have hrest := ((cutoff_clock_form_bounds D he c hpos).2.2.2.2 (ψ-r n)).2.2.2
  rw [map_sub, hinv] at hrest
  have hrest' : cutoffClockForm D c (ψ-r n) ≤ 1 := hrest.trans hsmall.le
  have hsum := form_add_le D he hpos (ψ-r n) (r n)
  rw [sub_add_cancel] at hsum
  linarith

theorem solution {Y H U I : Type*} [MeasurableSpace Y] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {μ : Measure Y} [IsFiniteMeasure μ]
    {ε : ℝ} (D : FixedAreaClockSector μ ε H) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (occupation : HilbertBasis I ℂ H) (Ω : U → H) (normalized : ∀ a, ‖Ω a‖ = 1)
    (fock_differences : ∀ i : I, ∃ coeff : ℕ → U →₀ ℂ,
      Tendsto (fun n => (coeff n).sum (fun a z => z • Ω a)) atTop (𝓝 (occupation i)))
    (r : U → ℕ → ℕ → D.formDomain)
    (cutoff_resolvent : ∀ (a : U) (j k : ℕ) (y : D.formDomain),
      ‖(y : H) - Ω a‖ ^ 2 + cutoffClockForm D (k : ℝ) y / ((j : ℝ) + 1) =
        (1 - (inner ℂ (Ω a) (r a j k : H)).re) + ‖(y : H) - (r a j k : H)‖ ^ 2 +
          cutoffClockForm D (k : ℝ) (y - r a j k) / ((j : ℝ) + 1))
    (quantum_loss : ∀ a, Tendsto
      (fun j : ℕ => ⨆ k : ℕ, 1 - (inner ℂ (Ω a) (r a j k : H)).re) atTop (𝓝 0)) :
    Dense {v : H | ∃ x : D.formDomain, (x : H) = v ∧
      ∃ B : ℝ, ∀ c : ℝ, 0 ≤ c → cutoffClockForm D c x ≤ B} := by
  let he : ε ∈ Icc 0 1 := ⟨hε₀,hε₁.le⟩
  let V := boundedStates D he
  have hΩ (a : U) : Ω a ∈ V.topologicalClosure := by
    change Ω a ∈ closure (V : Set H)
    apply Metric.mem_closure_iff.mpr
    intro η hη
    obtain ⟨j,hj⟩ := ((quantum_loss a).eventually_lt_const (sq_pos_of_pos hη)).exists
    obtain ⟨ψ,hψ,hd⟩ := cutoff_limit D he hε₁ (Ω a) (normalized a) ((j:ℝ)+1)
      (by positivity) (r a j) (cutoff_resolvent a j)
    refine ⟨ψ,hψ,?_⟩
    rw [dist_comm, dist_eq_norm]
    exact (sq_lt_sq₀ (norm_nonneg _) hη.le).mp (hd.trans_lt hj)
  -- A closed complex subspace contains the finite differences and their occupation-vector limits.
  have hb (i : I) : occupation i ∈ V.topologicalClosure := by
    obtain ⟨coeff, hcoeff⟩ := fock_differences i
    apply V.isClosed_topologicalClosure.mem_of_tendsto hcoeff
    apply Eventually.of_forall
    intro n
    exact V.topologicalClosure.sum_mem fun a _ => V.topologicalClosure.smul_mem _ (hΩ a)
  have hspan : Submodule.span ℂ (Set.range occupation) ≤ V.topologicalClosure :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hb i)
  have hall := (Submodule.span ℂ (Set.range occupation)).topologicalClosure_minimal hspan
    V.isClosed_topologicalClosure
  rw [occupation.dense_span] at hall
  change Dense (V : Set H)
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr (top_unique hall)

end
