-- Prove2me | solution 1 for KerrBL.ricciOf_eq_physlib_boyer_lindquist_ricci
-- status  : ACCEPTED   (prove)
-- author  : @BishopWolf
-- created : 2026-12-05T18:31:29.741195+00:00
-- url     : https://prove2.me/submissions/dae5e2cc-96d8-4ea0-894c-3113faf5187b

import Definitions.hex_8b.hex_21.Def_KerrBL_Kerr_Metric
import Definitions.hex_bb.hex_ec.Def_KerrBL_CoordGeometry
import Definitions.hex_10.hex_12.Def_PhyslibKerrCoordinates

noncomputable section

open KerrBL Filter
open scoped Topology
open GeneralRelativity GeneralRelativity.Kerr

namespace T27

variable {M a : ℝ} {x : Pt}

/-- The map `u ↦ update x i u` is continuous at `x i` and sends it to `x`. -/
lemma tendsto_update (x : Pt) (i : Fin 4) :
    Tendsto (fun u : ℝ => Function.update x i u) (𝓝 (x i)) (𝓝 x) := by
  have hfun : (fun u : ℝ => Function.update x i u)
      = fun u => x + (u - x i) • (Pi.single i (1 : ℝ)) := by
    funext u
    ext j
    by_cases hj : j = i
    · subst hj
      simp [Function.update, Pi.add_apply, Pi.smul_apply]
    · simp [Function.update, hj, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne]
  have hcont : Continuous fun u : ℝ => x + (u - x i) • (Pi.single i (1 : ℝ) : Pt) := by
    continuity
  rw [hfun]
  simpa using hcont.tendsto (x i)

/-- Congruence for the `KerrBL` partial derivative along an eventual equality. -/
lemma pd_congr (i : Fin 4) {f g : Pt → ℝ} {x : Pt} (h : f =ᶠ[𝓝 x] g) :
    pd i f x = pd i g x := by
  have hc : (fun u : ℝ => f (Function.update x i u)) =ᶠ[𝓝 (x i)]
      (fun u : ℝ => g (Function.update x i u)) := by
    filter_upwards [(tendsto_update x i).eventually h] with u hu
    exact hu
  simp only [KerrBL.pd]
  exact Filter.EventuallyEq.deriv_eq hc

/-- The Boyer–Lindquist `σ` written with the `KerrBL` atoms. -/
lemma sigma_eq (K : KerrSpacetime) (y : Pt) :
    KerrSpacetime.sigma K (y 1) (y 2) = Sig K.a (y 1) (Real.cos (y 2)) := by
  simp [KerrSpacetime.sigma, KerrBL.Sig]

/-- The Boyer–Lindquist `Δ` written with the `KerrBL` atoms. -/
lemma delta_eq (K : KerrSpacetime) (y : Pt) :
    KerrSpacetime.delta K (y 1) = Del K.M K.a (y 1) := by
  simp only [KerrSpacetime.delta, KerrBL.Del]
  ring

/-- `σ` stays nonzero near a point where it is nonzero. -/
lemma eventually_sigma_ne (h : Sig a (x 1) (Real.cos (x 2)) ≠ 0) :
    ∀ᶠ y in 𝓝 x, Sig a (y 1) (Real.cos (y 2)) ≠ 0 := by
  have hc : Continuous fun y : Pt => Sig a (y 1) (Real.cos (y 2)) := by
    unfold KerrBL.Sig
    continuity
  exact hc.continuousAt.eventually_ne h

/-- `Δ` stays nonzero near a point where it is nonzero. -/
lemma eventually_del_ne (h : Del M a (x 1) ≠ 0) :
    ∀ᶠ y in 𝓝 x, Del M a (y 1) ≠ 0 := by
  have hc : Continuous fun y : Pt => Del M a (y 1) := by
    unfold KerrBL.Del
    continuity
  exact hc.continuousAt.eventually_ne h

/-- `sin θ` stays nonzero near a point where it is nonzero. -/
lemma eventually_sin_ne (h : Real.sin (x 2) ≠ 0) :
    ∀ᶠ y in 𝓝 x, Real.sin (y 2) ≠ 0 := by
  have hc : Continuous fun y : Pt => Real.sin (y 2) := by continuity
  exact hc.continuousAt.eventually_ne h


/-! ### Agreement of the metric components on the regular chart -/

/-- The `KerrBL` metric components and the Physlib Kerr metric agree on the regular chart. -/
lemma gKerr_apply_eq (hσ : Sig a (x 1) (Real.cos (x 2)) ≠ 0) (hΔ : Del M a (x 1) ≠ 0)
    (i j : Fin 4) :
    gKerr M a i j x = (KerrSpacetime.metric (⟨M, a⟩ : KerrSpacetime) x) i j := by
  have hσΔ : Sig a (x 1) (Real.cos (x 2)) * Del M a (x 1) ≠ 0 := mul_ne_zero hσ hΔ
  fin_cases i <;> fin_cases j <;>
    simp [KerrBL.gKerr, KerrSpacetime.metric, sigma_eq, delta_eq, KerrSpacetime.axialFactor]
  all_goals try (rw [neg_div])
  all_goals
    have hσ'' : -(Real.sin (x 2) ^ 2 * a ^ 2) + a ^ 2 + (x 1) ^ 2 ≠ 0 := by
      intro hzero
      apply hσ
      have hcos : Real.cos (x 2) ^ 2 = 1 - Real.sin (x 2) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq (x 2)]
      simp only [KerrBL.Sig, hcos]
      linarith
    field_simp
    simp only [KerrBL.Sig, KerrBL.Del]
    rw [show Real.cos (x 2) ^ 2 = 1 - Real.sin (x 2) ^ 2 from by
      linarith [Real.sin_sq_add_cos_sq (x 2)]]
    ring

/-- The `KerrBL` inverse metric components and the Physlib Kerr inverse metric agree on the
regular chart. -/
lemma giKerr_apply_eq (hσ : Sig a (x 1) (Real.cos (x 2)) ≠ 0) (hΔ : Del M a (x 1) ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) (i j : Fin 4) :
    giKerr M a i j x = (KerrSpacetime.metricInv (⟨M, a⟩ : KerrSpacetime) x) i j := by
  have hσΔ : Sig a (x 1) (Real.cos (x 2)) * Del M a (x 1) ≠ 0 := mul_ne_zero hσ hΔ
  have hσΔs : Sig a (x 1) (Real.cos (x 2)) * Del M a (x 1) * Real.sin (x 2) ^ 2 ≠ 0 :=
    mul_ne_zero hσΔ (pow_ne_zero 2 hs)
  fin_cases i <;> fin_cases j <;>
    simp [KerrBL.giKerr, KerrSpacetime.metricInv, sigma_eq, delta_eq, KerrSpacetime.axialFactor]
  all_goals first
    | rfl
    | (field_simp
       try simp only [KerrBL.Sig, KerrBL.Del]
       try rw [show Real.cos (x 2) ^ 2 = 1 - Real.sin (x 2) ^ 2 from by
         linarith [Real.sin_sq_add_cos_sq (x 2)]]
       try ring)

/-- The `KerrBL` metric components are symmetric. -/
lemma gKerr_symm (i j : Fin 4) (y : Pt) : gKerr M a i j y = gKerr M a j i y := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Eventual agreement of the metric components near a regular point. -/
lemma eventually_gKerr (hσ : Sig a (x 1) (Real.cos (x 2)) ≠ 0) (hΔ : Del M a (x 1) ≠ 0)
    (i j : Fin 4) :
    (fun y => gKerr M a i j y) =ᶠ[𝓝 x]
      (fun y => (KerrSpacetime.metric (⟨M, a⟩ : KerrSpacetime) y) i j) := by
  filter_upwards [eventually_sigma_ne hσ, eventually_del_ne hΔ] with y hσy hΔy
  exact gKerr_apply_eq hσy hΔy i j

/-- Eventual agreement of the inverse metric components near a regular point. -/
lemma eventually_giKerr (hσ : Sig a (x 1) (Real.cos (x 2)) ≠ 0) (hΔ : Del M a (x 1) ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) (i j : Fin 4) :
    (fun y => giKerr M a i j y) =ᶠ[𝓝 x]
      (fun y => (KerrSpacetime.metricInv (⟨M, a⟩ : KerrSpacetime) y) i j) := by
  filter_upwards [eventually_sigma_ne hσ, eventually_del_ne hΔ, eventually_sin_ne hs]
    with y hσy hΔy hsy
  exact giKerr_apply_eq hσy hΔy hsy i j

/-- The `KerrBL` and Physlib Christoffel symbols agree at a regular point. -/
lemma christoffel_bridge (hσ : Sig a (x 1) (Real.cos (x 2)) ≠ 0) (hΔ : Del M a (x 1) ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) (A B C : Fin 4) :
    KerrBL.christoffel (gKerr M a) (giKerr M a) A B C x
      = CoordinateCurvature.christoffel
          (KerrSpacetime.metric (⟨M, a⟩ : KerrSpacetime))
          (KerrSpacetime.metricInv (⟨M, a⟩ : KerrSpacetime)) x A B C := by
  have hdir : ∀ (i j k : Fin 4),
      pd k (fun y => gKerr M a i j y) x
        = CoordinateCurvature.coordDeriv k
            (fun y => (KerrSpacetime.metric (⟨M, a⟩ : KerrSpacetime) y) i j) x := by
    intro i j k
    rw [show pd k (fun y => gKerr M a i j y) x
        = pd k (fun y => (KerrSpacetime.metric (⟨M, a⟩ : KerrSpacetime) y) i j) x from
      pd_congr k (eventually_gKerr hσ hΔ i j)]
    rfl
  have hsym : ∀ (i j k : Fin 4),
      pd k (fun y => gKerr M a i j y) x = pd k (fun y => gKerr M a j i y) x := by
    intro i j k
    exact pd_congr k (Filter.EventuallyEq.of_eq (funext fun y => gKerr_symm i j y))
  simp only [KerrBL.christoffel, CoordinateCurvature.christoffel, hdir]
  field_simp
  refine Finset.sum_congr rfl fun l _ => ?_
  have hinv : (KerrSpacetime.metricInv (⟨M, a⟩ : KerrSpacetime) x) A l = giKerr M a A l x :=
    (giKerr_apply_eq hσ hΔ hs A l).symm
  have e1 : CoordinateCurvature.coordDeriv C
        (fun y => (KerrSpacetime.metric (⟨M, a⟩ : KerrSpacetime) y) l B) x
      = CoordinateCurvature.coordDeriv C
          (fun y => (KerrSpacetime.metric (⟨M, a⟩ : KerrSpacetime) y) B l) x :=
    (hdir l B C).symm.trans ((hsym B l C).symm.trans (hdir B l C))
  have e2 : CoordinateCurvature.coordDeriv B
        (fun y => (KerrSpacetime.metric (⟨M, a⟩ : KerrSpacetime) y) l C) x
      = CoordinateCurvature.coordDeriv B
          (fun y => (KerrSpacetime.metric (⟨M, a⟩ : KerrSpacetime) y) C l) x :=
    (hdir l C B).symm.trans ((hsym C l B).symm.trans (hdir C l B))
  rw [hinv, e1, e2]
  ring

/-- The `KerrBL` Christoffel symbols are symmetric in their lower indices. -/
lemma christoffel_symm (A B C : Fin 4) (y : Pt) :
    KerrBL.christoffel (gKerr M a) (giKerr M a) A B C y
      = KerrBL.christoffel (gKerr M a) (giKerr M a) A C B y := by
  simp only [KerrBL.christoffel]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show pd k (fun z => gKerr M a B C z) y = pd k (fun z => gKerr M a C B z) y from
    pd_congr (x := y) k (Filter.EventuallyEq.of_eq (funext fun z => gKerr_symm B C z))]
  ring

/-- The two Christoffel tables agree as functions near a regular point. -/
lemma christoffel_eventually (hσ : Sig a (x 1) (Real.cos (x 2)) ≠ 0)
    (hΔ : Del M a (x 1) ≠ 0) (hs : Real.sin (x 2) ≠ 0) (A B C : Fin 4) :
    (fun y => CoordinateCurvature.christoffel
        (KerrSpacetime.metric (⟨M, a⟩ : KerrSpacetime))
        (KerrSpacetime.metricInv (⟨M, a⟩ : KerrSpacetime)) y A B C)
      =ᶠ[𝓝 x] (fun y => KerrBL.christoffel (gKerr M a) (giKerr M a) A B C y) := by
  filter_upwards [eventually_sigma_ne hσ, eventually_del_ne hΔ, eventually_sin_ne hs]
    with y h1 h2 h3
  exact (christoffel_bridge (x := y) h1 h2 h3 A B C).symm

/-- Congruence for the Physlib coordinate derivative along an eventual equality. -/
lemma coordDeriv_congr (i : Fin 4) {f g : Pt → ℝ} {x : Pt} (h : f =ᶠ[𝓝 x] g) :
    CoordinateCurvature.coordDeriv i f x = CoordinateCurvature.coordDeriv i g x := by
  have hc : (fun s : ℝ => f (Function.update x i s)) =ᶠ[𝓝 (x i)]
      (fun s : ℝ => g (Function.update x i s)) := by
    filter_upwards [(tendsto_update x i).eventually h] with u hu
    exact hu
  simp only [CoordinateCurvature.coordDeriv]
  exact Filter.EventuallyEq.deriv_eq hc

/-- Symmetry of the `KerrBL` Christoffel table inside a coordinate derivative. -/
lemma coordDeriv_christoffel_symm (i A B C : Fin 4) (y : Pt) :
    CoordinateCurvature.coordDeriv i
        (fun z => KerrBL.christoffel (gKerr M a) (giKerr M a) A B C z) y
      = CoordinateCurvature.coordDeriv i
          (fun z => KerrBL.christoffel (gKerr M a) (giKerr M a) A C B z) y := by
  simp only [CoordinateCurvature.coordDeriv]
  congr 1
  funext s
  exact christoffel_symm A B C (Function.update y i s)

/-- The Physlib coordinate derivative is the `KerrBL` partial derivative. -/
lemma coordDeriv_eq_pd (i : Fin 4) (f : Pt → ℝ) (y : Pt) :
    CoordinateCurvature.coordDeriv i f y = KerrBL.pd i f y := rfl

/-- Symmetry of the `KerrBL` Christoffel table inside a partial derivative. -/
lemma pd_christoffel_symm (i A B C : Fin 4) (y : Pt) :
    KerrBL.pd i (fun z => KerrBL.christoffel (gKerr M a) (giKerr M a) A B C z) y
      = KerrBL.pd i (fun z => KerrBL.christoffel (gKerr M a) (giKerr M a) A C B z) y :=
  coordDeriv_christoffel_symm i A B C y

/-- The two coordinate Ricci tensors agree at a regular point. -/
lemma ricci_bridge (hσ : Sig a (x 1) (Real.cos (x 2)) ≠ 0) (hΔ : Del M a (x 1) ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) (b d : Fin 4) :
    KerrBL.ricciOf (gKerr M a) (giKerr M a) b d x
      = CoordinateCurvature.ricciTensor
          (KerrSpacetime.metric (⟨M, a⟩ : KerrSpacetime))
          (KerrSpacetime.metricInv (⟨M, a⟩ : KerrSpacetime)) x b d := by
  simp only [KerrBL.ricciOf, KerrBL.ricci, CoordinateCurvature.ricciTensor,
    CoordinateCurvature.riemann, coordDeriv_eq_pd]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [pd_congr ρ (christoffel_eventually hσ hΔ hs ρ d b),
    pd_congr d (christoffel_eventually hσ hΔ hs ρ ρ b)]
  simp only [← christoffel_bridge hσ hΔ hs]
  rw [pd_christoffel_symm ρ ρ d b x, pd_christoffel_symm d ρ ρ b x]
  simp only [christoffel_symm]

end T27

/-- The `KerrBL` Ricci tensor of the Boyer–Lindquist Kerr metric agrees with the Physlib Kerr
Ricci tensor on the regular chart. -/
theorem KerrBL.ricciOf_eq_physlib_boyer_lindquist_ricci
    (M a : ℝ) (x : Pt) (hx : RegKerr M a x) (b d : Fin 4) :
    KerrBL.ricciOf (gKerr M a) (giKerr M a) b d x =
      ((⟨M, a⟩ : KerrSpacetime).toCoordinateMetric).ricciTensor x b d := by
  obtain ⟨hσ, hΔ, hs⟩ := hx
  have h := T27.ricci_bridge (M := M) (a := a) (x := x) hσ hΔ hs b d
  simpa [KerrSpacetime.toCoordinateMetric, CoordinateMetric.ricciTensor] using h

/-- The target statement, in the form the verifier checks. -/
theorem solution (M a : ℝ) (x : Pt) (hx : RegKerr M a x) (b d : Fin 4) :
    KerrBL.ricciOf (gKerr M a) (giKerr M a) b d x =
      ((⟨M, a⟩ : KerrSpacetime).toCoordinateMetric).ricciTensor x b d :=
  KerrBL.ricciOf_eq_physlib_boyer_lindquist_ricci M a x hx b d
