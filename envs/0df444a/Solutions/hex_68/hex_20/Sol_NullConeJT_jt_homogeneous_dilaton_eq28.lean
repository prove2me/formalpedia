-- Prove2me | solution 1 for NullConeJT.jt_homogeneous_dilaton_eq28
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T07:08:07.340139+00:00
-- url     : https://prove2.me/submissions/256ccd55-c704-42d3-88d7-b86e27359f87

import Definitions.hex_c7.hex_7c.Def_NullConeJTDilatonHessian
import Theorems.hex_09.hex_79.Thm_NullConeJT_torsion_free_spin_connection_unique
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Set Filter NullConeJT
open scoped Topology

private theorem alongTime {f : Point → ℝ} {p : Point} (h : DifferentiableAt ℝ f p) :
    HasDerivAt (fun x : ℝ => f (x, p.2)) (fderiv ℝ f p (1, 0)) p.1 :=
  h.hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))

private theorem alongSpace {f : Point → ℝ} {p : Point} (h : DifferentiableAt ℝ f p) :
    HasDerivAt (fun x : ℝ => f (p.1, x)) (fderiv ℝ f p (0, 1)) p.2 :=
  h.hasFDerivAt.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))

private theorem differentialSub {f g : Point → ℝ} {p : Point}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    jtDifferential (g - f) p = jtDifferential g p - jtDifferential f p := by
  apply Prod.ext
  · change deriv ((fun x => g (x, p.2)) - (fun x => f (x, p.2))) p.1 =
      deriv (fun x => g (x, p.2)) p.1 - deriv (fun x => f (x, p.2)) p.1
    rw [(alongTime hg).sub (alongTime hf) |>.deriv, (alongTime hg).deriv, (alongTime hf).deriv]
  · change deriv ((fun x => g (p.1, x)) - (fun x => f (p.1, x))) p.2 =
      deriv (fun x => g (p.1, x)) p.2 - deriv (fun x => f (p.1, x)) p.2
    rw [(alongSpace hg).sub (alongSpace hf) |>.deriv, (alongSpace hg).deriv, (alongSpace hf).deriv]

private theorem differentialNeg {f : Point → ℝ} {p : Point} (hf : DifferentiableAt ℝ f p) :
    jtDifferential (-f) p = -jtDifferential f p := by
  apply Prod.ext
  · change deriv (-(fun x => f (x, p.2))) p.1 = -deriv (fun x => f (x, p.2)) p.1
    rw [(alongTime hf).neg.deriv, (alongTime hf).deriv]
  · change deriv (-(fun x => f (p.1, x))) p.2 = -deriv (fun x => f (p.1, x)) p.2
    rw [(alongSpace hf).neg.deriv, (alongSpace hf).deriv]

private theorem differentialCongr {D : Set Point} {f g : Point → ℝ} {p : Point}
    (h : EqOn f g D) (openD : IsOpen D) (hp : p ∈ D) : jtDifferential f p = jtDifferential g p := by
  have ev := h.eventuallyEq_of_mem (openD.mem_nhds hp)
  have timeCont : ContinuousAt (fun x : ℝ => (x, p.2)) p.1 := continuousAt_id.prodMk continuousAt_const
  have spaceCont : ContinuousAt (fun x : ℝ => (p.1, x)) p.2 := continuousAt_const.prodMk continuousAt_id
  exact Prod.ext (ev.comp_tendsto timeCont.tendsto).deriv_eq (ev.comp_tendsto spaceCont.tendsto).deriv_eq

private theorem eqOfWedges {a b : Point} (h : ∀ q : Point, wedge q a = wedge q b) : a = b := by
  apply Prod.ext
  · simpa [wedge] using h (0, 1)
  · simpa [wedge] using h (1, 0)

private def multiplierTest (i : Fin 3) : JTChartFields :=
  { jtSpinTest 0 with multipliers := fun k _ => if k = i then 1 else 0 }

private theorem torsionFromEuler (L : ℝ) (f : JTChartFields) (p : Point)
    (stationary : ∀ v, jtEulerVariation L f v p = 0) :
    exterior f.e0 p + wedge (f.spin p) (f.e1 p) = 0 ∧
      exterior f.e1 p + wedge (f.spin p) (f.e0 p) = 0 := by
  constructor
  · have h := stationary (multiplierTest 0)
    simpa [jtEulerVariation, jtAlgebraicVariation, jtMatterCoframeVariation, jtSpinTest, multiplierTest,
      constraints, Fin.sum_univ_three, wedge] using h
  · have h := stationary (multiplierTest 1)
    simpa [jtEulerVariation, jtAlgebraicVariation, jtMatterCoframeVariation, jtSpinTest, multiplierTest,
      constraints, Fin.sum_univ_three, wedge] using h

private theorem spinFromEuler (L : ℝ) (f : JTChartFields) (p : Point)
    (stationary : ∀ v, jtEulerVariation L f v p = 0) :
    jtDifferential (f.multipliers 2) p =
      (-f.multipliers 1 p) • f.e0 p + (-f.multipliers 0 p) • f.e1 p := by
  have connection : jtDifferential (f.multipliers 2) p + f.multipliers 0 p • f.e1 p +
      f.multipliers 1 p • f.e0 p = 0 := by
    apply eqOfWedges
    intro q
    calc
      _ = jtEulerVariation L f (jtSpinTest q) p := by
        simp [jtEulerVariation, jtAlgebraicVariation, jtMatterCoframeVariation, jtSpinTest, wedge, smul_eq_mul]
        ring
      _ = 0 := stationary _
      _ = _ := by simp [wedge]
  have time := congrArg Prod.fst connection
  have space := congrArg Prod.snd connection
  apply Prod.ext
  · simp [smul_eq_mul] at time ⊢
    linarith
  · simp [smul_eq_mul] at space ⊢
    linarith

private def coframeTest (q0 q1 : Point) : JTChartFields :=
  { jtSpinTest 0 with e0 := fun _ => q0, e1 := fun _ => q1 }

private noncomputable def coframeResidue0 (L : ℝ) (f : JTChartFields) (p : Point) : Point :=
  jtDifferential (f.multipliers 0) p - f.multipliers 1 p • f.spin p +
    (f.multipliers 2 p / L ^ 2) • f.e1 p

private noncomputable def coframeResidue1 (L : ℝ) (f : JTChartFields) (p : Point) : Point :=
  jtDifferential (f.multipliers 1) p - f.multipliers 0 p • f.spin p -
    (f.multipliers 2 p / L ^ 2) • f.e0 p

private theorem coframeEuler (L : ℝ) (f : JTChartFields) (p q0 q1 : Point) :
    jtEulerVariation L f (coframeTest q0 q1) p =
      wedge q0 (coframeResidue0 L f p) + wedge q1 (coframeResidue1 L f p) +
        jtMatterCoframeVariation (f.e0 p) (f.e1 p) (jtDifferential f.scalar p) q0 q1 := by
  simp [jtEulerVariation, jtAlgebraicVariation, coframeTest, jtSpinTest, coframeResidue0, coframeResidue1,
    wedge, smul_eq_mul, div_eq_mul_inv]
  ring

/-- The very same scalar and coframe occur inside the matter variation. -/
private theorem coframeDifference (L : ℝ) (f g : JTChartFields) (p : Point)
    (e0 : g.e0 p = f.e0 p) (e1 : g.e1 p = f.e1 p) (matter : g.scalar = f.scalar)
    (first : ∀ v, jtEulerVariation L f v p = 0) (second : ∀ v, jtEulerVariation L g v p = 0) :
    coframeResidue0 L g p = coframeResidue0 L f p ∧ coframeResidue1 L g p = coframeResidue1 L f p := by
  constructor
  · apply eqOfWedges
    intro q
    have h₁ := first (coframeTest q 0)
    have h₂ := second (coframeTest q 0)
    rw [coframeEuler] at h₁ h₂
    rw [e0, e1, matter] at h₂
    simp [wedge] at h₁ h₂ ⊢
    linarith
  · apply eqOfWedges
    intro q
    have h₁ := first (coframeTest 0 q)
    have h₂ := second (coframeTest 0 q)
    rw [coframeEuler] at h₁ h₂
    rw [e0, e1, matter] at h₂
    simp [wedge] at h₁ h₂ ⊢
    linarith

private theorem coframeCoeffs (a b : Point) (u v : ℝ) (h : wedge a b ≠ 0) :
    jtTimeCoeff a b (u • a + v • b) = u ∧ jtSpaceCoeff a b (u • a + v • b) = v := by
  constructor <;> simp only [jtTimeCoeff, jtSpaceCoeff] <;> field_simp [h] <;>
    simp [wedge, smul_eq_mul] <;> ring

private theorem dualValues (a b : Point) (h : wedge a b ≠ 0) :
    jtCovectorValue a (jtTimeVector a b) = 1 ∧ jtCovectorValue b (jtTimeVector a b) = 0 ∧
      jtCovectorValue a (jtSpaceVector a b) = 0 ∧ jtCovectorValue b (jtSpaceVector a b) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [jtCovectorValue, jtTimeVector, jtSpaceVector, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    field_simp [h] <;> simp [wedge] <;> ring

theorem solution (D : Set Point) (L : ℝ) (e0 e1 ω₁ ω₂ : OneForm) (φ : Point → ℝ)
    (m₁ m₂ : Fin 3 → Point → ℝ) (openD : IsOpen D)
    (nondegenerate : ∀ p ∈ D, wedge (e0 p) (e1 p) ≠ 0)
    (regular₁ : ∀ i p, p ∈ D → DifferentiableAt ℝ (m₁ i) p)
    (regular₂ : ∀ i p, p ∈ D → DifferentiableAt ℝ (m₂ i) p)
    (first : jtBulkStationaryOn L D ⟨e0, e1, ω₁, m₁, φ⟩)
    (second : jtBulkStationaryOn L D ⟨e0, e1, ω₂, m₂, φ⟩) :
    EqOn ω₂ ω₁ D ∧ ∀ p ∈ D,
      let ΔΦ := m₂ 2 - m₁ 2
      let H := jtCovariantHessian e0 e1 ω₁ ΔΦ p
      jtCoframeTrace (e0 p) (e1 p) H = 2 * (ΔΦ p / L ^ 2) ∧
        ∀ v w, H v w = (ΔΦ p / L ^ 2) * metric e0 e1 p v w := by
  let f₁ : JTChartFields := ⟨e0, e1, ω₁, m₁, φ⟩
  let f₂ : JTChartFields := ⟨e0, e1, ω₂, m₂, φ⟩
  have commonSpin : EqOn ω₂ ω₁ D := by
    intro p hp
    exact (torsion_free_spin_connection_unique e0 e1 p (nondegenerate p hp)).unique
      (torsionFromEuler L f₂ p (second p hp)) (torsionFromEuler L f₁ p (first p hp))
  refine ⟨commonSpin, ?_⟩
  let ΔΦ := m₂ 2 - m₁ 2
  let ΔY₀ := m₂ 0 - m₁ 0
  let ΔY₁ := m₂ 1 - m₁ 1
  let A := fun p => jtTimeCoeff (e0 p) (e1 p) (jtDifferential ΔΦ p)
  let B := fun p => jtSpaceCoeff (e0 p) (e1 p) (jtDifferential ΔΦ p)
  have spinDiff (p : Point) (hp : p ∈ D) :
      jtDifferential ΔΦ p = (-ΔY₁ p) • e0 p + (-ΔY₀ p) • e1 p := by
    have h₁ := spinFromEuler L f₁ p (first p hp)
    have h₂ := spinFromEuler L f₂ p (second p hp)
    change jtDifferential (m₁ 2) p = _ at h₁
    change jtDifferential (m₂ 2) p = _ at h₂
    change jtDifferential (m₂ 2 - m₁ 2) p = _
    rw [differentialSub (regular₁ 2 p hp) (regular₂ 2 p hp), h₁, h₂]
    apply Prod.ext <;> simp [f₁, f₂, ΔY₀, ΔY₁, smul_eq_mul] <;> ring
  have Aeq : EqOn A (-ΔY₁) D := by
    intro p hp
    change jtTimeCoeff (e0 p) (e1 p) (jtDifferential ΔΦ p) = -ΔY₁ p
    rw [spinDiff p hp]
    exact (coframeCoeffs (e0 p) (e1 p) _ _ (nondegenerate p hp)).1
  have Beq : EqOn B (-ΔY₀) D := by
    intro p hp
    change jtSpaceCoeff (e0 p) (e1 p) (jtDifferential ΔΦ p) = -ΔY₀ p
    rw [spinDiff p hp]
    exact (coframeCoeffs (e0 p) (e1 p) _ _ (nondegenerate p hp)).2
  intro p hp
  let H := jtCovariantHessian e0 e1 ω₁ ΔΦ p
  let g := metric e0 e1 p
  let c := ΔΦ p / L ^ 2
  let u := fun v => jtCovectorValue (e0 p) v
  let s := fun v => jtCovectorValue (e1 p) v
  let w := fun v => jtCovectorValue (ω₁ p) v
  let K₀ := fun v => jtCovectorValue (jtDifferential ΔY₀ p) v - ΔY₁ p * w v
  let K₁ := fun v => jtCovectorValue (jtDifferential ΔY₁ p) v - ΔY₀ p * w v
  let t₀ := jtTimeVector (e0 p) (e1 p)
  let t₁ := jtSpaceVector (e0 p) (e1 p)
  let trace := jtCoframeTrace (e0 p) (e1 p) H
  have diff := coframeDifference L f₁ f₂ p rfl rfl rfl (first p hp) (second p hp)
  have k0 (v : Point) : K₀ v = -c * s v := by
    have h := congrArg (fun q => jtCovectorValue q v) diff.1
    dsimp [K₀, ΔY₀, ΔY₁, w, c, ΔΦ, s]
    rw [differentialSub (regular₁ 0 p hp) (regular₂ 0 p hp)]
    simp [coframeResidue0, f₁, f₂, commonSpin hp, jtCovectorValue, smul_eq_mul, div_eq_mul_inv] at h ⊢
    linear_combination h
  have k1 (v : Point) : K₁ v = c * u v := by
    have h := congrArg (fun q => jtCovectorValue q v) diff.2
    dsimp [K₁, ΔY₀, ΔY₁, w, c, ΔΦ, u]
    rw [differentialSub (regular₁ 1 p hp) (regular₂ 1 p hp)]
    simp [coframeResidue1, f₁, f₂, commonSpin hp, jtCovectorValue, smul_eq_mul, div_eq_mul_inv] at h ⊢
    linear_combination h
  have parts (v z : Point) : H v z = -K₁ v * u z - K₀ v * s z := by
    change (jtCovectorValue (jtDifferential A p) v - B p * w v) * u z +
      (jtCovectorValue (jtDifferential B p) v - A p * w v) * s z = _
    rw [differentialCongr Aeq openD hp, differentialCongr Beq openD hp,
      Aeq hp, Beq hp, differentialNeg ((regular₂ 1 p hp).sub (regular₁ 1 p hp)),
      differentialNeg ((regular₂ 0 p hp).sub (regular₁ 0 p hp))]
    simp [K₀, K₁, Pi.neg_apply, jtCovectorValue]
    ring
  obtain ⟨u0, s0, u1, s1⟩ := dualValues (e0 p) (e1 p) (nondegenerate p hp)
  change u t₀ = 1 at u0
  change s t₀ = 0 at s0
  change u t₁ = 0 at u1
  change s t₁ = 1 at s1
  have gform (v z : Point) : g v z = -(u v * u z) + s v * s z := rfl
  have g00 : g t₀ t₀ = -1 := by rw [gform, u0, s0]; norm_num
  have g11 : g t₁ t₁ = 1 := by rw [gform, u1, s1]; norm_num
  -- The subtracted coframe equations give the trace-reversed metric equation.
  have subtractedMetricEquation (v z : Point) : H v z - g v z * trace + g v z * c = 0 := by
    change H v z - g v z * (-H t₀ t₀ + H t₁ t₁) + g v z * c = 0
    simp only [parts, k0, k1, gform, u0, s0, u1, s1]
    ring
  have traced : trace = 2 * c := by
    have h00 := subtractedMetricEquation t₀ t₀
    have h11 := subtractedMetricEquation t₁ t₁
    rw [g00] at h00
    rw [g11] at h11
    change trace = 2 * c
    change -H t₀ t₀ + H t₁ t₁ = 2 * c
    change H t₀ t₀ - (-1) * (-H t₀ t₀ + H t₁ t₁) + (-1) * c = 0 at h00
    change H t₁ t₁ - 1 * (-H t₀ t₀ + H t₁ t₁) + 1 * c = 0 at h11
    linarith
  change trace = 2 * c ∧ ∀ v z, H v z = c * g v z
  refine ⟨traced, fun v z => ?_⟩
  have h := subtractedMetricEquation v z
  rw [traced] at h
  linear_combination h
