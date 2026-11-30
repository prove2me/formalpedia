-- Prove2me | solution 1 for NullConeJT.jt_corner_matching_eq27
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T06:51:48.166574+00:00
-- url     : https://prove2.me/submissions/f7978f2d-da40-43cc-8cc4-df60d2daab79

import Definitions.hex_6b.hex_56.Def_NullConeJTCornerMatching
import Theorems.hex_35.hex_06.Thm_NullConeJT_jt_symplectic_potential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set NullConeJT

private def constantConformalFrame (k : ℝ) : JTChartFields :=
  { jtSpinTest 0 with e0 := fun _ => (k, 0), e1 := fun _ => (0, k) }

/-- The pairing in Eq. (2.6) is pointwise. A constant representative of each
nondegenerate conformal coframe gives its star on arbitrary covectors. -/
private theorem conformalStar (k : ℝ) (hk : k ≠ 0) (q : Point) :
    jtHodgeCovector (k, 0) (0, k) q = (-q.2, -q.1) := by
  have current : jtScalarCurrent (constantConformalFrame k) = fun _ => (0, 0) := by
    funext p
    simp [jtScalarCurrent, jtDifferential, jtHodgeCovector, constantConformalFrame, jtSpinTest, wedge]
    rfl
  have pairing := (jt_symplectic_potential 1 (constantConformalFrame k) (jtSpinTest 0) (0, 0)
    (by simpa [constantConformalFrame, wedge] using mul_ne_zero hk hk)
    (differentiableAt_const _) (differentiableAt_const _) (differentiableAt_const _)
    (differentiableAt_const _) (fun _ => differentiableAt_const _)
    (differentiableAt_const _) (differentiableAt_const _) (differentiableAt_const _)
    (differentiableAt_const _) (by rw [current]; exact differentiableAt_const _)).1
  have first : wedge (0, 1) (jtHodgeCovector (k, 0) (0, k) q) = q.2 := by
    refine (pairing (0, 1) q).trans ?_
    simp [constantConformalFrame, wedge]
    field_simp [hk]
  have second : wedge (1, 0) (jtHodgeCovector (k, 0) (0, k) q) = -q.1 := by
    refine (pairing (1, 0) q).trans ?_
    simp [constantConformalFrame, wedge]
    field_simp [hk]
  apply Prod.ext
  · simp [wedge] at first
    change (jtHodgeCovector (k, 0) (0, k) q).1 = -q.2
    linarith
  · simpa [wedge] using second

private theorem pullbackDerivative {φ : Point → ℝ} {γ : ℝ → Point} {t : ℝ}
    (hφ : DifferentiableAt ℝ φ (γ t)) (hγ : DifferentiableAt ℝ γ t) :
    HasDerivAt (φ ∘ γ) (jtAlong (jtDifferential φ) γ t) t := by
  let p := γ t
  have hx : HasDerivAt (fun x : ℝ => φ (x, p.2)) (fderiv ℝ φ p (1, 0)) p.1 :=
    hφ.hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  have hy : HasDerivAt (fun y : ℝ => φ (p.1, y)) (fderiv ℝ φ p (0, 1)) p.2 :=
    hφ.hasFDerivAt.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
  let k := deriv γ t
  have decomp : k.1 • ((1, 0) : Point) + k.2 • ((0, 1) : Point) = k := by
    ext <;> simp
  have chain := hφ.hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt
  refine chain.congr_deriv ?_
  change fderiv ℝ φ p k = (jtDifferential φ p).1 * k.1 + (jtDifferential φ p).2 * k.2
  rw [show jtDifferential φ p = (fderiv ℝ φ p (1, 0), fderiv ℝ φ p (0, 1)) by
    unfold jtDifferential
    rw [hx.deriv, hy.deriv]]
  have linear := congrArg (fderiv ℝ φ p) decomp
  simp only [map_add, ContinuousLinearMap.map_smul_of_tower, smul_eq_mul] at linear
  simp only
  linarith

private noncomputable def connectionCovector (f : JTChartFields) (p : Point) : Point :=
  jtDifferential (f.multipliers 2) p + f.multipliers 0 p • f.e1 p + f.multipliers 1 p • f.e0 p

private theorem spinTestEuler (L : ℝ) (f : JTChartFields) (p q : Point) :
    jtEulerVariation L f (jtSpinTest q) p = wedge q (connectionCovector f p) := by
  simp [jtEulerVariation, jtAlgebraicVariation, jtMatterCoframeVariation, jtSpinTest,
    connectionCovector, wedge, smul_eq_mul]
  ring

private theorem connectionOnShell (L : ℝ) (f : JTChartFields) (p : Point)
    (h : ∀ q, jtEulerVariation L f (jtSpinTest q) p = 0) : connectionCovector f p = 0 := by
  have h0 := h (0, 1)
  have h1 := h (1, 0)
  rw [spinTestEuler] at h0 h1
  simp [wedge] at h0 h1
  exact Prod.ext h0 h1

private theorem potentialDecomposition (L : ℝ) (χ : Point → Point) (s : JTCornerPiece)
    (du : ℝ) (p : Point) (h : ∀ q, jtEulerVariation L s.fields (jtSpinTest q) p = 0) :
    jtSymplecticPotential s.fields (jtCornerVariation χ du s) p =
      du • jtSymplecticPotential s.fields (jtUnitClockVariation χ s.fields) p +
      (s.boost p • jtDifferential (s.fields.multipliers 2) p +
        s.fields.multipliers 2 p • jtDifferential s.boost p) -
      s.matterVariation p • jtScalarCurrent s.fields p := by
  have connection := connectionOnShell L s.fields p h
  have hx := congrArg Prod.fst connection
  have hy := congrArg Prod.snd connection
  simp [connectionCovector, smul_eq_mul] at hx hy
  apply Prod.ext
  · have hx' : (jtDifferential (s.fields.multipliers 2) p).1 =
        -(s.fields.multipliers 0 p * (s.fields.e1 p).1 + s.fields.multipliers 1 p * (s.fields.e0 p).1) := by
      linarith
    simp [jtSymplecticPotential, jtUnitClockVariation, jtCornerVariation, smul_eq_mul, hx']
    ring
  · have hy' : (jtDifferential (s.fields.multipliers 2) p).2 =
        -(s.fields.multipliers 0 p * (s.fields.e1 p).2 + s.fields.multipliers 1 p * (s.fields.e0 p).2) := by
      linarith
    simp [jtSymplecticPotential, jtUnitClockVariation, jtCornerVariation, smul_eq_mul, hy']
    ring

private theorem boostDerivative {L a b : ℝ} {χ : Point → Point} {s : JTCornerPiece}
    (regular : JTCornerRegular L χ s a b) {t : ℝ} (ht : t ∈ uIcc a b) :
    HasDerivAt (jtBoostBoundary s)
      (jtAlong (jtDifferential (s.fields.multipliers 2)) s.path t * s.boost (s.path t) +
        jtCornerCharge s t * jtAlong (jtDifferential s.boost) s.path t) t := by
  have hφ := pullbackDerivative (regular.differentiableDilaton t ht) (regular.differentiablePath t ht)
  have hβ := pullbackDerivative (regular.differentiableBoost t ht) (regular.differentiablePath t ht)
  exact hφ.mul hβ

private theorem integratePiece {L a b : ℝ} {χ : Point → Point} {s : JTCornerPiece}
    (regular : JTCornerRegular L χ s a b) (du : ℝ) :
    (∫ t in a..b, jtAlong (jtSymplecticPotential s.fields (jtCornerVariation χ du s)) s.path t) =
      du * (∫ t in a..b, jtPieceClock χ s t) + (jtBoostBoundary s b - jtBoostBoundary s a) +
        (∫ t in a..b, jtPieceMatter s t) := by
  have pointwise : EqOn (jtAlong (jtSymplecticPotential s.fields (jtCornerVariation χ du s)) s.path)
      (fun t => du * jtPieceClock χ s t + deriv (jtBoostBoundary s) t + jtPieceMatter s t) (uIcc a b) := by
    intro t ht
    change jtCovectorValue (jtSymplecticPotential s.fields (jtCornerVariation χ du s) (s.path t))
      (deriv s.path t) = du * jtPieceClock χ s t + deriv (jtBoostBoundary s) t + jtPieceMatter s t
    rw [potentialDecomposition L χ s du _ (regular.spinStationary t ht), (boostDerivative regular ht).deriv]
    simp [jtCovectorValue, jtAlong, jtPieceClock, jtPieceMatter, jtCornerCharge, smul_eq_mul]
    ring
  have hclock := regular.clockIntegrable.const_mul du
  have hend := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => (boostDerivative regular ht).differentiableAt.hasDerivAt) regular.boostIntegrable
  rw [intervalIntegral.integral_congr pointwise,
    intervalIntegral.integral_add (hclock.add regular.boostIntegrable) regular.matterIntegrable,
    intervalIntegral.integral_add hclock regular.boostIntegrable, intervalIntegral.integral_const_mul, hend]

private theorem leftMatter {L a b : ℝ} {χ : Point → Point} {s : JTCornerPiece}
    (regular : JTCornerRegular L χ s a b)
    (left : ∀ t ∈ uIcc a b, (deriv s.path t).2 = -(deriv s.path t).1) :
    EqOn (jtPieceMatter s) (fun t => -jtRayMatter s t) (uIcc a b) := by
  intro t ht
  obtain ⟨k, hk, h0, h1⟩ := regular.conformal t ht
  have hφ := pullbackDerivative (regular.differentiableScalar t ht) (regular.differentiablePath t ht)
  simp [jtPieceMatter, jtRayMatter, hφ.deriv, jtAlong, jtScalarCurrent, h0, h1, conformalStar k hk,
    jtCovectorValue, left t ht]
  ring

private theorem rightMatter {L a b : ℝ} {χ : Point → Point} {s : JTCornerPiece}
    (regular : JTCornerRegular L χ s a b)
    (right : ∀ t ∈ uIcc a b, (deriv s.path t).2 = (deriv s.path t).1) :
    EqOn (jtPieceMatter s) (jtRayMatter s) (uIcc a b) := by
  intro t ht
  obtain ⟨k, hk, h0, h1⟩ := regular.conformal t ht
  have hφ := pullbackDerivative (regular.differentiableScalar t ht) (regular.differentiablePath t ht)
  simp [jtPieceMatter, jtRayMatter, hφ.deriv, jtAlong, jtScalarCurrent, h0, h1, conformalStar k hk,
    jtCovectorValue, right t ht]
  ring

private theorem capMatter {L a b : ℝ} {χ : Point → Point} {s : JTCornerPiece}
    (regular : JTCornerRegular L χ s a b)
    (constantTime : ∀ t ∈ uIcc a b, (deriv s.path t).1 = 0) :
    EqOn (jtPieceMatter s) (fun t => jtCapMomentum s t * s.matterVariation (s.path t)) (uIcc a b) := by
  intro t ht
  obtain ⟨k, hk, h0, h1⟩ := regular.conformal t ht
  simp [jtPieceMatter, jtCapMomentum, jtAlong, jtScalarCurrent, h0, h1, conformalStar k hk,
    jtCovectorValue, constantTime t ht]
  ring

theorem solution (L ε a b du : ℝ) (χ : Point → Point) (l c r : JTCornerPiece)
    (leftRegular : JTCornerRegular L χ l ε 1) (capRegular : JTCornerRegular L χ c a b)
    (rightRegular : JTCornerRegular L χ r ε 1)
    (leftNull : ∀ t ∈ uIcc ε 1, (deriv l.path t).2 = -(deriv l.path t).1)
    (rightNull : ∀ t ∈ uIcc ε 1, (deriv r.path t).2 = (deriv r.path t).1)
    (capTime : ∀ t ∈ uIcc a b, (deriv c.path t).1 = 0)
    (joinLeft : jtCapJoint l ε c a) (joinRight : jtCapJoint c b r ε) :
    (jtIntegratedPotential χ du ε a b l c r =
      jtClockMomentum χ ε a b l c r * du +
        (∫ v in ε..1, jtRayMatter l v) + (∫ v in ε..1, jtRayMatter r v) +
        (∫ x in a..b, jtCapMomentum c x * c.matterVariation (c.path x)) +
        jtCornerCharge l 1 * (-l.boost (l.path 1)) + jtCornerCharge r 1 * r.boost (r.path 1)) ∧
    (∀ F : ℝ × ℝ × ℝ × ℝ → ℝ,
      F (jtCornerTrace l ε) - F (jtCornerTrace c a) + F (jtCornerTrace c b) - F (jtCornerTrace r ε) = 0) ∧
    (∀ ΦL ΦR βL βR : ℝ,
      (∀ β : ℝ, ΦR * (βR + β) - ΦL * (βL + β) = ΦR * βR - ΦL * βL) ↔ ΦR = ΦL) ∧
    (∀ Φ βL βR : ℝ, Φ * βR - Φ * βL = Φ * (βR - βL)) := by
  have ltrace : jtCornerTrace l ε = jtCornerTrace c a := joinLeft.2.2.2
  have rtrace : jtCornerTrace c b = jtCornerTrace r ε := joinRight.2.2.2
  have lboost : jtBoostBoundary l ε = jtBoostBoundary c a :=
    congrArg (fun x : ℝ × ℝ × ℝ × ℝ => x.1 * x.2.1) ltrace
  have rboost : jtBoostBoundary c b = jtBoostBoundary r ε :=
    congrArg (fun x : ℝ × ℝ × ℝ × ℝ => x.1 * x.2.1) rtrace
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [jtIntegratedPotential, jtClockMomentum, jtSliceIntegral]
    rw [intervalIntegral.integral_symm ε 1
          (f := jtAlong (jtSymplecticPotential l.fields (jtCornerVariation χ du l)) l.path),
        intervalIntegral.integral_symm ε 1 (f := jtPieceClock χ l),
        integratePiece leftRegular du, integratePiece capRegular du, integratePiece rightRegular du,
        intervalIntegral.integral_congr (leftMatter leftRegular leftNull), intervalIntegral.integral_neg,
        intervalIntegral.integral_congr (capMatter capRegular capTime),
        intervalIntegral.integral_congr (rightMatter rightRegular rightNull), lboost, rboost]
    simp only [jtBoostBoundary]
    ring
  · intro F
    rw [ltrace, rtrace]
    ring
  · intro ΦL ΦR βL βR
    constructor
    · intro invariant
      linarith [invariant 1]
    · rintro rfl β
      ring
  · intros
    ring
