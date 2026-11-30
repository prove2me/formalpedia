-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ComplexMetric_RegularContinuous_proof_05977131be07
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:45:04.849134+00:00
-- url     : https://prove2.me/submissions/841c7c3d-0bae-4002-9d16-aeeacb36d183

import Mathlib
import Definitions.hex_98.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_ComplexMetrics_Statements
import Definitions.hex_de.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_ComplexMetrics_PRegularContinuous
import Theorems.hex_b9.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_ComplexMetric_continuous_point_of_7122b4415352
import Theorems.hex_fa.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_ProjScheme_evalStalk_stalkMap_577ce048f7e3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace GroundTheory.Arith.SchemeCoh
open scoped LinearAlgebra.Projectivization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Heights₂.Heights.ComplexMetric
namespace GroundTheory.Heights₂.Heights.ComplexMetric
namespace RegularContinuous
theorem _root_.solution (h₁ : ProjPointContinuous.Statement.{u})
    (h₂ : FractionContinuous.Statement.{u}) (h₃ : GermFraction.Statement.{u})
    (h₄ : LocalLift.Statement.{u}) : RegularContinuous.Statement.{u} := by
  intro A _ N X ρ U f
  have hpt := continuous_point_of h₁ X ρ
  rw [continuous_iff_continuousAt]
  rintro ⟨y₀, hy₀⟩
  obtain ⟨V, g, W, hpW, hWU, hWV, hlift⟩ := h₄ A N X U f (X.point y₀) hy₀
  obtain ⟨W', hqW', hW'V, d, a, b, ha, hb, hbW', hval⟩ :=
    h₃ A N V g (X.ι.base (X.point y₀)) (hWV hpW)
  let O : Set {x : X.complexPoints ρ // X.point x ∈ U} :=
    {y | X.point y.1 ∈ W ∧ X.ι.base (X.point y.1) ∈ W'}
  have hc1 : Continuous fun y : {x : X.complexPoints ρ // X.point x ∈ U} => X.point y.1 :=
    hpt.comp continuous_subtype_val
  have hO : IsOpen O :=
    (W.isOpen.preimage hc1).inter (W'.isOpen.preimage (X.ι.continuous.comp hc1))
  have hy₀O : (⟨y₀, hy₀⟩ : {x : X.complexPoints ρ // X.point x ∈ U}) ∈ O := ⟨hpW, hqW'⟩
  have key : ∀ y ∈ O, X.evalAtPoint y.1 (germR y.2 f) =
      evalAt ρ y.1.1.rep a / evalAt ρ y.1.1.rep b := by
    rintro ⟨y, hy⟩ ⟨h1, h2⟩
    have e := hlift (X.point y) h1
    rw [ProjScheme.evalAtPoint, e]
    exact (X.evalStalk_stalkMap (X.isOver_point y) _).trans (hval ρ y.1.rep _ h2 (X.isOver_point y))
  have hne : ∀ y ∈ O, evalAt ρ y.1.1.rep b ≠ 0 := fun y hy h0 =>
    hbW' _ hy.2 ((X.isOver_point y.1 d b hb).2 h0)
  have hg : Continuous fun y : {x : X.complexPoints ρ // X.point x ∈ U} => y.1.1 :=
    continuous_subtype_val.comp continuous_subtype_val
  have hc : ContinuousAt (fun y : {x : X.complexPoints ρ // X.point x ∈ U} =>
      evalAt ρ y.1.1.rep a / evalAt ρ y.1.1.rep b) ⟨y₀, hy₀⟩ := by
    refine ContinuousWithinAt.continuousAt (s := O) ?_ (hO.mem_nhds hy₀O)
    have hF := (h₂ A N ρ d a b ha hb).continuousWithinAt (hne _ hy₀O)
    exact ContinuousWithinAt.comp (f := fun y : {x : X.complexPoints ρ // X.point x ∈ U} => y.1.1)
      hF hg.continuousWithinAt fun y hy => hne y hy
  exact hc.congr (Filter.eventuallyEq_of_mem (hO.mem_nhds hy₀O) fun y hy => (key y hy).symm)
end RegularContinuous
end GroundTheory.Heights₂.Heights.ComplexMetric
