-- Prove2me | solution 1 for GlobalTheory.T.generated_sections_finite_metric_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T19:09:25.55675+00:00
-- url     : https://prove2.me/submissions/d7b38e01-73bb-4dbf-8f57-98bddb4fa101

import Mathlib
import Definitions.hex_d2.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneratedSectionsFiniteMetricBound
import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_30.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneratedSectionsFiniteMetricBoundStatement
import Theorems.hex_92.hex_e3.Thm_GlobalTheory_AnalyticLineDerivative_main
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_d5.hex_bc.Thm_GlobalTheory_TrueGeo_BddFin_main
import Theorems.hex_35.hex_15.Thm_GlobalTheory_TrueGeo_ExtConj_main
import Theorems.hex_f5.hex_6b.Thm_GlobalTheory_TrueGeo_FinLow_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Cartier GlobalTheory.ProjVar Formalism.BasicNotions GlobalTheory.TrueGeo
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (C : CxSt F) (Y : Var F) (A : Adl C Y) (M : Model Y)
    (L : GlobalTheory.HermLB M.p) (k : ℕ+), A.Induced M L k 0 → ∀ (N : ℕ) (s : Fin N → Y.Fn),
    (∀ i, s i ∈ Y.H0 ((k : ℕ) • A.D)) → (∀ x : Y.X, ∃ i, ((k : ℕ) • A.D).GeneratesAt x (s i)) →
    ∃ c : HeightOneSpectrum (𝓞 F) → ℝ, (Function.support c).Finite ∧
      ∀ (v : HeightOneSpectrum (𝓞 F)) (e : Ext v) (y : AlgPt Y), ∃ j,
        Real.exp (-c v) ≤ e.w (valAt y.1 (s j * (eqn A.D (below y.1) : Y.Fn) ^ (k : ℕ))) *
          Real.exp ((k : ℕ) * A.lg v e y) := by
  first | exact @GlobalTheory.TrueGeo.FinLow.main | exact GlobalTheory.TrueGeo.FinLow.main | (intros; apply GlobalTheory.TrueGeo.FinLow.main <;> assumption)
end _root_.GlobalTheory.T
