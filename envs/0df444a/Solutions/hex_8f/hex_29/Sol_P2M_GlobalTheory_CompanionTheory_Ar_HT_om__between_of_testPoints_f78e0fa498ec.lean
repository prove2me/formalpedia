-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Ar_HT_om__between_of_testPoints_f78e0fa498ec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:37:07.481747+00:00
-- url     : https://prove2.me/submissions/095b8d73-26cf-4953-b96f-94c51b26ef85

import Mathlib
import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_ed.hex_ec.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GcChart
import Definitions.hex_6a.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeTateChartTestPoint
import Theorems.hex_0d.hex_d3.Thm_PositivityTheory_HtPt_Gc_chart_ii


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT
namespace GlobalTheory.CompanionTheory.Ar.HT
theorem _root_.solution : ∀ (A K : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A] [Field K] [Algebra A K] [IsFractionRing A K] [CharZero K] (E : Type) [Field E] [NumberField E] (c : E ≃+* E) (hc : ∀ x, c (c x) = x) (p R N : ℕ) [Fact p.Prime] (Ω : Type) [AddCommGroup Ω] [Module K Ω] [Module A Ω] [IsScalarTower A K Ω] (D : HTChart A K c p R N Ω) (κ : A), κ ∣ (p : A) ^ R → Module.Projective A D.om' → D.HasTestPoints κ → D.om' ≤ D.om ∧ (∀ x ∈ D.om, κ • x ∈ D.om') :=
  @PositivityTheory.HtPt.Gc.chart_ii
end GlobalTheory.CompanionTheory.Ar.HT
