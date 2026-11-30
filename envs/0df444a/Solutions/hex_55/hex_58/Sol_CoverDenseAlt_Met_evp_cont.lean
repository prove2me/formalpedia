-- Prove2me | solution 1 for CoverDenseAlt.Met.evp_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:45:56.208664+00:00
-- url     : https://prove2.me/submissions/6c451f67-28a6-49bc-8b0f-3ad3bc33550a

import Definitions.hex_a5.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsClosureCoords
import Definitions.hex_52.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SegreChartBundle
import Definitions.hex_59.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingPointsExistsUniqueStatement
import Definitions.hex_ae.hex_60.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_RhoEventually
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CoverDenseAlt CoverDenseAlt.Met
open GlobalTheory.CompanionTheory.Ar.RootHt GlobalTheory.CompanionTheory.Ar.RootHt.ArchC
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
omit [∀ k, Fintype (J k)]
namespace CoverDenseAlt.Met
theorem _root_.solution (c : (k : K) → J k) (P : MvPolynomial ((k : K) → J k) ℤ) {w : (Σ k, J k) → ℂ}
    (hc : ∀ k, w ⟨k, c k⟩ ≠ 0) : ContinuousAt (evp c P) w := by
  have hρ : ∀ c', ContinuousAt (fun v : (Σ k, J k) → ℂ => segreRatio c c' v) w := fun c' =>
    tendsto_finset_prod _ fun k _ =>
      ContinuousAt.div (continuous_apply _).continuousAt (continuous_apply _).continuousAt (hc k)
  have e : evp c P =
      fun v => MvPolynomial.eval (fun c' => segreRatio c c' v) (MvPolynomial.map (algebraMap ℤ ℂ) P) := by
    funext v
    rw [MvPolynomial.eval_map, evp, MvPolynomial.aeval_def]
  rw [e]
  exact ContinuousAt.comp (f := fun v : (Σ k, J k) → ℂ => fun c' => segreRatio c c' v)
    (g := fun u => MvPolynomial.eval u (MvPolynomial.map (algebraMap ℤ ℂ) P))
    (MvPolynomial.continuous_eval _).continuousAt (continuousAt_pi.2 hρ)
end CoverDenseAlt.Met
