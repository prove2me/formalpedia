-- Prove2me | solution 1 for PositivityTheory.HtPt.Qam.CoreP.tr_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:06:31.808241+00:00
-- url     : https://prove2.me/submissions/98297ad0-c453-45d5-b608-7bfdab314002

import Mathlib
import Definitions.hex_59.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TranslDiffEq
import Definitions.hex_61.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArtinSchreierCocycleRootStatement
import Definitions.hex_9b.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineBundleCocyclePullbackTransformStatement
import Definitions.hex_e0.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TruncatedExpansionPthPowerCoeffStatement
import Definitions.hex_cf.hex_73.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ZeroSectionSurjectiveStatement
import Definitions.hex_b9.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PowerSeriesExpansionInDeltaUniqueStatement
import Definitions.hex_e9.hex_be.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_QamCore
import Theorems.hex_3c.hex_6f.Thm_PositivityTheory_HtPt_Qam_CoreP_sum_pull
import Theorems.hex_aa.hex_ba.Thm_PositivityTheory_HtPt_Qam_CoreP_sum_trunc
import Theorems.hex_17.hex_ff.Thm_GlobalTheory_CompanionTheory_Ar_Coc_trY_dlt
import Theorems.hex_9b.hex_2d.Thm_GlobalTheory_CompanionTheory_Ar_Coc_trY_prZ
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Coc
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Qam PositivityTheory.HtPt.Qam.CoreP
variable {X0 : Scheme.{0}} (G : Over X0) {k : Type} [Field k] (x : Sp k ⟶ X0)
namespace PositivityTheory.HtPt.Qam.CoreP
theorem _root_.solution (p : ℕ) (hp : 1 ≤ p) (W : (pullback G.hom x).Opens)
    (h : prZ G x 1 ⁻¹ᵁ W ≤ trY G x p hp ⁻¹ᵁ (prZ G x p ⁻¹ᵁ W))
    (c : Fin (p + 1) → Γ(pullback G.hom x, W)) :
    ((trY G x p hp).appLE _ _ h).hom (∑ i, ((prZ G x p).app W).hom (c i) * dltOn G x p _ ^ (i : ℕ)) =
      ((prZ G x 1).app W).hom (c 0) + ((prZ G x 1).app W).hom (c ⟨1, by omega⟩) * dltOn G x 1 _ := by
  rw [sum_pull G x p (trY G x p hp) (prZ G x 1) (trY_prZ G x p hp) (dlt G x 1) (trY_dlt G x p hp) W _ h le_rfl c]
  have := sum_trunc (dltOn G x 1 (prZ G x 1 ⁻¹ᵁ W)) (dltOn_pow G x 1 _) p hp
    (fun i => ((prZ G x 1).app W).hom (c i))
  simp only [Scheme.Hom.app_eq_appLE] at this ⊢
  exact this
end PositivityTheory.HtPt.Qam.CoreP
