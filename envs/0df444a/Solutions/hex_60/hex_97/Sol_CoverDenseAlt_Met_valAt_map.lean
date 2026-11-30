-- Prove2me | solution 1 for CoverDenseAlt.Met.valAt_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:46:19.915735+00:00
-- url     : https://prove2.me/submissions/24f4676b-8d59-4a64-8cd3-38694cfaa57d

import Definitions.hex_44.hex_02.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalAtLocalRing
import Definitions.hex_74.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeFrameSpecializes
import Definitions.hex_52.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SegreChartBundle
import Definitions.hex_66.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsAtSmul
import Definitions.hex_db.hex_1c.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_FrameBasis
import Theorems.hex_a2.hex_fa.Thm_CoverDenseAlt_Met_extends_map
import Theorems.hex_51.hex_b7.Thm_CoverDenseAlt_Met_centre_map
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open GlobalTheory.CompanionTheory.Ar.RootHt
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X} {G : Over X} [GrpObj G]
  {Li : Type} [AddCommGroup Li] [Module Ω Li] {r : ℕ}
namespace CoverDenseAlt.Met
theorem _root_.solution (τ : ℂ →+* ℂ) (M : LieModel G ξ Li) {z z' : Sp ℂ ⟶ X} (hz : spMap τ ≫ z = z') (e : Li)
    (w : epsAt z ⟶ G) (w' : epsAt z' ⟶ G) (hw' : w'.left = spMap (dualMap τ) ≫ w.left)
    (hw : M.ValAt z e w) : M.ValAt z' e w' := by
  subst hz
  obtain ⟨h, v, hv, hl⟩ := hw
  have hc := centre_map τ z
  have h' : genPt ξ ⤳ centre (spMap τ ≫ z) := hc ▸ h
  obtain ⟨v', hv', hl'⟩ := extends_map τ M hc.symm h h' e v hv (Scheme.stalkClosedPointTo z)
    (Scheme.stalkClosedPointTo (spMap τ ≫ z)) (by
      refine (Scheme.Spec_stalkClosedPointTo_fromSpecStalk (spMap τ ≫ z)).trans ?_
      exact congrArg (spMap τ ≫ ·) (Scheme.Spec_stalkClosedPointTo_fromSpecStalk z).symm)
  refine ⟨h', v', hv', ?_⟩
  rw [hw', hl]
  exact hl'.symm
end CoverDenseAlt.Met
