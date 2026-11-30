-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.Arch.CocharsBC.isTanAt_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:21:04.224489+00:00
-- url     : https://prove2.me/submissions/39452e69-21a1-4de5-9072-632bbceb734a

import Mathlib
import Definitions.hex_42.hex_26.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusOver
import Definitions.hex_fa.hex_fc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLieLieModel
import Definitions.hex_22.hex_84.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusOverLieModelBaseChange
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.PtHt GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.Arch GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.Arch.CocharsBC
open GlobalTheory.CompanionTheory.Ar.TorusModel
namespace GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.Arch.CocharsBC
theorem _root_.solution {S : Scheme.{0}} {R : Type} [CommRing R] {H G : Over S} [GrpObj H] [GrpObj G] (i : H ⟶ G)
    [IsMonHom i] (x : Sp R ⟶ S) (v : epsAt x ⟶ H) (hv : IsTanAt H x v) : IsTanAt G x (v ≫ i) := by
  unfold IsTanAt at hv ⊢
  rw [Over.comp_left, ← Category.assoc, hv, ← Over.comp_left, MonObj.one_comp]
end GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.Arch.CocharsBC
