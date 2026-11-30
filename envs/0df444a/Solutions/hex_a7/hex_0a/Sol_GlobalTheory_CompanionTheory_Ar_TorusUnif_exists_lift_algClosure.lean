-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TorusUnif.exists_lift_algClosure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:13:41.990672+00:00
-- url     : https://prove2.me/submissions/4461409d-d5d0-4c3a-aac4-cc6f235328b9

import Mathlib
import Definitions.hex_68.hex_76.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_FiniteSurjectivePointLift
import Definitions.hex_1b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ToXQFst
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_cc.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteSurjectiveLiftsPoints
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_66.hex_1f.Thm_PositivityTheory_Xgn_finite_surjective_point_lift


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
open GlobalTheory.CompanionTheory.Ar.TorusUnif
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TorusUnif
namespace GlobalTheory.CompanionTheory.Ar.TorusUnif
theorem _root_.solution : ∀ (Z' Z : Scheme.{0}) (π : Z' ⟶ Z), IsFinite π → Surjective π → ∀ (L : Type) [Field L] (zZ : Sp L ⟶ Z),
    ∃ x : Sp (AlgebraicClosure L) ⟶ Z', x ≫ π = spMap (algebraMap L (AlgebraicClosure L)) ≫ zZ :=
  PositivityTheory.Xgn.finite_surjective_point_lift
end GlobalTheory.CompanionTheory.Ar.TorusUnif
