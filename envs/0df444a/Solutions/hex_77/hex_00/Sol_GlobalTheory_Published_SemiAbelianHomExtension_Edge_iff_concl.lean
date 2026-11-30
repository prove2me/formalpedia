-- Prove2me | solution 1 for GlobalTheory.Published.SemiAbelianHomExtension.Edge.iff_concl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:43:46.164316+00:00
-- url     : https://prove2.me/submissions/fbdfc847-a4d9-498a-82fc-bb7ae4ec2afd

import Mathlib
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_30.hex_ff.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_IsSemiAbelianUnit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.SemiAbelianHomExtension GlobalTheory.Published.SemiAbelianHomExtension.Edge
open GlobalTheory.ExtUnique
namespace GlobalTheory.Published.SemiAbelianHomExtension.Edge
theorem _root_.solution : SemiAbelianHomExtension ↔
    ∀ (S : Scheme.{0}) [AlgebraicGeometry.IsNoetherian S], ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme S →
      ∀ (U : S.Opens), Dense (U : Set S) → ∀ (G H : Over S) [GrpObj G] [GrpObj H],
        IsSemiAbelian G → IsSemiAbelian H → Concl U G H := Iff.rfl
end GlobalTheory.Published.SemiAbelianHomExtension.Edge
