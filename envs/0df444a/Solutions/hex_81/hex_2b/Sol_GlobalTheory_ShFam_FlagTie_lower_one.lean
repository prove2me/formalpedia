-- Prove2me | solution 1 for GlobalTheory.ShFam.FlagTie.lower_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T01:44:13.492496+00:00
-- url     : https://prove2.me/submissions/2068e2cd-2a83-416d-9754-39830f9b10f7

import Definitions.hex_2d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLieBase
import Definitions.hex_68.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFullFlagFamilyLieCompatibleGraded

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.LieBase
open Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory.Cartier
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.FlagTie
variable {ι : Type} {m : ι → ℕ} {K : Type} [Field K]
namespace GlobalTheory.ShFam.FlagTie
theorem _root_.solution : Lower (1 : Mat m K) := fun _ _ _ hik => Matrix.one_apply_ne hik.ne
end GlobalTheory.ShFam.FlagTie
