-- Prove2me | solution 1 for GlobalTheory.InvHermSiegel.tauU_isSymm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T19:34:54.982412+00:00
-- url     : https://prove2.me/submissions/f2d285cc-224d-4ef6-a49f-43e11700b827

import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_ca.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryInvariantHermitianFormSymmEqSmulTrace
import Definitions.hex_76.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PosDefEqMulTransposeStatement
import Definitions.hex_68.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelActionFormulaAndDerivativeStatement
import Definitions.hex_b5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymplecticFixingIWithDerivativeStatement
import Definitions.hex_b8.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelDensityInvariantAffineStatement
import Definitions.hex_c5.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticInvariantHermitianFunction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ArInt GlobalTheory.TorsionForm GlobalTheory.ThetaRR
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt stdLat symMat tauU siegel symPart ChernIsFlat IsMetric InducesPolarisation cov)
open ReciprocityTheory.L2DbarEstimates (V)
open Filter Topology
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.InvHermSiegel
namespace GlobalTheory.InvHermSiegel
theorem _root_.solution {g : ℕ} (u : symMat g) : (tauU u).IsSymm := by
  have hu : ∀ a b, u.1 a b = u.1 b a := u.2
  exact Matrix.IsSymm.ext fun i j => hu j i
end GlobalTheory.InvHermSiegel
