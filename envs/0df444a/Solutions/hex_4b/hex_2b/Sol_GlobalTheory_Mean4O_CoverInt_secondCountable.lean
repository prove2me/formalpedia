-- Prove2me | solution 1 for GlobalTheory.Mean4O.CoverInt.secondCountable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:42:05.885998+00:00
-- url     : https://prove2.me/submissions/e67118bd-467b-46a8-875a-29d93abe1ac3

import Mathlib
import Definitions.hex_bd.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemTChartSource
import Definitions.hex_7a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportedChartHolomorphicCompatStatement
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictChernPart
import Definitions.hex_49.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MIntEqDifferencePotentialMeasures
import Theorems.hex_32.hex_87.Thm_GlobalTheory_CxPts_secondCountableTopology_of_isProjOver
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_96.hex_b7.Thm_GlobalTheory_Points_PtsOver_secondCountableTopology
import Theorems.hex_44.hex_17.Thm_ReciprocityTheory_AnForm_R_WData_isEmbedding


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.Mean4 GlobalTheory.Mean4O
open MeasureTheory GlobalTheory.ChartGlue GlobalTheory.Mean4O.CoverInt
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.CoverInt
variable {F : Type} [Field F] [NumberField F] {Y : Var F} {e : ℕ} {M : Man e}
namespace GlobalTheory.Mean4O.CoverInt
theorem _root_.solution (I : ManIs M Y) (a : Fin (M.n + 1)) : SecondCountableTopology (M.X a) :=
  have : SecondCountableTopology (Pts Y (I.ε a)) :=
    CxPts.secondCountableTopology_of_isProjOver _ Y.isProjOver
  (I.pt a).isEmbedding.secondCountableTopology
end GlobalTheory.Mean4O.CoverInt
