-- Prove2me | solution 1 for GlobalTheory.CovHt.RankInj.val_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-17T21:59:58.023818+00:00
-- url     : https://prove2.me/submissions/b3dc247e-aea8-4229-b934-81336bd58c8d

import Mathlib
import Definitions.hex_76.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeVolSlopeOfTendsto
import Definitions.hex_c5.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagComponentsBijectModuliComponentsStatement
import Definitions.hex_fc.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArcZeroCuspSec
import Definitions.hex_10.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TendstoPowMulExp
import Definitions.hex_90.hex_21.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueRuleOfRegular
import Definitions.hex_b3.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFrPtOfEigFrame
import Definitions.hex_27.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ThetaDictionaryComparison
import Definitions.hex_f9.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CanonicalExponents
import Definitions.hex_46.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComponentsPeterssonOrthogonalAndMasses
import Definitions.hex_38.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormRankLeSections
import Theorems.hex_0b.hex_07.Thm_GlobalTheory_CuspFrom_Vanish_FrameBC_at
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_42.hex_40.Thm_GlobalTheory_ShFam_FlagCpt_fromTest_and_val_laws
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField Filter Topology
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.BdArc
open ReciprocityTheory.ChartRestriction.G.FD (Data Frame Bor rmul lact mat col dmin Wt)
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.RankInj
open GlobalTheory.AllWt GlobalTheory.CovHt.Link
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ}
namespace GlobalTheory.CovHt.RankInj
theorem _root_.solution {Φ : s.Flag} (k : s.Comp) : (Φ.C k).val 0 = 0 := by
  have L := FlagCpt.fromTest_and_val_laws _ _ _ _ _ _ _ _ _ _ _ (Φ.C k)
  have := L.2.2.2.2 0 0
  rwa [smul_zero, map_zero, zero_mul] at this
end GlobalTheory.CovHt.RankInj
