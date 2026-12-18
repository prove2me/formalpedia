-- Prove2me | solution 1 for GlobalTheory.ChainPts.SysB.HT.muRoot_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T01:21:54.486505+00:00
-- url     : https://prove2.me/submissions/471956d9-58ab-4c02-804b-950c67ef1bc4

import Mathlib
import Definitions.hex_db.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActMatApply
import Definitions.hex_53.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaRingStatement
import Definitions.hex_85.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TorsionCharEqOfEqOnTorsion
import Definitions.hex_6b.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TorsionCharExtendsDivisibleLevel
import Definitions.hex_e7.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitOfPowEqOne
import Definitions.hex_fd.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCombInt
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_ca.hex_1e.Thm_GlobalTheory_AffineThickening_Lifts_zero
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_79.hex_f6.Thm_GlobalTheory_ArcPull_IsFibreIso_zero
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_76.hex_12.Thm_GlobalTheory_ProjVar_CxExt_induction
import Theorems.hex_97.hex_0c.Thm_GlobalTheory_RigidGeneric_Agr_zero
import Theorems.hex_b2.hex_00.Thm_GlobalTheory_SeriesValue_ValAt_succ
import Theorems.hex_9c.hex_57.Thm_GlobalTheory_SymLin_Rep_zero
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_f1.hex_03.Thm_ReciprocityTheory_L2DbarEstimates_Y_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry NumberField MonObj WithConv
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.GroupBplus GlobalTheory.LineNorm
open Formalism.MainNotions.DIV.Cons (intO SCF)
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.SysB GlobalTheory.ChainPts.SysB.HT
namespace GlobalTheory.ChainPts.SysB.HT
theorem _root_.solution {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] (ε : (PDivGroup.mu p A).Tate) (n k : ℕ) :
    muRoot (k • ε) n = muRoot ε n ^ k := by
  induction k with
  | zero => rw [zero_smul, muRoot_zero, pow_zero]
  | succ k ih => rw [succ_nsmul, muRoot_add, ih, pow_succ]
end GlobalTheory.ChainPts.SysB.HT
