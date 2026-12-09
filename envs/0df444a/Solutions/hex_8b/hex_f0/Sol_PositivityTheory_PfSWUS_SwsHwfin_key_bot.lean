-- Prove2me | solution 1 for PositivityTheory.PfSWUS.SwsHwfin.key_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-09T17:39:34.055785+00:00
-- url     : https://prove2.me/submissions/10ee4390-71a2-4c6d-b3f0-b4a22ae7bb25

import Definitions.hex_19.hex_c1.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_FockLatticeHeights_HWDefs
import Definitions.hex_ce.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelParabolicUnnMatrixBlockUpperTriangular
import Definitions.hex_40.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddEquivAddHaarCharMulVecArtinianReduced
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_41.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrablePowerNormCompact
import Definitions.hex_bc.hex_70.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_BlockMulVec_BotVBlk4MulVec
import Theorems.hex_c6.hex_92.Thm_PositivityTheory_PfSWUS_SwsHwfin_botV_blk4_mulVec
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.PfSWUS PositivityTheory.PfSWUS.SwsHwfin
open GlobalTheory.StdUnn NumberField IsDedekindDomain
variable {R : Type} {n : ℕ}
namespace PositivityTheory.PfSWUS.SwsHwfin
theorem _root_.solution [CommRing R] (b d A Bm : Matrix (Fin n) (Fin n) R) (Mk : Matrix (Fin (n + n)) (Fin (n + n)) R)
    (hg : blk4 0 1 (-1) (-b) = blk4 A Bm 0 d * Mk) (z : Fin (n + n) → R) :
    -topV z - b *ᵥ botV z = d *ᵥ botV (Mk *ᵥ z) := by
  have h : botV (blk4 0 1 (-1) (-b) *ᵥ z) = botV ((blk4 A Bm 0 d * Mk) *ᵥ z) := by rw [hg]
  rw [← Matrix.mulVec_mulVec, botV_blk4_mulVec, botV_blk4_mulVec, Matrix.zero_mulVec, zero_add, Matrix.neg_mulVec,
    Matrix.neg_mulVec, Matrix.one_mulVec] at h
  rw [sub_eq_add_neg, h]
end PositivityTheory.PfSWUS.SwsHwfin
