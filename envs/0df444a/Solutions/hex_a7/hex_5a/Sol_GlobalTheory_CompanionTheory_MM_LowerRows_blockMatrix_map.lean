-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MM.LowerRows.blockMatrix_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T17:07:17.970315+00:00
-- url     : https://prove2.me/submissions/1f145096-95c8-459b-819b-7963ae3e7883

import Mathlib
import Definitions.hex_54.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdjOne
import Definitions.hex_c6.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeImageLowerBlocks
import Theorems.hex_88.hex_4b.Thm_GlobalTheory_CovolumeOneSelfDual_unfold
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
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
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.IwaAd PositivityTheory.PfSWUS GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.MM
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MM GlobalTheory.CompanionTheory.MM.LowerRows
namespace GlobalTheory.CompanionTheory.MM.LowerRows
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) {n : ℕ}
    (a b c d : Matrix (Fin n) (Fin n) (HeckeCharacterZeroLocus.SiegelWeilU.AF F ⊗[F] E)) :
    (blk4 a b c d).map (compFin F E v) =
      blk4 (PositivityTheory.SiegelWeilFormula.Gen.matV v a) (PositivityTheory.SiegelWeilFormula.Gen.matV v b)
        (PositivityTheory.SiegelWeilFormula.Gen.matV v c) (PositivityTheory.SiegelWeilFormula.Gen.matV v d) := by
  unfold blk4
  rw [← Matrix.submatrix_map, Matrix.fromBlocks_map]
  rfl
end GlobalTheory.CompanionTheory.MM.LowerRows
