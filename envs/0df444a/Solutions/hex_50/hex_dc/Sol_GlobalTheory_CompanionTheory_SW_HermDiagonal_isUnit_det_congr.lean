-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.HermDiagonal.isUnit_det_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:27:05.562377+00:00
-- url     : https://prove2.me/submissions/7138dabc-16e4-4c4e-96af-fe29778df70c

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_0c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneVectorCcOfSiegelWeil
import Definitions.hex_b7.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnitaryOrbits_QuadFiniteDimensional
import Definitions.hex_75.hex_94.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HermitianDiagonalizeOverReducedTensor
import Theorems.hex_dc.hex_f2.Thm_GlobalTheory_CompanionTheory_SW_HermDiagonal_det_cT
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.HermDiagonal
open HeckeCharacterZeroLocus.SiegelWeilU Matrix
open scoped TensorProduct
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (s : A →+* A)
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {s}
namespace GlobalTheory.CompanionTheory.SW.HermDiagonal
theorem _root_.solution (S g : Matrix ι ι A) (hS : IsUnit S.det) (hg : IsUnit g.det) :
    IsUnit (cT s g * S * g).det := by
  rw [Matrix.det_mul, Matrix.det_mul, det_cT]
  exact ((hg.map s).mul hS).mul hg
end GlobalTheory.CompanionTheory.SW.HermDiagonal
