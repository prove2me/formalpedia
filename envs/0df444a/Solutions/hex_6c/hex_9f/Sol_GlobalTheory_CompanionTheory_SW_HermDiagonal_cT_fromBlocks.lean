-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.HermDiagonal.cT_fromBlocks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:53:13.437224+00:00
-- url     : https://prove2.me/submissions/e2eb566e-6009-4c4a-8ea2-b3df07e8a09c

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_0c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneVectorCcOfSiegelWeil
import Definitions.hex_b7.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnitaryOrbits_QuadFiniteDimensional
import Definitions.hex_75.hex_94.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HermitianDiagonalizeOverReducedTensor
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
variable (hs : ∀ z, s (s z) = z) (hR : ∀ r, s (algebraMap R A r) = algebraMap R A r)
  (t : A →ₗ[R] R) (ht : ∀ r, t (algebraMap R A r) = r) (hfix : ∀ z, s z = z → algebraMap R A (t z) = z)
  {θ : A} (hθ : IsUnit θ) (hsθ : s θ = -θ) (h2 : IsUnit (2 : A))
namespace GlobalTheory.CompanionTheory.SW.HermDiagonal
theorem _root_.solution {l m : Type} (a : Matrix l l A) (b : Matrix l m A) (c : Matrix m l A)
    (d : Matrix m m A) : cT s (fromBlocks a b c d) = fromBlocks (cT s a) (cT s c) (cT s b) (cT s d) := by
  rw [cT, Matrix.fromBlocks_map, Matrix.fromBlocks_transpose]
  rfl
end GlobalTheory.CompanionTheory.SW.HermDiagonal
