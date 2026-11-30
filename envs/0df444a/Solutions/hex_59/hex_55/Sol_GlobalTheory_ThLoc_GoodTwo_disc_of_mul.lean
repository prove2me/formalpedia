-- Prove2me | solution 1 for GlobalTheory.ThLoc.GoodTwo.disc_of_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T04:42:27.647684+00:00
-- url     : https://prove2.me/submissions/4d64cba8-3f61-4e64-a6d1-2d6e4cabe2c7

import Mathlib
import Definitions.hex_71.hex_f3.Def_Formalism_PeriodIntegrals_GoodTwo
import Definitions.hex_78.hex_7e.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_Deuring
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_72.hex_eb.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_StatementH
import Definitions.hex_db.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ChainPC
import Definitions.hex_0d.hex_39.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ExistsNormEqTwoPow
import Definitions.hex_3e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsGoodReductionAlgebraicWeierstrassModel
import Definitions.hex_dd.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsUnitConjugateNormTwoPowerTwoAdic
import Theorems.hex_3e.hex_5d.Thm_Formalism_L2_Th1_F_homogeneity
import Theorems.hex_84.hex_87.Thm_Formalism_L2_Th1_F_latticeOnly


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open Filter Topology
open GlobalTheory GlobalTheory.ThLoc GlobalTheory.ThLoc.GoodTwo
open PI.GoodTwo
open Formalism.L2.Th1.CM (HasCMBy omegaK jInv)
open Formalism.L2.Th1.F (scalePair)
namespace GlobalTheory.ThLoc.GoodTwo
theorem _root_.solution (L M : PeriodPair) (π : ℂ) (hπ : π ≠ 0) (hM : ∀ z, z ∈ M.lattice ↔ π * z ∈ L.lattice) :
    disc M = π ^ 12 * disc L := by
  have hinv : π⁻¹ ≠ 0 := inv_ne_zero hπ
  have hH := Formalism.L2.Th1.F.homogeneity L π⁻¹ hinv
  have hlat : M.lattice = (scalePair L π⁻¹ hinv).lattice := by
    ext z
    rw [hM z, hH.1 z, inv_inv]
  have hO := Formalism.L2.Th1.F.latticeOnly M (scalePair L π⁻¹ hinv) hlat
  obtain ⟨-, -, -, -, -, -, -, hg2, hg3⟩ := hO
  obtain ⟨-, -, -, -, -, -, -, -, -, h2, h3⟩ := hH
  unfold disc
  rw [hg2, hg3, h2, h3]
  field_simp
end GlobalTheory.ThLoc.GoodTwo
