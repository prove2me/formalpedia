-- Prove2me | solution 1 for GlobalTheory.ShortBlock.zCard_block
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:47:24.703458+00:00
-- url     : https://prove2.me/submissions/64f063ae-bbc4-49b2-8dd6-e220a3aa05ca

import Mathlib
import Definitions.hex_68.hex_ac.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_BlockPolyLevelMove
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a0.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_BlockHarmLevOfBlockHarm
import Definitions.hex_bd.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ShortThetaValueExistsUniqueNaturalOfLaws
import Definitions.hex_9b.hex_83.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ShortThetaSumEqOfWitnessesCommonAlgebra
import Definitions.hex_e9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFramedPointBaseChangeAlgHom
import Definitions.hex_13.hex_08.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_InZhGeoInjStable
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_4c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ShortSeriesBlockProduct
import Theorems.hex_d0.hex_f5.Thm_GlobalTheory_ShortBlock_index_block
import Theorems.hex_d4.hex_ad.Thm_GlobalTheory_ShortBlock_mem_smul_std_block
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
open GlobalTheory GlobalTheory.ShortBlock
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open MvPolynomial GlobalTheory.IndefiniteRowSideFullHecke
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] {n₁ n₂ : ℕ}
theorem solution (Λ₁ : GenLat E n₁) (Λ₂ : GenLat E n₂) (N r : ℕ) :
    (BlockLatticeAdmissibility.blockLat Λ₁ Λ₂).zCard N r = Λ₁.zCard N r * Λ₂.zCard N r := by
  unfold GenLat.zCard
  rw [← mul_pow]
  congr 1
  apply index_block
  · intro v
    simp only [Submodule.mem_toAddSubgroup]
    exact mem_smul_std_block _ v
  · intro v
    simp only [Submodule.mem_toAddSubgroup]
    exact Iff.rfl
