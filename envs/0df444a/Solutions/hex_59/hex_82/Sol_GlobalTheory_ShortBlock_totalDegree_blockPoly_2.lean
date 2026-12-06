-- Prove2me | solution 2 for GlobalTheory.ShortBlock.totalDegree_blockPoly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T22:22:42.136074+00:00
-- url     : https://prove2.me/submissions/380cea34-ea22-4bf2-85e1-07a3ad586915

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
import Theorems.hex_93.hex_ae.Thm_GlobalTheory_ShortBlock_col_injective
import Theorems.hex_d9.hex_4a.Thm_P2M_GlobalTheory_ShortBlock_natAdd_inj__84522aec20e7
import Theorems.hex_bc.hex_2d.Thm_P2M_GlobalTheory_ShortBlock_castAdd_inj__173cacd66531
import Theorems.hex_4b.hex_dd.Thm_GlobalTheory_ShortBlock_totalDegree_rename_eq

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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.ShortBlock
theorem _root_.solution {n₁ n₂ : ℕ} {P₁ : MvPolynomial (LtN Dw n₁) c.F} {P₂ : MvPolynomial (LtN Dw n₂) c.F}
    (h₁ : P₁ ≠ 0) (h₂ : P₂ ≠ 0) : (BlockLatticeAdmissibility.blockPoly P₁ P₂).totalDegree = P₁.totalDegree + P₂.totalDegree := by
  have hL : Function.Injective (BlockLatticeAdmissibility.letL Dw n₁ n₂) := col_injective castAdd_inj'
  have hR : Function.Injective (BlockLatticeAdmissibility.letR Dw n₁ n₂) := col_injective natAdd_inj'
  have h1' : rename (BlockLatticeAdmissibility.letL Dw n₁ n₂) P₁ ≠ 0 := fun h => h₁ (rename_injective _ hL (by rw [h, map_zero]))
  have h2' : rename (BlockLatticeAdmissibility.letR Dw n₁ n₂) P₂ ≠ 0 := fun h => h₂ (rename_injective _ hR (by rw [h, map_zero]))
  unfold BlockLatticeAdmissibility.blockPoly
  rw [totalDegree_mul_of_isDomain h1' h2', totalDegree_rename_eq hL, totalDegree_rename_eq hR]
end GlobalTheory.ShortBlock
