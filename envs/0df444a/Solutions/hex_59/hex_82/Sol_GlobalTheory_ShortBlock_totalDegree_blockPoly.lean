-- Prove2me | solution 1 for GlobalTheory.ShortBlock.totalDegree_blockPoly
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:55:54.612894+00:00
-- url     : https://prove2.me/submissions/1f5b7a96-20b1-436d-af2c-bcf5423888e3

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
import Definitions.hex_d7.hex_0f.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsThRule
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_e4.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_TwoWeightEqOneAddRoot
import Theorems.hex_93.hex_ae.Thm_GlobalTheory_ShortBlock_col_injective
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ShortBlock
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open MvPolynomial GlobalTheory.IndefiniteRowSideFullHecke
attribute [local instance] Over.cartesianMonoidalCategory
section Poly
variable {T : Type} {r : T → ℕ} {n m : ℕ} {k : Type} [Field k]
variable {n₁ n₂ : ℕ}
private theorem portHelper173cacd66531 : Function.Injective (Fin.castAdd n₂ : Fin n₁ → Fin (n₁ + n₂)) := by
  intro a b h
  apply Fin.ext
  have := congrArg Fin.val h
  simpa only [Fin.val_castAdd] using this
end Poly
end GlobalTheory.ShortBlock
end
end


section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ShortBlock
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open MvPolynomial GlobalTheory.IndefiniteRowSideFullHecke
attribute [local instance] Over.cartesianMonoidalCategory
section Poly
variable {T : Type} {r : T → ℕ} {n m : ℕ} {k : Type} [Field k]
variable {n₁ n₂ : ℕ}
private theorem portHelper84522aec20e7 : Function.Injective (Fin.natAdd n₁ : Fin n₂ → Fin (n₁ + n₂)) := by
  intro a b h
  apply Fin.ext
  have := congrArg Fin.val h
  simp only [Fin.val_natAdd] at this
  omega
end Poly
end GlobalTheory.ShortBlock
end
end


section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ShortBlock
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open MvPolynomial GlobalTheory.IndefiniteRowSideFullHecke
attribute [local instance] Over.cartesianMonoidalCategory
section Poly
variable {T : Type} {r : T → ℕ} {n m : ℕ} {k : Type} [Field k]
variable {n₁ n₂ : ℕ}
private theorem portHelper049858824408 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) (P : MvPolynomial σ k) :
    (rename f P).totalDegree = P.totalDegree := by
  classical
  unfold totalDegree
  rw [support_rename_of_injective hf, Finset.sup_image]
  congr 1
  ext m
  simp only [Function.comp_apply]
  exact Finsupp.sum_mapDomain_index_inj hf
end Poly
end GlobalTheory.ShortBlock
end
end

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

theorem solution {n₁ n₂ : ℕ} {P₁ : MvPolynomial (LtN Dw n₁) c.F} {P₂ : MvPolynomial (LtN Dw n₂) c.F}
    (h₁ : P₁ ≠ 0) (h₂ : P₂ ≠ 0) : (BlockLatticeAdmissibility.blockPoly P₁ P₂).totalDegree = P₁.totalDegree + P₂.totalDegree := by
  have hL : Function.Injective (BlockLatticeAdmissibility.letL Dw n₁ n₂) := col_injective GlobalTheory.ShortBlock.portHelper173cacd66531
  have hR : Function.Injective (BlockLatticeAdmissibility.letR Dw n₁ n₂) := col_injective GlobalTheory.ShortBlock.portHelper84522aec20e7
  have h1' : rename (BlockLatticeAdmissibility.letL Dw n₁ n₂) P₁ ≠ 0 := fun h => h₁ (rename_injective _ hL (by rw [h, map_zero]))
  have h2' : rename (BlockLatticeAdmissibility.letR Dw n₁ n₂) P₂ ≠ 0 := fun h => h₂ (rename_injective _ hR (by rw [h, map_zero]))
  unfold BlockLatticeAdmissibility.blockPoly
  rw [totalDegree_mul_of_isDomain h1' h2', GlobalTheory.ShortBlock.portHelper049858824408 hL, GlobalTheory.ShortBlock.portHelper049858824408 hR]
