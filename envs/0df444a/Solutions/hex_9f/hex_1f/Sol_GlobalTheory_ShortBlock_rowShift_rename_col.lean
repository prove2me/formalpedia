-- Prove2me | solution 1 for GlobalTheory.ShortBlock.rowShift_rename_col
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:04:31.718006+00:00
-- url     : https://prove2.me/submissions/07644700-1683-46e3-9f54-75fa89484b4d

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
variable {T : Type} {r : T → ℕ} {n m : ℕ} {k : Type} [Field k]
theorem solution (g : Fin n → Fin m) (σ : T) (i i' : Fin (r σ)) (t : k)
    (P : MvPolynomial (Letter T r n) k) :
    rowShift r m k σ i i' t (rename (col g) P) = rename (col g) (rowShift r n k σ i i' t P) := by
  unfold rowShift
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  congr 1
  apply MvPolynomial.algHom_ext
  rintro ⟨τ, j, x⟩
  simp only [AlgHom.comp_apply, rename_X, aeval_X, col]
  by_cases h : ∃ b, (⟨τ, (j, x)⟩ : Formalism.L2.Pj.Letter T r n) = ⟨σ, (i, b)⟩
  · obtain ⟨b, hb⟩ := h
    simp only [Sigma.mk.inj_iff] at hb
    obtain ⟨rfl, hb⟩ := hb
    simp only [heq_eq_eq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [if_pos ⟨g x, rfl⟩, if_pos ⟨x, rfl⟩]
    simp [col]
  · have h' : ¬ ∃ b, (⟨τ, (j, g x)⟩ : Formalism.L2.Pj.Letter T r m) = ⟨σ, (i, b)⟩ := by
      rintro ⟨b, hb⟩
      simp only [Sigma.mk.inj_iff] at hb
      obtain ⟨rfl, hb⟩ := hb
      simp only [heq_eq_eq, Prod.mk.injEq] at hb
      exact h ⟨x, by rw [hb.1]⟩
    rw [if_neg h, if_neg h']
    simp [col]
