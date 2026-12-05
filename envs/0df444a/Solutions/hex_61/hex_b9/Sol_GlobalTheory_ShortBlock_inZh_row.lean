-- Prove2me | solution 1 for GlobalTheory.ShortBlock.inZh_row
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:37:01.862485+00:00
-- url     : https://prove2.me/submissions/82b28901-9a0c-41aa-b93b-7516a5b7a01b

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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
theorem solution {n : ℕ} {Λ : GenLat E n} {N : ℕ} {T : Over Xo.X} {a : Fin n → (T ⟶ Xo.univ.t.G)}
    (ha : InZh Xo Λ N a) (ρ : Fin n → E) (hρ : ∀ v ∈ Λ.La, ρ ⬝ᵥ v ∈ (1 : Submodule (𝓞 E) E))
    (cm : Fin n → 𝓞 E) (hcm : ∀ j, (cm j : E) = (N : E) * ρ j) :
    ∏ j, a j ≫ Xo.univ.t.act.act (cm j) = 1 := by
  unfold InZh at ha
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have key := ha.2 (Matrix.of fun _ j => ρ j) ?_ (fun _ j => cm j) (fun i j => by simp [hcm]) ⟨0, hn⟩
    · rw [List.prod_ofFn] at key
      simpa using key
    · intro v hv
      unfold stdLat
      rw [Submodule.mem_pi]
      intro i _
      exact hρ v hv
