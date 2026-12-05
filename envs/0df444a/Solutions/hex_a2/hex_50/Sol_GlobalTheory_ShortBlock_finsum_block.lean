-- Prove2me | solution 1 for GlobalTheory.ShortBlock.finsum_block
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:16:58.733335+00:00
-- url     : https://prove2.me/submissions/031cb25e-e482-4af8-b43b-eefb33456901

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
theorem solution {K S Q J J₁ J₂ : Type} [Field K] [CommRing S] [Algebra K S] [Finite Q] [Fintype J] [Fintype J₁]
    [Fintype J₂] (e : J ≃ J₁ × J₂) {n₁ n₂ : ℕ} (w₁ : (Fin n₁ → Q) → K) (w₂ : (Fin n₂ → Q) → K)
    (A₁ : (Fin n₁ → Q) → J₁ → S) (A₂ : (Fin n₂ → Q) → J₂ → S) :
    ∑ᶠ q : Fin (n₁ + n₂) → Q,
        algebraMap K S (w₁ (fun i => q (Fin.castAdd n₂ i)) * w₂ (fun j => q (Fin.natAdd n₁ j))) *
          ∑ i, A₁ (fun i => q (Fin.castAdd n₂ i)) (e i).1 * A₂ (fun j => q (Fin.natAdd n₁ j)) (e i).2 =
      (∑ᶠ q, algebraMap K S (w₁ q) * ∑ i, A₁ q i) * ∑ᶠ q, algebraMap K S (w₂ q) * ∑ i, A₂ q i := by
  classical
  haveI : Fintype Q := Fintype.ofFinite Q
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  let eq : (Fin (n₁ + n₂) → Q) ≃ (Fin n₁ → Q) × (Fin n₂ → Q) :=
    { toFun := fun q => (fun i => q (Fin.castAdd n₂ i), fun j => q (Fin.natAdd n₁ j))
      invFun := fun p => Fin.append p.1 p.2
      left_inv := by
        intro q
        funext i
        refine Fin.addCases (fun i => ?_) (fun j => ?_) i
        · simp
        · simp
      right_inv := by
        intro p
        ext i <;> simp }
  refine Fintype.sum_equiv eq _ _ (fun q => ?_)
  simp only [eq, Equiv.coe_fn_mk]
  have hJ : ∀ (a : Fin n₁ → Q) (b : Fin n₂ → Q), ∑ i : J, A₁ a (e i).1 * A₂ b (e i).2 = (∑ i, A₁ a i) * ∑ j, A₂ b j := by
    intro a b
    rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [hJ, map_mul]
  ring
