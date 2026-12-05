-- Prove2me | solution 1 for GlobalTheory.RatAut.exists_idempotentUnitEmbeddings_character_relation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T22:50:02.17955+00:00
-- url     : https://prove2.me/submissions/91c96ec1-2123-48f4-a1d9-64d26f6f78b9

import Mathlib
import Definitions.hex_d8.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDetSmulSubOne
import Definitions.hex_e8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussSumNondegenerateFiniteHermitianModuleStatement
import Definitions.hex_fc.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexMapNsmulComapEqAbsNormDetStatement
import Definitions.hex_e1.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalLatticeSelfDualFgFullIndexStatement
import Definitions.hex_41.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralGaussianRealIsometryNoFixedStatement
import Definitions.hex_30.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaTildeHeckeCharSplitMulSignOfNormFormulaStatement
import Definitions.hex_aa.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCartanInvolutionCommQuasiReflectionStatement
import Definitions.hex_c5.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalIsometryVacuumScalarGaussSumIntegralStatement
import Definitions.hex_b6.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteWeilRepEqLatticeIntertwinerMulCharacterStatement
import Definitions.hex_4a.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSubstitutionThetaHeisenbergUnitaryStatement
import Definitions.hex_3b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchurLemmaThetaFunctionsOrientedPairStatement
import Definitions.hex_4e.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitCharacter
import Definitions.hex_b2.hex_40.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryMatrixEqProdQuasiReflections
import Definitions.hex_a4.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryQuasiReflectionLaws
import Definitions.hex_6c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MapFinNeg
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_8c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsThetaFunNeZero
import Definitions.hex_a7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CmHostImaginaryGeneratorNeZero
import Definitions.hex_d4.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDistributionInvariantRationalTarget
import Theorems.hex_62.hex_c8.Thm_GlobalTheory_RatAut_cut_add
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct Kronecker ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RatAut
open GlobalTheory.WeilParts GlobalTheory.FinWeil GlobalTheory.FinWeilO GlobalTheory.FockCompare GlobalTheory.VacUnique GlobalTheory.SplitScalar
variable {D : D7}
open GlobalTheory.SplitDetChar
namespace GlobalTheory.RatAut
theorem _root_.solution {R E H : Type} [CommRing R] [Field E] [StarRing E] [CommGroup H] (σ : R →+* R)
    (hσ : ∀ x, σ (σ x) = x) (j : E →+* R) (hj : ∀ x, σ (j x) = j (star x)) (η : Rˣ →* H)
    (hη : ∀ x y : Rˣ, (y : R) = x * σ x → η y = 1) {ε : R} (h1 : ε * ε = ε) (h2 : ε * σ ε = 0) :
    ∃ (c c' : Eˣ →* Rˣ), (∀ u, (c u : R) = ε * j u + (1 - ε)) ∧
      (∀ u, (c' u : R) = (ε + σ ε) * j u + (1 - (ε + σ ε))) ∧ ∀ u, η (c' u) * η (c (star u)) = η (c u) := by
  have h3 : σ ε * σ ε = σ ε := by rw [← map_mul, h1]
  have h4 : (ε + σ ε) * (ε + σ ε) = ε + σ ε := by linear_combination h1 + h3 + 2 * h2
  let i : Eˣ →* Rˣ := Units.map j.toMonoidHom
  refine ⟨(cut ε h1).comp i, (cut _ h4).comp i, fun _ => rfl, fun _ => rfl, fun u => ?_⟩
  have e1 := cut_add h1 h3 h2 h4 (i u)
  have e3 : (cut ε h1 (i (star u)) : R) = σ (cut _ h3 (i u) : R) := by
    show ε * j (star (u : E)) + (1 - ε) = σ (σ ε * j u + (1 - σ ε))
    rw [map_add, map_mul, map_sub, map_one, hσ, hj]
  have e2 := hη (cut _ h3 (i u)) (cut _ h3 (i u) * cut ε h1 (i (star u))) (by rw [Units.val_mul, e3])
  show η (cut _ h4 (i u)) * η (cut ε h1 (i (star u))) = η (cut ε h1 (i u))
  rw [e1, map_mul, mul_assoc, ← map_mul, e2, mul_one]
end GlobalTheory.RatAut
