-- Prove2me | solution 1 for GlobalTheory.HolDict.TransvGroup.continuous_tvHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:17:47.221727+00:00
-- url     : https://prove2.me/submissions/b6c3feaf-a8d4-459b-add5-44c4e7b9d818

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_98.hex_75.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIsArchimedeanAdeleChartOfRealChart
import Definitions.hex_d3.hex_05.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsRealPointUnitaryWithComponents
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_0b.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicTransvectionSubgroupEqAdelesClosed
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.TransvGroup
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R] (σ : E →ₐ[F] E) {n : ℕ}
  {J N : Matrix (Fin n) (Fin n) E} {δ : E}
variable [TopologicalSpace R] [IsTopologicalRing R] [Module.Finite F E]
namespace GlobalTheory.HolDict.TransvGroup
theorem _root_.solution (hN : N * N = 0) (hJ : Formalism.UG.cT (σ : E →+* E) N * J = J * N) (hδ : σ δ = -δ) :
    Continuous (tvHom R σ hN hJ hδ : Multiplicative R → HA R σ J) := by
  haveI : IsModuleTopology R (R ⊗[F] E) := ⟨rfl⟩
  haveI : IsTopologicalRing (R ⊗[F] E) := IsModuleTopology.isTopologicalRing R _
  have h1 : Continuous fun s : Multiplicative R => (s.toAdd ⊗ₜ[F] δ : R ⊗[F] E) := by
    have h2 : Continuous fun a : Multiplicative R => a.toAdd • ((1 : R) ⊗ₜ[F] δ : R ⊗[F] E) :=
      continuous_smul.comp (continuous_toAdd.prodMk continuous_const)
    refine h2.congr fun a => ?_
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  refine Continuous.subtype_mk (Units.continuous_iff.2 ⟨?_, ?_⟩) _
  · exact continuous_const.add (h1.smul continuous_const)
  · exact continuous_const.add (h1.neg.smul continuous_const)
end GlobalTheory.HolDict.TransvGroup
