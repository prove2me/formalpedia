-- Prove2me | solution 1 for GlobalTheory.LiftScalarL.scalar_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:59:09.945703+00:00
-- url     : https://prove2.me/submissions/f07bacba-1e58-40f3-b2f0-39d2201ccedd

import Mathlib
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_c6.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralTsumOfFactor
import Definitions.hex_c1.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicScalarBase
import Definitions.hex_6e.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormLiftFormsFiniteGroupAction
import Definitions.hex_1f.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PrimeToHostCore
import Theorems.hex_3f.hex_3e.Thm_GlobalTheory_LiftScalarL_chr_core
import Theorems.hex_96.hex_0d.Thm_GlobalTheory_LiftScalarL_isLift_core
import Theorems.hex_7d.hex_aa.Thm_GlobalTheory_LiftScalarL_isLiftDataC_base
import Theorems.hex_ac.hex_f7.Thm_GlobalTheory_LiftScalarL_card_triv
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_9b.hex_c8.Thm_Formalism_L2_Col_CoefPk_finrank_pos
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e1.hex_02.Thm_GlobalTheory_LiftScalarL_scalar_of_data


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
open scoped TensorProduct InnerProductSpace
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.AdelicScalar GlobalTheory.LiftRows
open GlobalTheory GlobalTheory.LiftScalarL
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
namespace GlobalTheory.LiftScalarL
theorem _root_.solution {F : Face D A} (hS : SourceLevelLawC R F) (hI : InnerProductFormulaC R F) (hFo : FockCoefficientC R F)
    (hZ : FiniteZetaL R F) (hL : LevelIndexNormC R F) (hδ : RealLowestKTypeCoeffSquareIntegrable R) (h : GlobalTheory.Hk3.Core R F) (hc : D.host.ccK = ⊤) :
    ∃ a : Fin D.R.m → ℝ, (∀ i, 0 < a i) ∧ ∀ i t (th : (R.HV i t).H →ₗ[ℂ] (R.HW i (sg0 D A)).H),
      (∀ x, (R.HW i (sg0 D A)).e (th x) = R.thF i t x) → ∀ c, typePart R i (sg0 D A) t R.triv c ≠ ⊥ →
      ∃ z : ℝ, IsLval R i t c z ∧
        ∀ x ∈ typePart R i (sg0 D A) t R.triv c, th (LinearMap.adjoint th x) = ((a i * z : ℝ) : ℂ) • x := by
  refine (scalar_of_data R hS hI hFo hZ hL hδ h.models.vpos).elim fun a ha => ?_
  refine ⟨fun i => a i (sg0 D A) * Module.finrank ℂ (R.cV i).W * Nat.card (R.triv).H, fun i => ?_, fun i t th hth c hne => ?_⟩
  · haveI : Nontrivial (R.cV i).W := (h.models.cV i).2.2.2.1
    exact mul_pos (mul_pos (ha.1 i _) (by exact_mod_cast Module.finrank_pos)) (by rw [card_triv, Nat.cast_one]; exact one_pos)
  have key := ha.2 i t _ _ _ _ _ _ _ _ _ _ _ _ (isLiftDataC_base R h hc i t) (R.νV i t) (R.fdV i t) (h.models.νV i t) _
    (R.B.L i t).pres.y (R.B.L i t).pres.reps (R.HV i t) (by rw [chr_core R h]; exact h.models.HV i t) th
    (isLift_core R h i t th hth) c hne
  exact key.elim fun B hB => hB.elim fun z hz => ⟨z, ⟨B, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1⟩, hz.2.2.2.2⟩
end GlobalTheory.LiftScalarL
