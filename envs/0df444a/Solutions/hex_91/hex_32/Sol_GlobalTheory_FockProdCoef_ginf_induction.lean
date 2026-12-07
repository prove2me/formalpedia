-- Prove2me | solution 1 for GlobalTheory.FockProdCoef.ginf_induction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:37:04.646325+00:00
-- url     : https://prove2.me/submissions/fd6748da-7c9e-48ff-a797-3c62667b6714

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_af.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockOperatorsDistinctRealPlacesCommuteThetaStatement
import Definitions.hex_75.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockCoefficientRealPlaceTwoVacuaStatement
import Definitions.hex_f5.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaFunctionEqZeroOfMeanSquareZero
import Definitions.hex_fe.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfPderivStable
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_23.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaInnerFockProductEqProdRealPlaces
import Theorems.hex_37.hex_96.Thm_GlobalTheory_FockCompare_RealAction_infMat_mem_UH
import Theorems.hex_2a.hex_af.Thm_GlobalTheory_PointAtPlaceHom_atTau_spec
import Theorems.hex_a8.hex_ec.Thm_GlobalTheory_PointAtPlaceHom_infMat_mul
import Theorems.hex_3e.hex_08.Thm_GlobalTheory_PointAtPlaceHom_infMat_one
import Theorems.hex_16.hex_23.Thm_GlobalTheory_PointAtPlace_eq_one_of_mem
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_c8.hex_7c.Thm_GlobalTheory_SmoothForms_RealPts_glue
import Theorems.hex_9f.hex_3e.Thm_GlobalTheory_SplitCentral_hmul
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.PairLift GlobalTheory.Chain.RealIt
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FockProdCoef
variable {D : D7}
namespace GlobalTheory.FockProdCoef
theorem _root_.solution {θ : InfFam D} (hθ : IsInfFam θ) (V : HSp D) (p : GA D V → Prop) (h1 : p 1)
    (hmul : ∀ a b, p a → p b → p (a * b)) (A : Finset D.what₂.Tau)
    (hat : ∀ τ ∈ A, ∀ k ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ), p (atTau θ V τ k)) :
    ∀ g ∈ GinfC V, (∀ τ ∉ A, Formalism.MainNotions.StandardLattice.infMat D.sp.cm.sig V.gram (θ τ) g = 1) → p g := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    intro g hg h1'
    have : g = 1 := GlobalTheory.PointAtPlace.eq_one_of_mem V g
      ((GlobalTheory.SmoothForms.RealPts.glue θ hθ V).1 g fun τ => h1' τ (Finset.notMem_empty τ)) hg
    rw [this]; exact h1
  | insert τ A hτ ih =>
    intro g hg h1'
    have hu := GlobalTheory.FockCompare.RealAction.infMat_mem_UH hθ V g τ
    have ha := GlobalTheory.PointAtPlaceHom.atTau_spec hθ V τ hu
    set a := atTau θ V τ (Formalism.MainNotions.StandardLattice.infMat D.sp.cm.sig V.gram (θ τ) g) with ha_def
    have hinv : ∀ φ, Formalism.MainNotions.StandardLattice.infMat D.sp.cm.sig V.gram φ a⁻¹ * Formalism.MainNotions.StandardLattice.infMat D.sp.cm.sig V.gram φ a = 1 :=
      fun φ => by rw [← GlobalTheory.PointAtPlaceHom.infMat_mul, inv_mul_cancel, GlobalTheory.PointAtPlaceHom.infMat_one]
    have e1 : Formalism.MainNotions.StandardLattice.infMat D.sp.cm.sig V.gram (θ τ) (a⁻¹ * g) = 1 := by
      rw [GlobalTheory.PointAtPlaceHom.infMat_mul, ← ha.2.1]; exact hinv _
    have e2 : ∀ τ', τ' ≠ τ → Formalism.MainNotions.StandardLattice.infMat D.sp.cm.sig V.gram (θ τ') (a⁻¹ * g) =
        Formalism.MainNotions.StandardLattice.infMat D.sp.cm.sig V.gram (θ τ') g := fun τ' h => by
      have := hinv (θ τ')
      rw [ha.2.2 τ' h, Matrix.mul_one] at this
      rw [GlobalTheory.PointAtPlaceHom.infMat_mul, this, Matrix.one_mul]
    have hg' : p (a⁻¹ * g) := ih (fun τ' h k hk => hat τ' (Finset.mem_insert_of_mem h) k hk) _
      (mul_mem (inv_mem ha.1) hg) fun τ' h => by
        by_cases e : τ' = τ
        · rw [e, e1]
        · rw [e2 τ' e]; exact h1' τ' fun h' => (Finset.mem_insert.1 h').elim e h
    have := hmul _ _ (hat τ (Finset.mem_insert_self τ A) _ hu) hg'
    rwa [mul_inv_cancel_left] at this
end GlobalTheory.FockProdCoef
