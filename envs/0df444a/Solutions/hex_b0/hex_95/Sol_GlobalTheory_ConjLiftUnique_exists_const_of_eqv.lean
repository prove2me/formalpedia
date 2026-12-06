-- Prove2me | solution 1 for GlobalTheory.ConjLiftUnique.exists_const_of_eqv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:33:42.804349+00:00
-- url     : https://prove2.me/submissions/cc25a254-ef23-4872-a78a-31b7ce9d22c7

import Mathlib
import Definitions.hex_ee.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadingsExistRow
import Definitions.hex_aa.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormEqMulInner
import Definitions.hex_75.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolShapeOfOverK
import Definitions.hex_8b.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaPureTensorO
import Definitions.hex_84.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjFormsRescale
import Definitions.hex_72.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumUniqueOnThetaFunctions
import Definitions.hex_99.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralMulConjSelf
import Definitions.hex_96.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemClosureUnitary
import Definitions.hex_5a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsFockVacAtOfIsThetaAt
import Definitions.hex_98.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryRealPointsActFockSubstitution
import Definitions.hex_dc.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VacuumUniqueAll
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_4d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsNormaliseMeanSquareOfCocompact
import Definitions.hex_ea.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftUniqueUpToUnit
import Theorems.hex_ed.hex_ec.Thm_GlobalTheory_ConjLiftUnique_exists_kop
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_05.hex_51.Thm_Formalism_L2_Theta_ThetaTied_exists_const
import Theorems.hex_59.hex_63.Thm_GlobalTheory_ConjLiftUnique_exists_const
import Theorems.hex_24.hex_8d.Thm_GlobalTheory_ConjLiftUnique_form_eq_mul_inner
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_5a.hex_a6.Thm_GlobalTheory_UnitarySplit_real_finite_split
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT
open GlobalTheory.IndefiniteRowSideFullHecke.WeilGramSignature
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.GalLift
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ConjLiftUnique
open Matrix Formalism.MainNotions.S
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {V W : HSp D} {χV χW : (AE D)ˣ →* Circle}
  {ω : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)} {S : D.what₂.Tau → SPar} {M : DSModel W S}
namespace GlobalTheory.ConjLiftUnique
theorem _root_.solution (h1 : LowSm M) (h2 : GlobalTheory.IndefiniteRowSideFullHecke.HolomorphicLowestType.LowIrr M) {c : CoefA V} (hc : c.Is)
    {b : thetaSub ψ V W →ₗ⋆[ℂ] thetaSub ψ V W →ₗ[ℂ] ℂ} (hb : IsInvForm ω b)
    {F F' : LowT M →ₗ[ℂ] c.W →ₗ[ℂ] thetaSub ψ V W} (hF : Eqv θ ω F) (hF' : Eqv θ ω F') (w₀ : c.W) (h₀ : ‖w₀‖ = 1) :
    ∃ a : ℂ, ∀ (v : ∀ ρ, lowT M ρ) w (v' : ∀ ρ, lowT M ρ) w',
      b (F (PiTensorProduct.tprod ℂ v) w) (F' (PiTensorProduct.tprod ℂ v') w') =
        a * ((∏ i, ⟪v i, v' i⟫_ℂ) * ⟪w, w'⟫_ℂ) := by
  classical
  refine exists_const (fun (v : ∀ ρ, lowT M ρ) w (v' : ∀ ρ, lowT M ρ) w' =>
    b (F (PiTensorProduct.tprod ℂ v) w) (F' (PiTensorProduct.tprod ℂ v') w')) w₀ h₀ (fun w w' τ v v' => ?_) fun v v' => ?_
  · obtain ⟨_, g, g1, g2, g3⟩ := exists_kop h1 h2 τ
    refine form_eq_mul_inner g (fun k x y => (LinearIsometry.mk (g k) (g2 k)).inner_map_map x y) g3
      ((b ∘ₛₗ (F.flip w ∘ₗ (PiTensorProduct.tprod ℂ).toLinearMap v τ)).compl₂
        (F'.flip w' ∘ₗ (PiTensorProduct.tprod ℂ).toLinearMap v' τ)) fun k x y => ?_
    have e1 := hF.2 τ k k.2 (Function.update v τ x) (g k x) (by rw [Function.update_self]; exact g1 k x) w
    have e2 := hF'.2 τ k k.2 (Function.update v' τ y) (g k y) (by rw [Function.update_self]; exact g1 k y) w'
    rw [Function.update_idem] at e1 e2
    exact hb.inv _ _ _ _ _ e1 e2
  · refine form_eq_mul_inner (fun u : GinfC V => c.ρ u) (fun u => hc.2.1 u) (fun U hU => hc.2.2.2.2 U fun h => ?_)
      ((b ∘ₛₗ F (PiTensorProduct.tprod ℂ v)).compl₂ (F' (PiTensorProduct.tprod ℂ v'))) fun u x y =>
        hb.inv _ _ _ _ _ (hF.1 u u.2 _ x) (hF'.1 u u.2 _ y)
    obtain ⟨a, ha, k, hk, rfl⟩ := (GlobalTheory.UnitarySplit.real_finite_split D V).1 h
    rw [map_mul, hc.1 k hk, mul_one]
    rintro _ ⟨x, hx, rfl⟩
    exact hU ⟨a, ha⟩ x hx
end GlobalTheory.ConjLiftUnique
