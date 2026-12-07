-- Prove2me | solution 1 for GlobalTheory.IdeleLogHom.eq_zero_of_mem_normOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:53:07.657305+00:00
-- url     : https://prove2.me/submissions/357a06df-3ea6-451a-b5a7-c2016130b588

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_5d.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLeviLeviElt
import Definitions.hex_36.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulusOfNormEqAbs
import Definitions.hex_0b.hex_b2.Def_GroundTheory_GlobalFields_Adele_BaseChange
import Definitions.hex_39.hex_95.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms_BaseChange
import Definitions.hex_75.hex_83.Def_GroundTheory_GlobalFields_IdeleGroups_NormOneCompact
import Definitions.hex_f5.hex_c5.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasureNormOne
import Definitions.hex_6f.hex_39.Def_CompanionTheory_AutomorphicTheory_UnitriangularMeasure_AdeleCoordinateMeasure_EllipticTorusNorm
import Definitions.hex_68.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLogHomIsMultipleOfLogAbs
import Theorems.hex_4c.hex_ef.Thm_GlobalTheory_IdeleLogHom_map_pow_eq
import Theorems.hex_14.hex_dc.Thm_GlobalTheory_Doubling_HasIwasawa_exists_norm_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThKCtFin
open scoped GroundTheory.Global.AdeleBaseChange NumberField.AdeleRing
noncomputable section
open GlobalTheory GlobalTheory.IdeleLogHom
open GroundTheory.Global GroundTheory.Global.AdeleBaseChange
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.IdeleLogHom
theorem _root_.solution (ψ : IdeleGroup E → ℂ) (hψ : Continuous ψ) (hadd : ∀ s t, ψ (s * t) = ψ s + ψ t)
    (hE : ∀ γ : Eˣ, ψ (IdeleGroup.diagonal E γ) = 0) {y : IdeleGroup E} (hy : y ∈ IdeleGroup.normOneSubgroup E) :
    ψ y = 0 := by
  obtain ⟨D, hD, -, hxD⟩ := IdeleGroup.exists_isCompact_normOneSubgroup E
  obtain ⟨M, hM⟩ := (hD.image hψ).isBounded.exists_norm_le
  have hb : ∀ z ∈ IdeleGroup.normOneSubgroup E, ‖ψ z‖ ≤ M := fun z hz => by
    obtain ⟨k, hk⟩ := hxD z hz
    have := hM _ ⟨_, hk, rfl⟩
    rwa [hadd, hE, zero_add] at this
  by_contra hne
  have hpos : 0 < ‖ψ y‖ := norm_pos_iff.2 hne
  obtain ⟨n, hn⟩ := exists_nat_gt (M / ‖ψ y‖)
  have h1 := hb _ (pow_mem hy n)
  rw [map_pow_eq ψ hadd, norm_mul, Complex.norm_natCast] at h1
  rw [div_lt_iff₀ hpos] at hn
  linarith
end GlobalTheory.IdeleLogHom
