-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FexSupport.ord_eq_zero_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:24:19.920205+00:00
-- url     : https://prove2.me/submissions/36394804-e35e-46de-9d5a-4263dd3568ca

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_2d.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitPlaceEmbeddingPropertiesStatement
import Definitions.hex_11.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedLocalThetaBoundedIntegral
import Definitions.hex_cc.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitCoefficientVanishesAtLargeOrder
import Theorems.hex_e2.hex_52.Thm_GlobalTheory_CompanionTheory_FexSupport_ord_nonneg_of_mem
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_43.hex_46.Thm_GroundTheory_LocalField_ord_units_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.FexTheta
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FexSupport
open ValuativeRel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.FexSupport
theorem _root_.solution {u : Fˣ} (h₁ : (u : F) ∈ 𝒪[F]) (h₂ : ((u⁻¹ : Fˣ) : F) ∈ 𝒪[F]) :
    ord (u : F) = 0 := by
  have a := ord_nonneg_of_mem u.ne_zero h₁
  have b := ord_nonneg_of_mem (u⁻¹ : Fˣ).ne_zero h₂
  rw [ord_units_inv] at b
  omega
end GlobalTheory.CompanionTheory.FexSupport
