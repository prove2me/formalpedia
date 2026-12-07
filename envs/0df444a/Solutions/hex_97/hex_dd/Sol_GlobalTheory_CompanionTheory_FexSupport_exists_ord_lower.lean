-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FexSupport.exists_ord_lower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:28:12.001617+00:00
-- url     : https://prove2.me/submissions/b8eddf85-39bc-4eca-b956-8fce4d0f44a5

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_2d.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitPlaceEmbeddingPropertiesStatement
import Definitions.hex_11.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedLocalThetaBoundedIntegral
import Definitions.hex_cc.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitCoefficientVanishesAtLargeOrder
import Theorems.hex_e2.hex_52.Thm_GlobalTheory_CompanionTheory_FexSupport_ord_nonneg_of_mem
import Theorems.hex_ba.hex_1c.Thm_GlobalTheory_CompanionTheory_ThetaBound_exists_nat_mul_mem
import Theorems.hex_6c.hex_2f.Thm_GroundTheory_LocalField_ord_mul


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
theorem _root_.solution [CharZero F] {S : Set F} (hS : IsCompact S) :
    ∃ A : ℤ, ∀ x ∈ S, x ≠ 0 → -A ≤ ord x := by
  obtain ⟨N, hN, H⟩ := GlobalTheory.CompanionTheory.ThetaBound.exists_nat_mul_mem hS
  have hN' : (N : F) ≠ 0 := Nat.cast_ne_zero.2 hN
  refine ⟨ord (N : F), fun x hx h0 => ?_⟩
  have := ord_nonneg_of_mem (mul_ne_zero hN' h0) (H x hx)
  rw [ord_mul hN' h0] at this
  omega
end GlobalTheory.CompanionTheory.FexSupport
