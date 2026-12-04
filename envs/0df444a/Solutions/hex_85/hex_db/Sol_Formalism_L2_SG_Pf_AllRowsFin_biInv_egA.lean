-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsFin.biInv_egA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T02:08:32.164149+00:00
-- url     : https://prove2.me/submissions/439c23a3-9a2d-42e0-baa5-642b57e65eb4

import Mathlib
import Definitions.hex_5d.hex_26.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsRhoX
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsConv
import Definitions.hex_16.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsFin
import Theorems.hex_40.hex_46.Thm_Formalism_L2_SG_Pf_AllRowsRhoX_egA_rhoX
import Theorems.hex_c3.hex_6e.Thm_Formalism_L2_SG_Pf_AllRowsRhoX_rhoX_eq_one_iff
import Theorems.hex_e3.hex_49.Thm_Formalism_L2_SG_Pf_unitaryCongruence_K_inv
import Theorems.hex_9d.hex_23.Thm_Formalism_L2_SG_Pf_unitaryCongruence_K_mul
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsFin
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.RowDict Formalism.L2.SG.AllRowsOf Formalism.MainNotions.ArithmeticCylinders
  Formalism.L2.SG.Pf.unitaryCongruence Formalism.L2.SG.Pf.AllRowsRhoX Formalism.L2.SG.Pf.AllRowsConv
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.AllRowsFin
theorem _root_.solution (a : MonoidAlgebra ℂ (G0g D.nd)) (ha : ∀ γ P : G0g D.nd, a.coeff (P⁻¹ * γ * P) = a.coeff γ) :
    BiInv X (egA X a) := by
  refine ⟨fun x hx => by_contra fun h => hx (egA_of_not_mem X a h), fun x n hn => egA_mul X a x hn, fun x n hn => ?_⟩
  by_cases hx : x ∈ X.B.I.Kset
  · have hnx : n * x ∈ X.B.I.Kset := K_mul X.B.I hn.1 hx
    have hn1 : rhoX X ⟨n, hn.1⟩ = 1 := (rhoX_eq_one_iff X _).2 hn
    have e : rhoX X ⟨n * x, hnx⟩ = rhoX X ⟨x, hx⟩ := by
      rw [show (⟨n * x, hnx⟩ : KSub X.B.I) = ⟨n, hn.1⟩ * ⟨x, hx⟩ from rfl, map_mul, hn1, one_mul]
    calc egA X a (n * x) = a.coeff (rhoX X ⟨n * x, hnx⟩) / ((X.B.μf (X.B.I.Kg X.B.g)).toReal : ℂ) :=
          egA_rhoX X a ha ⟨n * x, hnx⟩
      _ = a.coeff (rhoX X ⟨x, hx⟩) / ((X.B.μf (X.B.I.Kg X.B.g)).toReal : ℂ) := by rw [e]
      _ = egA X a x := (egA_rhoX X a ha ⟨x, hx⟩).symm
  · have hnx : n * x ∉ X.B.I.Kset := fun h => hx (by
      have := K_mul X.B.I (K_inv X.B.I hn.1) h
      rwa [inv_mul_cancel_left] at this)
    rw [egA_of_not_mem X a hnx, egA_of_not_mem X a hx]
end Formalism.L2.SG.Pf.AllRowsFin
