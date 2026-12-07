-- Prove2me | solution 1 for GlobalTheory.StdFrameExist.umax_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:09:26.653346+00:00
-- url     : https://prove2.me/submissions/ade546a7-49cb-4415-8e21-ede0883e119a

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_d7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralChangeBaseFrameOrthonormal
import Definitions.hex_71.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_SelfDualFramesExistOfDiagonal
import Definitions.hex_7d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCompatFiniteIsometry
import Definitions.hex_7f.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometryMatchesParahoricLevels
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_d7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FramesStdMatched
import Theorems.hex_e1.hex_06.Thm_GlobalTheory_StdFrameExist_intM_mul
import Theorems.hex_22.hex_27.Thm_GlobalTheory_StdFrameExist_intV
import Theorems.hex_e0.hex_d5.Thm_GlobalTheory_StdFrameExist_intM_of
import Theorems.hex_66.hex_04.Thm_GlobalTheory_StdFrameExist_kmat_inv
import Theorems.hex_e5.hex_0c.Thm_GlobalTheory_StdFrameExist_mem_Umax_iff
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
set_option synthInstance.maxHeartbeats 200000
open GlobalTheory GlobalTheory.StdFrameExist
variable {D : D7}
namespace GlobalTheory.StdFrameExist
theorem _root_.solution {n : ℕ} (γ : GL (Fin n) (Lev.EAf D)) (hγ : IntM (SI D) γ.1) (hγ' : IntM (SI D) (γ⁻¹).1)
    (κ : Formalism.AUTREP.GAf D.host.E n) : κ ∈ ReciprocityTheory.Aut.Umax D.host.E n ↔
      ∀ z : Fin n → Lev.EAf D, (∀ i, z i ∈ SI D) ↔ ∀ i, ((γ * kmat κ * γ⁻¹).1 *ᵥ z) i ∈ SI D := by
  constructor
  · intro hκ
    have h1 : IntM (SI D) (γ * kmat κ * γ⁻¹).1 := by
      rw [Units.val_mul, Units.val_mul]
      exact intM_mul (intM_mul hγ ((mem_Umax_iff κ).1 hκ)) hγ'
    have h2 : IntM (SI D) (γ * kmat κ * γ⁻¹)⁻¹.1 := by
      have e : (γ * kmat κ * γ⁻¹)⁻¹ = γ * kmat κ⁻¹ * γ⁻¹ := by rw [kmat_inv]; group
      rw [e, Units.val_mul, Units.val_mul]
      exact intM_mul (intM_mul hγ ((mem_Umax_iff _).1 (inv_mem hκ))) hγ'
    intro z
    refine ⟨fun hz => intV h1 hz, fun hz => ?_⟩
    have := intV h2 hz
    rwa [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec] at this
  · intro h
    have h1 : IntM (SI D) (γ * kmat κ * γ⁻¹).1 := intM_of fun z hz => (h z).1 hz
    have e : kmat κ = γ⁻¹ * (γ * kmat κ * γ⁻¹) * γ := by group
    refine (mem_Umax_iff κ).2 ?_
    rw [e, Units.val_mul, Units.val_mul]
    exact intM_mul (intM_mul hγ' h1) hγ
end GlobalTheory.StdFrameExist
