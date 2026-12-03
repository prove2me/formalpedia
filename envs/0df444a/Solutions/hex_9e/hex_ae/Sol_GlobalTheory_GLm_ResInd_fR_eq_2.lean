-- Prove2me | solution 2 for GlobalTheory.GLm.ResInd.fR_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:02:05.029196+00:00
-- url     : https://prove2.me/submissions/3fec0518-a8bb-4ae0-a834-b0cff9881049

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_b4.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFielStatement
import Definitions.hex_74.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MirabolicInductionBlockDiagEqHarishChandraGelfan
import Theorems.hex_c3.hex_07.Thm_GlobalTheory_GLm_ResInd_coe_toG
import Theorems.hex_fb.hex_03.Thm_GlobalTheory_GLm_ResInd_supFrom_eq
import Theorems.hex_63.hex_33.Thm_GlobalTheory_T_blockParabolic_unitriangular_subgroups_GLnPrimeField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.ResInd
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GLm.ResInd
theorem _root_.solution (ψ : AddChar (ZMod g) ℂ) (i n : ℕ) (hi : i ≤ n) (ρ : Gn g i → ℂ) (z : Gn g n) :
    fR ψ i ρ z = if InPar i (z : Mt g n) then
      ρ (toG (tl i (z : Mt g n))) * fU ψ (toG (br i (n - i) (z : Mt g n))) else 0 := by
  obtain ⟨-, -, hU, -, -, -⟩ := GlobalTheory.T.blockParabolic_unitriangular_subgroups_GLnPrimeField g i (n - i) n (by omega)
  unfold fR fU InR
  by_cases hp : InPar i (z : Mt g n)
  · rw [if_pos hp, coe_toG (hU z hp).2, supFrom_eq]
    by_cases hu : IsUniUp (br i (n - i) (z : Mt g n))
    · rw [if_pos ⟨hp, hu⟩, if_pos hu]
    · rw [if_neg (fun hh => hu hh.2), if_neg hu, mul_zero]
  · rw [if_neg (fun hh => hp hh.1), if_neg hp]
end GlobalTheory.GLm.ResInd
