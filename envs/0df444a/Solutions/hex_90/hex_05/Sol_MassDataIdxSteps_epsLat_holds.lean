-- Prove2me | solution 1 for MassDataIdxSteps.epsLat_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:05:47.240835+00:00
-- url     : https://prove2.me/submissions/740801b5-b325-4f2c-bceb-8b90ed66da28

import Mathlib
import Definitions.hex_51.hex_f2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_FirstEmbeddingAlgebraMap
import Definitions.hex_69.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LatTop
import Definitions.hex_76.hex_12.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_CharZeroAdicCompletion
import Theorems.hex_07.hex_51.Thm_MassDataIdxSteps_cube_mem
import Theorems.hex_0e.hex_f4.Thm_MassDataLevelSSteps_LatTop_exists_int_smul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.TypedSets NumberField IsDedekindDomain Formalism.BasicNotions
  Formalism.L2.SG.HidaSetting
open scoped TensorProduct Matrix
variable {D : D7} (X : HidaSetting D) (p : TypX X) (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p)
namespace MassDataIdxSteps
theorem _root_.solution : EpsLat X p θ := by
  classical
  have h : ∀ j : Fin X.B.I.n, ∃ N : ℤ, N ≠ 0 ∧ N • (Pi.single j (1 : X.B.I.E) : Fin X.B.I.n → X.B.I.E) ∈ X.B.I.L :=
    fun j => MassDataLevelSSteps.LatTop.exists_int_smul_mem X.B.I.L X.B.I.L_span _
  choose N hN0 hNL using h
  set M : ℤ := ∏ j, N j with hM
  have hM0 : M ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hN0 j
  have hML : ∀ j, M • (Pi.single j (1 : X.B.I.E) : Fin X.B.I.n → X.B.I.E) ∈ X.B.I.L := by
    intro j
    rw [hM, ← Finset.mul_prod_erase Finset.univ N (Finset.mem_univ j), mul_comm, mul_smul]
    exact zsmul_mem (hNL j) _
  refine ⟨(M : FpX X p), ?_, fun u hu => ⟨?_, ?_⟩⟩
  · exact Int.cast_ne_zero.2 hM0
  · exact cube_mem X p (iota1 X p θ) (Mlat1 X p θ) M
      (fun j => by unfold Mlat1; exact Submodule.subset_span ⟨_, hML j, rfl⟩) u hu
  · exact cube_mem X p (iota2 X p θ) (Mlat2 X p θ) M
      (fun j => by unfold Mlat2; exact Submodule.subset_span ⟨_, hML j, rfl⟩) u hu
end MassDataIdxSteps
