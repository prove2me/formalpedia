-- Prove2me | solution 1 for PI.VolSemiDirect.W.piHom_S
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T23:37:39.212404+00:00
-- url     : https://prove2.me/submissions/d5d86b75-714f-4565-b067-a6413fd3040c

import Mathlib
import Definitions.hex_10.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ProjHA
import Definitions.hex_de.hex_20.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_SemiDefs
import Definitions.hex_f0.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ProjStep
import Theorems.hex_79.hex_17.Thm_PI_VolSemiDirect_W_piHom_coe
import Theorems.hex_53.hex_dd.Thm_PI_VolSemiDirect_W_spanR_eq
import Theorems.hex_e2.hex_41.Thm_PI_VolSemiDirect_W_PG_Dat_Pi_N_part
import Theorems.hex_12.hex_ed.Thm_PI_VolSemiDirect_W_heisenberg_le_stabilizer
import Theorems.hex_7e.hex_a9.Thm_PI_VolSemiDirect_W_lin_piG
import Theorems.hex_c5.hex_fd.Thm_PI_VolSemiDirect_W_stabilizer_fixes_frame_vector


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolSemiDirect PI.VolSemiDirect.W
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField
open scoped TensorProduct
variable {F E : Type} [Field F] [Field E] [Algebra F E] {R : Type} [CommRing R] [Algebra F R]
  {σ : E →ₐ[F] E} {M : ℕ} {J : Matrix (Fin M) (Fin M) E} {r : ℕ} {P : Frame E M r} {T : F}
  (hσσ : ∀ x, σ (σ x) = x) (hJ : IsHermND σ J) (hP : P.IsStd σ J T)
include hσσ hJ hP
namespace PI.VolSemiDirect.W
theorem _root_.solution (s : S0 R σ J P) :
    (s : HA R σ J) * ((piHom hσσ hJ hP s : Hsub R σ J P) : HA R σ J)⁻¹ ∈ FrameUnipotentSubgroup R σ J P := by
  have hinv : ((piHom hσσ hJ hP s : Hsub R σ J P) : HA R σ J)⁻¹ =
      ((piHom hσσ hJ hP s⁻¹ : Hsub R σ J P) : HA R σ J) := by
    rw [map_inv]; rfl
  rw [hinv, piHom_coe]
  have hS0 : (s : HA R σ J) * piG hσσ hJ hP (s⁻¹ : S0 R σ J P) (s⁻¹ : S0 R σ J P).2 ∈ S0 R σ J P :=
    (S0 R σ J P).mul_mem s.2 (heisenberg_le_stabilizer R σ J P (piG_mem_H hσσ hJ hP _ _))
  rw [FrameUnipotentSubgroup, Subgroup.mem_inf]
  refine ⟨?_, hS0⟩
  show UniC R σ J P.e _ ∧ ∀ v, InXperp R σ J P v → _
  refine ⟨fun b => ?_, fun v hv => ?_⟩
  · rw [stabilizer_fixes_frame_vector R σ J P hS0 b, sub_self]
    exact Submodule.zero_mem _
  · rw [lin_mul, lin_piG, spanR_eq hσσ hJ hP]
    have hsi : ((s⁻¹ : S0 R σ J P) : HA R σ J) = (s : HA R σ J)⁻¹ := rfl
    have := PG.Dat.Pi_N_part (datR_hyp hσσ hJ hP) (stabilizer_fixes_frame_and_normal s.2)
      (stabilizer_fixes_frame_and_normal (s⁻¹ : S0 R σ J P).2) (uni_lin _) (fun w => by rw [hsi, lin_lin_inv]) v hv
    exact this
end PI.VolSemiDirect.W
