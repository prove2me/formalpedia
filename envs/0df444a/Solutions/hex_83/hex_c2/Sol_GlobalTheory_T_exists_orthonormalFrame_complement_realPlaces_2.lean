-- Prove2me | solution 2 for GlobalTheory.T.exists_orthonormalFrame_complement_realPlaces
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:00:14.323526+00:00
-- url     : https://prove2.me/submissions/4f84f469-5600-497b-aae3-5c7fb118aa37

import Mathlib
import Definitions.hex_6a.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalFrameComplementRealPlaces
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_96.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalFrameComplementRealPlacesStatement
import Theorems.hex_75.hex_73.Thm_Formalism_BasicNotions_Ranks_N_zero
import Theorems.hex_00.hex_86.Thm_GlobalTheory_St_CFrame_frame_of_type


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V), WittX X u wt → ∃ o : Formalism.L2.Forms.Fr D 0 (Nat.zero_le _), (∀ τ, (o.1 τ)ᴴ * Formalism.L2.Forms.gramC (Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)) (Formalism.L2.Forms.embT D) τ * o.1 τ = 1) ∧ ∀ s ∈ Hinf X u, ∃ m : D.what₂.Tau → Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) ℂ, ∀ τ, m τ ∈ Matrix.unitaryGroup (Fin (D.R.N 0)) ℂ ∧ (m τ).submatrix (Fin.cast D.R.N_zero.symm) (Fin.cast D.R.N_zero.symm) = matW X.B.I (X.wfr u (X.pl.symm τ)) (X.pl.symm τ) s ∧ sTil X wt s τ = o.1 τ * m τ * (o.1 τ)⁻¹ := by
  first | exact @GlobalTheory.St.CFrame.frame_of_type | exact GlobalTheory.St.CFrame.frame_of_type | (intros; apply GlobalTheory.St.CFrame.frame_of_type <;> assumption)
end _root_.GlobalTheory.T
