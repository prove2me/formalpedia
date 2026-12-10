-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.ColValS.col_mem_of_isLocBasis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T04:46:21.189121+00:00
-- url     : https://prove2.me/submissions/ab3588ae-9898-46c7-b316-019bee545134

import Definitions.hex_63.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocInd
import Definitions.hex_69.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGen
import Definitions.hex_c4.hex_13.Def_Formalism_LocalToGlobal_GlobalTheory_CoefficientMapSurjective
import Definitions.hex_2c.hex_ed.Def_Formalism_LocalToGlobal_GlobalTheory_ColMemOfIsLocBasis
import Theorems.hex_9a.hex_82.Thm_Formalism_Q3_CMRootsOfUnity_not_dvd_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ColValS
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
variable (l : ℕ) [hl : Fact l.Prime]
namespace Formalism.L2.GlobalTheoryTheory.ColValS
theorem _root_.solution {L : Set (Fin n → K)} {Y : GL (Fin n) K} (hY : Formalism.L2.Forms.IsLocBasis l L Y) (a : Fin n) :
    ∃ t : ℕ, ¬ l ∣ t ∧ (t : K) • (fun r => (Y : Matrix (Fin n) (Fin n) K) r a) ∈ L := by
  refine (hY _).2 ⟨1, hl.out.not_dvd_one, fun b => ?_⟩
  have e : (((Y⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ fun r => (Y : Matrix (Fin n) (Fin n) K) r a) b =
      (((Y⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * (Y : Matrix (Fin n) (Fin n) K)) b a := rfl
  rw [Nat.cast_one, one_mul, e, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_apply]
  split_ifs
  · exact ⟨1, map_one _⟩
  · exact ⟨0, map_zero _⟩
end Formalism.L2.GlobalTheoryTheory.ColValS
