-- Prove2me | solution 1 for PositivityTheory.KB.MomentRationality.Cz.Pk.cpt_U
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:24:44.127253+00:00
-- url     : https://prove2.me/submissions/6aa37d04-99d7-43cd-bb77-d1f581765160

import Definitions.hex_a2.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_OmG
import Definitions.hex_9b.hex_fb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_ContVal
import Theorems.hex_ae.hex_41.Thm_PositivityTheory_KB_MomentRationality_Cz_Pk_cpt_SL
import Theorems.hex_39.hex_1a.Thm_PositivityTheory_KB_MomentRationality_Cz_Pk_cont_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped ENNReal
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.MomentRationality PositivityTheory.KB.MomentRationality.Cz PositivityTheory.KB.MomentRationality.Cz.Pk
variable {ι : Type} {N : ℕ}
namespace PositivityTheory.KB.MomentRationality.Cz.Pk
theorem _root_.solution : IsCompact {A : SpecialLinearGroup (Fin N) ℂ |
    (A : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ} := by
  refine (cpt_SL (N := N) 1).of_isClosed_subset ?_ ?_
  · have : {A : SpecialLinearGroup (Fin N) ℂ | (A : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ} =
        {A : SpecialLinearGroup (Fin N) ℂ | (A : Matrix (Fin N) (Fin N) ℂ) * (A : Matrix (Fin N) (Fin N) ℂ)ᴴ = 1} := by
      ext A; simp [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    rw [this]
    exact isClosed_eq (cont_val.matrix_mul cont_val.matrix_conjTranspose)
      continuous_const
  · intro A hA i j
    exact entry_norm_bound_of_unitary hA i j
end PositivityTheory.KB.MomentRationality.Cz.Pk
