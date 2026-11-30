-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.DLm.NBk.nb_Nset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:43:21.395853+00:00
-- url     : https://prove2.me/submissions/06ec6d4f-b1ec-4e15-b630-0b735615e525

import Definitions.hex_20.hex_89.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundVDefs
import Definitions.hex_99.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundV
import Theorems.hex_30.hex_53.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_cases3
import Theorems.hex_c2.hex_68.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_eI_inj
import Theorems.hex_89.hex_2b.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_eI_ne_wI
import Theorems.hex_3e.hex_16.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_eI_ne_esI
import Theorems.hex_c3.hex_cc.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_nb_ee
import Theorems.hex_c3.hex_43.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_nb_we
import Theorems.hex_aa.hex_8f.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_nb_se
import Theorems.hex_6e.hex_3a.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_nb_UH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open MeasureTheory Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
noncomputable section
namespace PI.UnitaryGroupMassFormula.DLm
namespace NBk
variable {k r : ℕ}
variable (Bm : Matrix (Fin r) (Fin (k + 1)) ℂ) (S : Matrix (Fin r) (Fin r) ℂ)
private theorem fin_eq_eI_or_wI_or_esI (i : Fin (2 * r + k + 1)) :
    (∃ a, i = eI k r a) ∨ (∃ j, i = wI k r j) ∨ (∃ a, i = esI k r a) :=
  cases3 (P := fun i => (∃ a, i = eI k r a) ∨ (∃ j, i = wI k r j) ∨ (∃ a, i = esI k r a))
    (fun a => Or.inl ⟨a, rfl⟩) (fun j => Or.inr (Or.inl ⟨j, rfl⟩)) (fun a => Or.inr (Or.inr ⟨a, rfl⟩)) i
end NBk
end PI.UnitaryGroupMassFormula.DLm
end
end

set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.DLm
open PI.UnitaryGroupMassFormula.DLm.NBk
variable {k r : ℕ}
variable (Bm : Matrix (Fin r) (Fin (k + 1)) ℂ) (S : Matrix (Fin r) (Fin r) ℂ)
namespace PI.UnitaryGroupMassFormula.DLm.NBk
theorem _root_.solution (hS : Sᴴ = -S) : unipotentBlockMatrix k r Bm S ∈ Nset k r := by
  show _ ∧ _ ∧ _
  refine ⟨nb_UH Bm S hS, ?_, ?_⟩
  · intro a i _
    rcases fin_eq_eI_or_wI_or_esI i with ⟨c, rfl⟩ | ⟨j, rfl⟩ | ⟨c, rfl⟩
    · rw [nb_ee]; simp only [eI_inj]
    · rw [nb_we, if_neg (eI_ne_wI a j).symm]
    · rw [nb_se, if_neg (eI_ne_esI a c).symm]
  · intro i j hj1 hj2 hi
    simp only [unipotentBlockMatrix, Matrix.of_apply]
    split_ifs <;> first | (exfalso; omega) | simp
end PI.UnitaryGroupMassFormula.DLm.NBk
