-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.DLm.NBk.nb_UH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:36:02.46833+00:00
-- url     : https://prove2.me/submissions/c27c8745-b9b7-475a-8b20-1a88c88a8e86

import Definitions.hex_20.hex_89.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundVDefs
import Definitions.hex_99.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundV
import Theorems.hex_92.hex_03.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_uh_entry
import Theorems.hex_b9.hex_45.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_sum_split
import Theorems.hex_30.hex_53.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_cases3
import Theorems.hex_89.hex_7e.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_piI_eI
import Theorems.hex_46.hex_3b.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_piI_wI
import Theorems.hex_6c.hex_e5.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_piI_esI
import Theorems.hex_be.hex_f5.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_epsI_eI
import Theorems.hex_e1.hex_3c.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_epsI_esI
import Theorems.hex_bf.hex_86.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_epsI_wI
import Theorems.hex_98.hex_22.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_star_ite_one_zero
import Theorems.hex_86.hex_cf.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_Hpk_ee
import Theorems.hex_1f.hex_12.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_Hpk_ew
import Theorems.hex_cf.hex_54.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_Hpk_es
import Theorems.hex_27.hex_17.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_Hpk_we
import Theorems.hex_cb.hex_1c.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_Hpk_ww
import Theorems.hex_20.hex_5a.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_Hpk_ws
import Theorems.hex_7a.hex_e4.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_Hpk_se
import Theorems.hex_f1.hex_d8.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_Hpk_sw
import Theorems.hex_7c.hex_30.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_Hpk_ss
import Theorems.hex_c3.hex_cc.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_nb_ee
import Theorems.hex_c3.hex_43.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_nb_we
import Theorems.hex_aa.hex_8f.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_nb_se
import Theorems.hex_01.hex_ca.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_nb_ew
import Theorems.hex_f3.hex_db.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_nb_ww
import Theorems.hex_a0.hex_65.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_nb_sw
import Theorems.hex_a0.hex_08.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_nb_es
import Theorems.hex_8e.hex_30.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_nb_ws
import Theorems.hex_0d.hex_c0.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_nb_ss
import Theorems.hex_e9.hex_b1.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_cm_skew
import Theorems.hex_24.hex_61.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_mid_sum
import Theorems.hex_b4.hex_91.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_aux1
import Theorems.hex_7f.hex_c0.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_aux2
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
theorem _root_.solution (hS : Sᴴ = -S) : unipotentBlockMatrix k r Bm S ∈ UH (Hpk k r) := by
  show (unipotentBlockMatrix k r Bm S)ᴴ * Hpk k r * unipotentBlockMatrix k r Bm S = Hpk k r
  ext p q
  rw [uh_entry, sum_split]
  rcases fin_eq_eI_or_wI_or_esI p with ⟨a, rfl⟩ | ⟨j, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases fin_eq_eI_or_wI_or_esI q with ⟨b, rfl⟩ | ⟨i, rfl⟩ | ⟨b, rfl⟩ <;>
    simp only [piI_eI, piI_wI, piI_esI, epsI_eI, epsI_wI, epsI_esI, one_mul, mul_one, mul_zero, zero_mul,
      nb_ee, nb_we, nb_se, nb_ew, nb_ww, nb_sw, nb_es, nb_ws, nb_ss, star_ite_one_zero, star_zero,
      Finset.sum_const_zero, add_zero, zero_add, Hpk_ee, Hpk_ew, Hpk_es, Hpk_we, Hpk_ww, Hpk_ws, Hpk_se,
      Hpk_sw, Hpk_ss, ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  all_goals first
    | exact aux1 _ _
    | exact aux2 _ _
    | (rw [mid_sum]; linear_combination cm_skew Bm S hS _ _)
    | (split_ifs <;> simp_all; done)
end PI.UnitaryGroupMassFormula.DLm.NBk
