-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LPR.pieri_real_form
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:36:52.931243+00:00
-- url     : https://prove2.me/submissions/78c45458-2933-490d-8d67-332ae63d12bf

import Definitions.hex_6f.hex_64.Def_Formalism_PieriBlockIdeals_StatementLPR
import Definitions.hex_f9.hex_93.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_PieriGenerated
import Definitions.hex_f1.hex_ff.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HighestWeightMemWZero
import Definitions.hex_1b.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_IrreducibleGeneration
import Theorems.hex_bd.hex_6e.Thm_Formalism_CohomologicalDescent_LP_pieri_generated
import Theorems.hex_0f.hex_ae.Thm_Formalism_CohomologicalDescent_LPR_irreducible_generation
import Theorems.hex_49.hex_ac.Thm_Formalism_CohomologicalDescent_LPR_real_form_finite
import Theorems.hex_f3.hex_4f.Thm_Formalism_CohomologicalDescent_LPR_real_form_modular
import Theorems.hex_39.hex_82.Thm_Formalism_CohomologicalDescent_LPR_real_highest_weight
import Theorems.hex_90.hex_27.Thm_Formalism_CohomologicalDescent_LR_hwV_mem
import Theorems.hex_26.hex_8c.Thm_Formalism_CohomologicalDescent_LR_real_irreducible
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open MvPolynomial
namespace Formalism.CohomologicalDescent.LPR
open Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample Formalism.CohomologicalDescent.LP Formalism.CohomologicalDescent.LR
theorem real_form_generation : RealGen := by
  intro p q w lam2 ha hb S hS hall
  have : FiniteDimensional ℚ (VQ p q w lam2) := real_form_finite _ _ _
  let h : (rationalBlockModuleSetting p q w lam2).W := ⟨hwV p q w lam2 ha hb, hwV_mem p q w lam2 ha hb⟩
  obtain ⟨hne, hhw⟩ := real_highest_weight p q w lam2 ha hb h rfl
  refine irreducible_generation ℚ _ q _ _ (real_form_modular p q w lam2) h hne ?_ S hS (hall h hhw)
  intro Z hZ hZne
  have h1 := real_irreducible p q w lam2 ha hb (Z.map (rationalBlockModuleSetting p q w lam2).W.subtype) ?_ ?_ ?_ (hwV p q w lam2 ha hb) rfl
  · obtain ⟨y, hy, hyh⟩ := h1
    have : y = h := Subtype.ext hyh
    rwa [← this]
  · rintro _ ⟨y, _, rfl⟩
    exact y.2
  · rintro b b' _ ⟨y, hy, rfl⟩
    exact ⟨(rationalBlockModuleSetting p q w lam2).EW b b' y, hZ b b' y hy, rfl⟩
  · intro h0
    apply hZne
    rw [eq_bot_iff]
    intro y hy
    have : ((rationalBlockModuleSetting p q w lam2).W.subtype y) ∈ Z.map (rationalBlockModuleSetting p q w lam2).W.subtype := ⟨y, hy, rfl⟩
    rw [h0, Submodule.mem_bot] at this
    rw [Submodule.mem_bot]
    exact Subtype.ext this
end Formalism.CohomologicalDescent.LPR
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LPR
open Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample Formalism.CohomologicalDescent.LP Formalism.CohomologicalDescent.LR
theorem solution : PieriReal := by
  intro p q w lam2 ha hb n
  have : FiniteDimensional ℚ (VQ p q w lam2) := real_form_finite _ _ _
  exact pieri_generated ℚ (Fin p) _ q _ _ lam2 (real_form_modular p q w lam2) (real_form_generation p q w lam2 ha hb) n
