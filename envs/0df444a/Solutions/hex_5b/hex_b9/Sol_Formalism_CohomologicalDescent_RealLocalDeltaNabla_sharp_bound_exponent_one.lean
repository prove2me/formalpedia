-- Prove2me | solution 1 for Formalism.CohomologicalDescent.RealLocalDeltaNabla.sharp_bound_exponent_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T16:00:38.54114+00:00
-- url     : https://prove2.me/submissions/3dd86701-2685-4235-bbd9-213c69c00e1c

import Definitions.hex_18.hex_af.Def_Formalism_PieriBlockIdeals_LocalFaithfullyFlat
import Definitions.hex_4e.hex_01.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_SL2BinomialLattices
import Definitions.hex_0f.hex_51.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ExactExponentLatticeIncl
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_46.hex_19.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_RealLocalDeltaNabla
import Theorems.hex_7d.hex_74.Thm_Formalism_CohomologicalDescent_RealLocalDeltaNabla_latIncl_iff_int_incl
import Theorems.hex_34.hex_30.Thm_Formalism_CohomologicalDescent_RealLocalDeltaNabla_pow_sum_smul_mem_forms_and_min_le
import Theorems.hex_4a.hex_1c.Thm_Formalism_CohomologicalDescent_RealLocalDeltaNabla_unit_tensor_mem_deltaIn
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open MvPolynomial TensorProduct
noncomputable section
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.RealLocalDeltaNabla
open Formalism.GradedWeylDivisibility Formalism.UG Formalism.RankGapBounds.JumpSetsAlt Formalism.RankGapBounds.FormsTensorLocalization Formalism.CohomologicalDescent.LA Formalism.CohomologicalDescent.SL2BinomialLattices
namespace Formalism.CohomologicalDescent.RealLocalDeltaNabla
theorem _root_.solution : TheoremASharpOne := by
  intro O _ _ _ _ l hl hlO r n hn ν hν
  unfold exZ
  congr 1
  ext J
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro H
    rw [← latIncl_iff_int_incl O l hl hlO]
    intro x
    have hf : (fun _ : Unit => PiTensorProduct.tprod O (fun _ : Unit => x)) ∈
        AMFK O (⊥ : Subgroup Unit) (⊥ : Subgroup Unit)
          (1 : Representation O (⊥ : Subgroup Unit)
            (Nabla O (ι := Unit) (fun _ => r) (fun _ => n) (fun _ => ν))) := by
      intro γ g κ
      rfl
    obtain ⟨z, hz⟩ := (H _ hf).2 () (Set.mem_univ _)
    have h1 := unit_tensor_mem_deltaIn O r n hn ν z
    have h2 : PiTensorProduct.map (fun _ : Unit => (deltaIn O r n hn ν).subtype) z =
        (l : O) ^ J • PiTensorProduct.tprod O (fun _ : Unit => x) := hz
    rw [h2, map_smul, PiTensorProduct.subsingletonEquiv_apply_tprod] at h1
    exact h1
  · intro H
    have h := (pow_sum_smul_mem_forms_and_min_le O l hl hlO Unit (fun _ => r) (fun _ => n) (fun _ => hn) (fun _ => ν)
      (fun _ => J) (fun _ => H) Unit ⊥ ⊥ 1).1
    simpa using h
end Formalism.CohomologicalDescent.RealLocalDeltaNabla
