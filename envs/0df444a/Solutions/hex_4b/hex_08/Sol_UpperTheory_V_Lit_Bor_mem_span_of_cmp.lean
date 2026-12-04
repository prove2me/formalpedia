-- Prove2me | solution 1 for UpperTheory.V.Lit.Bor.mem_span_of_cmp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T14:12:26.559877+00:00
-- url     : https://prove2.me/submissions/52964a88-96e2-41af-9fbe-d20a97702db2

import Mathlib
import Definitions.hex_68.hex_c0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DeRham
import Definitions.hex_5d.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_IsAlgIsoRefl
import Definitions.hex_ca.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HomologyRank_RankHomology
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_8a.hex_08.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_BorelHarmonicForms_DerivativeRightTranslateL2
import Theorems.hex_7e.hex_c3.Thm_UpperTheory_V_Lit_Bor_sum_cmp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af UpperTheory.V.AlgRepEndIrreducible
open scoped TensorProduct ComplexOrder
open UpperTheory UpperTheory.V UpperTheory.V.Lit UpperTheory.V.Lit.Bor
variable {W : Type} [AddCommGroup W] [Module ℂ W]
namespace UpperTheory.V.Lit.Bor
theorem _root_.solution {d : ℕ} {P : W → Prop} {m : W ⊗[ℂ] (Fin d → ℂ)} (h : ∀ i, P (cmp i m)) :
    m ∈ Submodule.span ℂ {x : W ⊗[ℂ] (Fin d → ℂ) | ∃ φ v, P φ ∧ x = φ ⊗ₜ[ℂ] v} := by
  rw [← sum_cmp m]
  exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨_, _, h i, rfl⟩
end UpperTheory.V.Lit.Bor
