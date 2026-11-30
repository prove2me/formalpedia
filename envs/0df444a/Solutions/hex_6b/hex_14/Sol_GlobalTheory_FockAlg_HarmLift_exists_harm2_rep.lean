-- Prove2me | solution 1 for GlobalTheory.FockAlg.HarmLift.exists_harm2_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:32:10.446145+00:00
-- url     : https://prove2.me/submissions/dbcb838f-3e3f-4a14-9044-fea134c46bdc

import Mathlib
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FischerDecompositionFockNoncompactParts
import Definitions.hex_7b.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLineMatrixKroneckerRightFactor
import Definitions.hex_d4.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicsGradedCompactStable
import Definitions.hex_c4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFockHarmonicRepresentative
import Theorems.hex_73.hex_23.Thm_GlobalTheory_FockAlg_HarmLift_homog_le
import Theorems.hex_63.hex_c4.Thm_GlobalTheory_FockAlg_HarmStable_coe_fockHarmonicsSecondMemberSubmodule


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions.TH GlobalTheory.FockAlg MvPolynomial GlobalTheory.FockDeg
open GlobalTheory GlobalTheory.FockAlg GlobalTheory.FockAlg.HarmLift
variable {p q r s : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
namespace GlobalTheory.FockAlg.HarmLift
theorem _root_.solution : ∀ (P Q R S : ℕ) (W : Type) [AddCommGroup W] [Module ℂ W]
    (pr : Pol P Q R S →ₗ[ℂ] W), (∀ Z : Mat P Q, IsPC Z → ∀ f, pr (fockAct1 P Q R S Z f) = 0) →
    ∀ f, ∃ h ∈ harm2 P Q R S, pr h = pr f := by
  intro P Q R S W _ _ pr hpr f
  have hf : f ∈ HarmStable.sub2 P Q R S ⊔ LinearMap.ker pr := by
    rw [← sum_homogeneousComponent f]
    exact Submodule.sum_mem _ fun i _ => homog_le pr hpr i (homogeneousComponent_mem i f)
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hf
  refine ⟨y, ?_, ?_⟩
  · rw [← HarmStable.coe_fockHarmonicsSecondMemberSubmodule]; exact hy
  · rw [map_add, LinearMap.mem_ker.1 hz, add_zero]
end GlobalTheory.FockAlg.HarmLift
