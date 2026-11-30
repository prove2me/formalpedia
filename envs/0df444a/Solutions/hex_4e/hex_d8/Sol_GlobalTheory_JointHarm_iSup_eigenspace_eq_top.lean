-- Prove2me | solution 1 for GlobalTheory.JointHarm.iSup_eigenspace_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T13:56:04.869125+00:00
-- url     : https://prove2.me/submissions/feca735d-39e9-4241-a4cf-680b997fe5ea

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_0f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsJointIntEigenvectorOfStable
import Definitions.hex_95.hex_14.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsEqMulProdMinors
import Definitions.hex_f8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ISupEigenspaceEqTop

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH
open GlobalTheory GlobalTheory.JointHarm
namespace GlobalTheory.JointHarm
theorem _root_.solution {σ ι : Type*} (g : ι → Module.End ℂ (MvPolynomial σ ℂ))
    (w : (σ →₀ ℕ) → ι → ℤ) (hg : ∀ m i, g i (monomial m 1) = (w m i : ℂ) • monomial m 1) :
    ⨆ κ : ι → ℤ, (⨅ i, Module.End.eigenspace (g i) (κ i : ℂ)) = ⊤ := by
  rw [eq_top_iff]
  intro P _
  rw [P.as_sum]
  refine Submodule.sum_mem _ (fun n _ => ?_)
  refine Submodule.mem_iSup_of_mem (fun i => w n i) ?_
  rw [Submodule.mem_iInf]
  intro i
  rw [Module.End.mem_eigenspace_iff]
  have h : monomial n (coeff n P) = coeff n P • monomial n (1 : ℂ) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, hg, smul_comm]
end GlobalTheory.JointHarm
