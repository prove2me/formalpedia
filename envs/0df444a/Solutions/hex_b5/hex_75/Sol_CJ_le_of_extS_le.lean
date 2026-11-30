-- Prove2me | solution 1 for CJ.le_of_extS_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T18:41:04.759744+00:00
-- url     : https://prove2.me/submissions/687b0339-d21a-4b86-a1fc-c0502e3ba11b

import Mathlib
import Definitions.hex_0d.hex_df.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseCoefJump
import Definitions.hex_1d.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CoefficientBaseChange_CoordBaseChange
import Definitions.hex_db.hex_31.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CoefficientBaseChange_FinrankIInfKerEquiv
import Definitions.hex_9b.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseCoefJumpProof
import Theorems.hex_b9.hex_17.Thm_CJ_mem_extS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open CJ
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : Type} [AddCommGroup W] [Module K W]
namespace CJ
theorem _root_.solution {S T : Submodule K W} (h : extS L S ≤ extS L T) : S ≤ T := by
  classical
  let b := Module.Basis.ofVectorSpace K L
  intro s hs
  have h1 : (1 : L) ⊗ₜ[K] s ∈ extS L T :=
    h ⟨(1 : L) ⊗ₜ[K] (⟨s, hs⟩ : S), by simp [LinearMap.baseChange_tmul]⟩
  rw [mem_extS b] at h1
  have hne : b.repr 1 ≠ 0 := fun h0 => one_ne_zero (b.repr.map_eq_zero_iff.mp h0)
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hi' : b.repr 1 i ≠ 0 := Finsupp.mem_support_iff.mp hi
  have hc : equivFinsuppOfBasisLeft b ((1 : L) ⊗ₜ[K] s) i = b.repr 1 i • s := by
    simp
  have h2 := T.smul_mem (b.repr 1 i)⁻¹ (hc ▸ h1 i)
  rwa [smul_smul, inv_mul_cancel₀ hi', one_smul] at h2
end CJ
