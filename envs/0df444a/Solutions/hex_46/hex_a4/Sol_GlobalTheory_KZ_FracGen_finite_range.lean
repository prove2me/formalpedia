-- Prove2me | solution 1 for GlobalTheory.KZ.FracGen.finite_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:44:14.738213+00:00
-- url     : https://prove2.me/submissions/74204a76-4334-4eaa-b67e-b0ef5db514ee

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_88.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerSlActionRowVector
import Definitions.hex_bd.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitIndexAddIntVector
import Definitions.hex_73.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerMemAdjoinJOfSlTwoIntInvariantStatement
import Definitions.hex_f1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelInvarianceImpliesCongruenceStatement
import Definitions.hex_25.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalCongruenceFunctionMemAdjoinJSiegelUnits

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.FracGen
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
namespace GlobalTheory.KZ.FracGen
theorem _root_.solution (X : Tower Ω ε) (M : ℕ) (hM : 0 < M) : Finite (rhoF X M).range := by
  haveI : NeZero M := ⟨hM.ne'⟩
  have hle : CongruenceSubgroup.Gamma M ≤ (rhoF X M).ker := by
    intro γ hγ
    rw [MonoidHom.mem_ker]
    ext x
    show X.sl (ofSL γ⁻¹) x = x
    exact (mem_FM X M x).1 x.2 _ (inv_mem hγ)
  haveI := Subgroup.finiteIndex_of_le hle
  exact Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange (rhoF X M)).toEquiv
end GlobalTheory.KZ.FracGen
