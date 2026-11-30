-- Prove2me | solution 1 for CrystallineSemistableComparison.AdicCoh.gen_tmul_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:50:46.83932+00:00
-- url     : https://prove2.me/submissions/d9b827b8-b306-4add-9179-f2d73ccbec50

import Mathlib
import Definitions.hex_58.hex_33.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_CupLZeroRight
import Definitions.hex_df.hex_e3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_PowMonoTors
import Definitions.hex_45.hex_e0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_TmulEqSmulToV

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC TensorProduct
open CrystallineSemistableComparison CrystallineSemistableComparison.AdicCoh
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison.AdicCoh
theorem _root_.solution {N : Type*} [AddCommGroup N] [Module ℤ_[l] N] (c : ℚ_[l]) (y : N) :
    c ⊗ₜ[ℤ_[l]] y = c • ((1 : ℚ_[l]) ⊗ₜ[ℤ_[l]] y) := by
  rw [smul_tmul', smul_eq_mul, mul_one]
end CrystallineSemistableComparison.AdicCoh
