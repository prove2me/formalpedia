-- Prove2me | solution 1 for GlobalTheory.JumpDescent.actVdR_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T18:42:07.425112+00:00
-- url     : https://prove2.me/submissions/18d44294-14a0-4678-b2c4-73feb25cda04

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6d.hex_12.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerWindowSums
import Definitions.hex_cb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjective
import Definitions.hex_b3.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DeRhamJumpDescent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.JumpDescent
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N TensorProduct
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
variable {LL : Type} [Field LL] [Algebra ℚ_[l] LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] LL V]
namespace GlobalTheory.JumpDescent
theorem _root_.solution (K : FinExt l) (ρ : Representation LL ↥(GK K) V) (g : ↥(GK K)) (v : V)
    (b : P.R.BdR) : actVdR (P.PD K) ρ g (v ⊗ₜ b) = ρ g v ⊗ₜ P.actQdR g b := by
  rw [← P.PD_actdR K g b]
  rfl
end GlobalTheory.JumpDescent
