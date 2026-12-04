-- Prove2me | solution 1 for Formalism.L2.SG.NGCut.CorankRelation.s0_eq_one_iff_Th_eq_Hp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T21:02:26.099072+00:00
-- url     : https://prove2.me/submissions/60d0432c-237e-4988-85ea-f9f4fdb193bc

import Mathlib
import Definitions.hex_e1.hex_93.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StepHeightOfNormOne
import Definitions.hex_ae.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGram
import Definitions.hex_25.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_DensInertDisplayHolds
import Definitions.hex_ce.hex_c5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PairCorankPositivity_FinrankOrthAddLe
import Definitions.hex_a8.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CorankRelation
import Theorems.hex_4c.hex_09.Thm_Formalism_L2_SG_NGCut_CorankRelation_finrank_Hp
import Theorems.hex_5d.hex_0e.Thm_PI_PairCorankPos_W_Th_le_Hp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open scoped Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut Formalism.L2.SG.NGCut.CorankRelation
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace Formalism.L2.SG.NGCut.CorankRelation
theorem _root_.solution {T T' : E} (k : ℕ) (hdim : finrank E S.V = k + 2 * r + 1) (Λ : Submodule (𝓞 E) S.V)
    (hΛ : Submodule.IsLattice E Λ) (F : LFlag S r T) (F' F'' : LFlag S r T') (β : S.V ≃ₗ[E] S.V)
    (hL : IsLift Λ F) (hL' : IsLift Λ F') (hG : Gval F F' ≠ 0) :
    s0 Λ F F' F'' β k = 1 ↔ Th Λ F F' F'' β = Hp Λ F F' := by
  obtain ⟨h1, hk⟩ := finrank_Hp k hdim Λ hΛ F F' hL hL' hG
  have hle := PI.PairCorankPos.W.Th_le_Hp Λ F F' F'' β
  have h2 := Submodule.finrank_mono hle
  unfold s0
  constructor
  · intro h
    exact Submodule.eq_of_le_of_finrank_le hle (by omega)
  · intro h
    rw [h]; omega
end Formalism.L2.SG.NGCut.CorankRelation
