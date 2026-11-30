-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.PtInj.sq_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:01:12.868764+00:00
-- url     : https://prove2.me/submissions/6d0eaa56-1fe0-4c13-957d-092447e7dc9e

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_23.hex_44.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderLatticeBaseStatement
import Definitions.hex_94.hex_49.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HasFinColengthOfHasLen
import Definitions.hex_72.hex_d9.Def_ReciprocityTheory_DualLattices_HasLenCokerDet
import Definitions.hex_d8.hex_1a.Def_ReciprocityTheory_DualLattices_MemAugIdeal
import Definitions.hex_44.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ValMulLeOfCyclicKer
import Theorems.hex_31.hex_59.Thm_ReciprocityTheory_PGsh_Up_PullbackHopfOrder_sqIdeal_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.GR ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.PtInj
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
namespace GlobalTheory.CompanionTheory.Ar.Num.PtInj
theorem _root_.solution {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (ψ : Y → X) (h0 : ψ 0 = 0)
    (M : Submodule R (X → C)) {g : X → C} (hg : g ∈ sqIdeal (augIdeal M)) :
    LinearMap.funLeft R C ψ g ∈ sqIdeal (augIdeal (M.map (LinearMap.funLeft R C ψ))) := by
  refine PullbackHopfOrder.sqIdeal_le (LinearMap.funLeft R C ψ) (fun _ _ => rfl) ?_ hg
  rintro f ⟨hf, hf0⟩
  refine ⟨⟨f, hf, rfl⟩, ?_⟩
  show f (ψ 0) = 0
  rw [h0]
  exact hf0
end GlobalTheory.CompanionTheory.Ar.Num.PtInj
