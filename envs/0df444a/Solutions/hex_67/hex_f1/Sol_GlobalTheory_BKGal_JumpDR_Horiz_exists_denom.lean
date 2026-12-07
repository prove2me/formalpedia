-- Prove2me | solution 1 for GlobalTheory.BKGal.JumpDR.Horiz.exists_denom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:20:44.982803+00:00
-- url     : https://prove2.me/submissions/4f7e30c0-9747-4583-bcb1-6ff9c4b9edce

import Mathlib
import Definitions.hex_37.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EzpowMulEzpowNeg
import Definitions.hex_33.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHorizontalVectorOfBreuilKisinJump
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries Matrix GlobalTheory.BK GlobalTheory.BKGal.JumpDR
open GlobalTheory GlobalTheory.BKGal GlobalTheory.BKGal.JumpDR GlobalTheory.BKGal.JumpDR.Horiz
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K]
  {l e a : ℕ} [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [CompleteSpace K]
  {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.BKGal.JumpDR.Horiz
theorem _root_.solution {σ : Type} [Finite σ] (f : σ → AhatE O K l e) :
    ∃ α : ℕ, ∀ s, ∃ x : Ahat O K l e,
      algebraMap _ _ x = algebraMap (Ahat O K l e) (AhatE O K l e) (Ehat O K l e ^ α) * f s := by
  obtain ⟨⟨_, α, rfl⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite
    (Submonoid.powers (Ehat O K l e)) f
  exact ⟨α, fun s => by
    obtain ⟨x, hx⟩ := h s
    exact ⟨x, hx.trans (Algebra.smul_def _ _)⟩⟩
end GlobalTheory.BKGal.JumpDR.Horiz
