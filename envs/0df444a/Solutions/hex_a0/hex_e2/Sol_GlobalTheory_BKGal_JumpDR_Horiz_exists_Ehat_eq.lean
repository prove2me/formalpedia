-- Prove2me | solution 1 for GlobalTheory.BKGal.JumpDR.Horiz.exists_Ehat_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:20:42.280899+00:00
-- url     : https://prove2.me/submissions/8321680b-16b0-49a3-9511-46d50ccb372a

import Mathlib
import Definitions.hex_37.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EzpowMulEzpowNeg
import Definitions.hex_33.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHorizontalVectorOfBreuilKisinJump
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
variable (O K l e)
namespace GlobalTheory.BKGal.JumpDR.Horiz
theorem _root_.solution : ∃ w : (AdjoinRoot (Polynomial.X ^ e + Polynomial.C (l : K)))⟦X⟧,
    AhatEq.equivAhat O K l e X = Ehat O K l e * AhatEq.equivAhat O K l e w := by
  have h1 : AhatEq.equivAhat O K l e (AhatEq.taylor _ (Polynomial.X ^ e + Polynomial.C (l : K))) =
      Ehat O K l e :=
    (AhatEq.toAhat_taylor O K l e _).trans (congrArg _ (AhatEq.incl_E O K l e))
  have hX := AhatEq.associated_taylor (AhatEq.separable_E K l e)
  obtain ⟨w, hw⟩ := hX.dvd
  exact ⟨w, by rw [← h1, ← map_mul, ← hw]⟩
end GlobalTheory.BKGal.JumpDR.Horiz
