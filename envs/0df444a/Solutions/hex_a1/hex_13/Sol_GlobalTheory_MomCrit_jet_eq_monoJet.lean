-- Prove2me | solution 1 for GlobalTheory.MomCrit.jet_eq_monoJet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:58:11.459578+00:00
-- url     : https://prove2.me/submissions/3a85e8b3-7412-44db-9e6f-ef34963d967c

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_eb.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsMeasureOfBoundedMoments
import Definitions.hex_00.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_Taylor
import Definitions.hex_5f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerCoefficientNormLeOneIffJetsBoundedMeasureM
import Theorems.hex_57.hex_04.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_lD_eq
import Theorems.hex_a2.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_lD_perm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomOne GlobalTheory.MomN PowerSeries
open scoped ComplexConjugate ContDiff
noncomputable section
open GlobalTheory GlobalTheory.MomCrit
variable {q : ℕ} [Fact q.Prime] {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace GlobalTheory.MomCrit
theorem _root_.solution {κ : Type} [Fintype κ] {v : κ → V} {G : V → ℂ} (hG : ContDiff ℂ ⊤ G) {k : ℕ}
    (j : Fin k → κ) (m : κ →₀ ℕ) (hm : Finsupp.toMultiset m = ↑(List.ofFn j)) :
    iteratedFDeriv ℂ k G 0 (fun l => v (j l)) = monoJet v G m := by
  have p : ((List.ofFn j).map v).Perm ((Finsupp.toMultiset m).toList.map v) := by
    refine List.Perm.map _ ?_
    rw [← Multiset.coe_eq_coe, Multiset.coe_toList, hm]
  have h1 := ReciprocityTheory.ChartRestriction.G.PullbackSections.lD_perm (hG.contDiffAt (x := 0)) p
  rw [ReciprocityTheory.ChartRestriction.G.PullbackSections.lD_eq G 0 _ (n := k) (by simp),
    ReciprocityTheory.ChartRestriction.G.PullbackSections.lD_eq G 0 _ (n := (Finsupp.toMultiset m).toList.length) (by simp)] at h1
  unfold monoJet
  refine Eq.trans (congrArg _ (funext fun i => ?_)) (h1.trans (congrArg _ (funext fun i => ?_)))
  · simp [List.get_eq_getElem]
  · simp [List.get_eq_getElem]
end GlobalTheory.MomCrit
