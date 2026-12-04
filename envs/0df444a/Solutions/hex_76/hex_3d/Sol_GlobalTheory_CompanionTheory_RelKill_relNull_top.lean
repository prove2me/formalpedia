-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RelKill.relNull_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T13:14:40.811505+00:00
-- url     : https://prove2.me/submissions/be524d19-8424-4fba-a5c1-adf3309963c2

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_30.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormConsMul
import Theorems.hex_a9.hex_5f.Thm_CrystallineSemistableComparison_B_ClD_h0
import Theorems.hex_93.hex_e6.Thm_CrystallineSemistableComparison_B_ClD_res
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT CrystallineSemistableComparison.Onto
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RelKill
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C]
namespace GlobalTheory.CompanionTheory.RelKill
theorem _root_.solution (hT : TopRes) (F : C ⥤ ModuleCat.{0} R) {Q : ObjectProperty C} (hQ : Cosieve Q)
    (Wt Wp : ObjectProperty C) (hWt : ∀ T, Wt T) (h : Wp ≤ Wt) {n : ℕ}
    (hb : Function.Bijective ((RC.res F hQ h).mapH (n + 2))) (y : CH.Cn F (n + 2)) (hy : CH.d F (n + 2) y = 0)
    (hyr : y ∈ relS F Q (n + 2)) (x : (RC F Wp hQ).X (n + 2)) (hx : x.1 = (CH.Mor.restrict F Wp.ι).pullC (n + 2) y)
    (hB : x ∈ (RC F Wp hQ).B (n + 2)) : RelNull F Q (n + 2) y := by
  obtain ⟨hb2, hm2⟩ := hT R C F Wt Q hWt (n + 2)
  obtain ⟨hb1, hm1⟩ := hT R C F Wt Q hWt (n + 1)
  let y' : (RC F Wt hQ).X (n + 2) := ⟨(CH.Mor.restrict F Wt.ι).pullC (n + 2) y, (hm2 y).2 hyr⟩
  have hy' : (RC F Wt hQ).d (n + 2) y' = 0 := by
    refine Subtype.ext ?_
    change CH.d _ (n + 2) ((CH.Mor.restrict F Wt.ι).pullC (n + 2) y) = 0
    rw [CH.Mor.d_pullC, hy, map_zero]
  have hxy : (RC.res F hQ h).f (n + 2) y' = x := Subtype.ext hx.symm
  have hdx : (RC F Wp hQ).d (n + 2) x = 0 := by
    rw [← hxy, (RC.res F hQ h).comm, hy', map_zero]
  have h0 : (RC.res F hQ h).mapH (n + 2) ((RC F Wt hQ).cls y' hy') = 0 := by
    have e : (RC.res F hQ h).mapH (n + 2) ((RC F Wt hQ).cls y' hy') = (RC F Wp hQ).cls x hdx := by
      refine congrArg Submodule.Quotient.mk (Subtype.ext hxy)
    rw [e]
    exact (Submodule.Quotient.mk_eq_zero _).2 hB
  have h1 : (RC F Wt hQ).cls y' hy' = 0 := hb.1 (h0.trans (map_zero _).symm)
  have h2 : (⟨y', hy'⟩ : (RC F Wt hQ).Z (n + 2)) ∈ ((RC F Wt hQ).B (n + 2)).submoduleOf ((RC F Wt hQ).Z (n + 2)) :=
    (Submodule.Quotient.mk_eq_zero _).1 h1
  have h3 : y' ∈ (RC F Wt hQ).B (n + 2) := h2
  obtain ⟨b', hb'⟩ := h3
  obtain ⟨b, hbb⟩ := hb1.2 b'.1
  refine ⟨b, (hm1 b).1 (hbb ▸ b'.2), hb2.1 ?_⟩
  rw [← CH.Mor.d_pullC, hbb]
  exact congrArg Subtype.val hb'
end GlobalTheory.CompanionTheory.RelKill
