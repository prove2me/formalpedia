-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Rig.rFullTheta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:31:05.255459+00:00
-- url     : https://prove2.me/submissions/501f4d52-2385-4fa4-aaf2-1033aece4fdc

import Mathlib
import Definitions.hex_e3.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SatakeRigidity_StFull
import Definitions.hex_49.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpehDataUnique
import Definitions.hex_8f.hex_16.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SatakeRigidity_LRFull
import Theorems.hex_bb.hex_87.Thm_PositivityTheory_Rg_BcB_F_Rig_rfull_finite_under_eq
import Theorems.hex_b3.hex_00.Thm_PositivityTheory_Rg_BcB_F_Rig_rfull_eventually_sat
import Theorems.hex_c1.hex_2f.Thm_PositivityTheory_Rg_BcB_F_Rig_rfull_bcParam_map_inv
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.One
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Rig
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace PositivityTheory.Rg.BcB.F.Rig
theorem _root_.solution : RFullTheta := by
  intro hU hI hC E _ _ _ hE n π hπ D hD
  have hbad : {u : HeightOneSpectrum (𝓞 E) |
      ¬ ((∃ B, D.Sat u B) ∧ (IsSplitAt u → D.SplitAt π u))}.Finite := by
    refine ((Filter.eventually_cofinite.1 (rfull_eventually_sat D)).union hD.1.2).subset ?_
    intro u hu
    by_cases h1 : ∃ B, D.Sat u B
    · right
      by_contra h2
      exact hu ⟨h1, fun hs => by_contra fun h3 => h2 ⟨hs, h3⟩⟩
    · left
      exact h1
  have hconj : ∀ᶠ w : HeightOneSpectrum (𝓞 E) in Filter.cofinite, ∀ u, ConjPl w u →
      (∃ B, D.Sat u B) ∧ (IsSplitAt u → D.SplitAt π u) := by
    rw [Filter.eventually_cofinite]
    refine (hbad.biUnion fun u _ => rfull_finite_under_eq u).subset ?_
    intro w hw
    have hw' : ¬ ∀ u, ConjPl w u → (∃ B, D.Sat u B) ∧ (IsSplitAt u → D.SplitAt π u) := hw
    obtain ⟨u, hu⟩ := not_forall.1 hw'
    obtain ⟨hc, hu'⟩ := Classical.not_imp.1 hu
    exact Set.mem_biUnion hu' hc.1.symm
  have hsp0 : ∀ᶠ w : HeightOneSpectrum (𝓞 E) in Filter.cofinite, ¬ (IsSplitAt w ∧ ¬ D.SplitAt π w) :=
    Filter.eventually_cofinite.2 (hD.1.2.subset fun x hx => not_not.1 hx)
  filter_upwards [hU E n π hπ, rfull_eventually_sat D, hconj, hsp0]
    with w hu hs hc hsp
  by_cases hw : IsSplitAt w
  · obtain ⟨B, hB⟩ := hs
    refine ⟨B, hB, fun u hwu => ?_⟩
    obtain ⟨⟨B', hB'⟩, hsu⟩ := hc u hwu
    have hus : IsSplitAt u := ⟨w, (hwu.2.resolve_right (not_not_intro hw)).symm, hwu.1.symm⟩
    have hsw : D.SplitAt π w := by
      by_contra h
      exact hsp ⟨hw, h⟩
    have e := hC E n π hπ D w u hw hwu hu hsw (hsu hus) B B' hB hB'
    rw [← e]
    exact hB'
  · obtain ⟨s, ϖ, q, α, hs', hinv, hα⟩ := hI E hE n π hπ w hw hu
    obtain ⟨B, hB, hBα⟩ := hD.2 w hu hw
    refine ⟨B, hB, fun u hwu => ?_⟩
    have hu' : u = w := by
      by_contra hne
      exact hw ⟨u, hne, hwu.1⟩
    subst hu'
    have e := hBα s ϖ q hs' hinv α hα
    rw [e, rfull_bcParam_map_inv, ← e]
    exact hB
end PositivityTheory.Rg.BcB.F.Rig
