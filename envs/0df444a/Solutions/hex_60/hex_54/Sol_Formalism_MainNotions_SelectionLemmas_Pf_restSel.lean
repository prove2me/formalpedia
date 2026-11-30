-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.restSel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:58:15.783131+00:00
-- url     : https://prove2.me/submissions/82f649c4-9353-4343-a1dd-26bd9578da26

import Definitions.hex_c5.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_NonemptyDvrSettingOfStandard
import Definitions.hex_73.hex_08.Def_Lemmata_ComplementLifts_ComplLift
import Definitions.hex_91.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SelIsComplRestrictSupport
import Theorems.hex_65.hex_0d.Thm_Formalism_MainNotions_SelectionLemmas_Pf_sel_compl
import Theorems.hex_9f.hex_8e.Thm_Formalism_MainNotions_SelectionLemmas_Pf_sel_isCompl_restrictSupport
import Theorems.hex_8c.hex_82.Thm_Formalism_MainNotions_SelectionLemmas_Pf_sel_li
import Theorems.hex_79.hex_29.Thm_Formalism_MainNotions_SelectionLemmas_Pf_sel_sat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution : RestSel := by
  intro O _ _ _ σ s hs G hG
  classical
  obtain ⟨b, hbG, hspan, hli⟩ := exists_linearIndependent (FF O) (MvPolynomial.map (IsLocalRing.residue O) '' G)

  have hsub : ∀ y ∈ MvPolynomial.map (IsLocalRing.residue O) '' G, y ∈ restrictSupport (FF O) s := by
    rintro y ⟨g, hg, rfl⟩
    have hg' := hG g hg
    rw [mem_restrictSupport_iff] at hg' ⊢
    exact fun m hm => hg' (Finset.mem_coe.mpr (support_map_subset _ _ hm))
  have : Finite ((fun m : σ →₀ ℕ => (monomial m (1 : FF O))) '' s) := (hs.image _).to_subtype
  have hfin : Finite b := by
    refine hli.finite_of_le_span_finite _ ((fun m : σ →₀ ℕ => (monomial m (1 : FF O))) '' s) ?_
    rintro y ⟨⟨y', hy'⟩, rfl⟩
    have := hsub y' (hbG hy')
    rwa [restrictSupport_eq_span] at this
  let : Fintype b := Fintype.ofFinite b

  have hpre : ∀ y : b, ∃ g ∈ G, MvPolynomial.map (IsLocalRing.residue O) g = (y : MvPolynomial σ (FF O)) :=
    fun y => hbG y.2
  choose v hvG hv using hpre
  have hli' : LinearIndependent (FF O) fun i => MvPolynomial.map (IsLocalRing.residue O) (v i) := by
    have : (fun i => MvPolynomial.map (IsLocalRing.residue O) (v i)) = ((↑) : b → MvPolynomial σ (FF O)) :=
      funext hv
    rw [this]; exact hli
  have hliO : LinearIndependent O v := sel_li v hli'
  have : Finite s := hs.to_subtype
  have : Module.Finite O (restrictSupport O s) := Module.Finite.of_basis (basisRestrictSupport O s)
  have hle : Submodule.span O (Set.range v) ≤ Submodule.span O G :=
    Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact hvG i)
  have hleN : Submodule.span O (Set.range v) ≤ restrictSupport O s :=
    Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hG _ (hvG i))
  refine ⟨Submodule.span O (Set.range v), hle, ?_, ⟨b, Module.Basis.span hliO, fun i => ?_⟩, ?_⟩
  · exact sel_compl _ _ _ (sel_isCompl_restrictSupport O s) hleN (fun a x ha h => sel_sat v hli' a x ha h)
  · rw [Module.Basis.span_apply]; exact hvG i
  · rw [finrank_span_eq_card hliO, ← hspan]
    have : Submodule.span (FF O) b = Submodule.span (FF O) (Set.range ((↑) : b → MvPolynomial σ (FF O))) := by
      rw [Subtype.range_coe]
    rw [this, finrank_span_eq_card hli]
end Formalism.MainNotions.SelectionLemmas.Pf
