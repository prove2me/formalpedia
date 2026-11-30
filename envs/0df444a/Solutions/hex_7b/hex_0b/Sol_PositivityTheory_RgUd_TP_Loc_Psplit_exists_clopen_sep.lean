-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Loc.Psplit.exists_clopen_sep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:34:08.32162+00:00
-- url     : https://prove2.me/submissions/99207493-0392-49ac-8b0e-b4370e68f002

import Definitions.hex_29.hex_e2.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_LocalTraceForms_LocChi
import Definitions.hex_4b.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ZNClosed
import Definitions.hex_52.hex_94.Def_GroundTheory_AutomorphicForms_WhittakerDistribution
import Definitions.hex_a6.hex_a3.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_LocalTraceForms_ExistsClopenSep
import Theorems.hex_cf.hex_c3.Thm_PositivityTheory_RgUd_TP_Loc_Psplit_exists_clopen_in
import Theorems.hex_d9.hex_d7.Thm_PositivityTheory_RgUd_TP_Loc_Psplit_exists_exhaust
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic.Whittaker Set
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Loc PositivityTheory.RgUd.TP.Loc.Psplit
open PositivityTheory.RgUd.T PositivityTheory.RgUd.TP
variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X]
variable [SigmaCompactSpace X]
namespace PositivityTheory.RgUd.TP.Loc.Psplit
theorem _root_.solution {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) :
    ∃ W : Set X, IsClopen W ∧ A ⊆ W ∧ Disjoint W B := by
  obtain ⟨U, hU, hcov⟩ := exists_exhaust (X := X)
  let D : ℕ → Set X := fun m => U m \ ⋃ j ∈ Finset.range m, U j
  have hD : ∀ m, D m = U m \ ⋃ j ∈ Finset.range m, U j := fun m => rfl
  have hUcl : ∀ j, IsClosed (U j) := fun j => (hU j).1.isClosed
  have hDc : ∀ m, IsCompact (D m) := fun m => by
    rw [hD]
    exact (hU m).1.diff (isOpen_biUnion fun j _ => (hU j).2)
  have hDo : ∀ m, IsOpen (D m) := fun m => by
    rw [hD]
    exact (hU m).2.sdiff (isClosed_biUnion_finset fun j _ => hUcl j)
  choose W hW using fun m => exists_clopen_in (hDc m) (hDo m) hA hB hAB
  have hDdisj : ∀ m m', m ≠ m' → Disjoint (D m) (D m') := by
    have key : ∀ m m', m < m' → Disjoint (D m) (D m') := by
      intro m m' h
      rw [hD, hD]
      refine disjoint_left.2 fun x hx hx' => hx'.2 ?_
      exact mem_iUnion₂.2 ⟨m, Finset.mem_range.2 h, hx.1⟩
    intro m m' h
    rcases lt_or_gt_of_ne h with h | h
    · exact key m m' h
    · exact (key m' m h).symm
  have hmemD : ∀ x, ∃ m, x ∈ D m := by
    intro x
    classical
    have hex : ∃ m, x ∈ U m := hcov x
    refine ⟨Nat.find hex, ?_⟩
    rw [hD]
    refine ⟨Nat.find_spec hex, fun hx => ?_⟩
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx
    exact Nat.find_min hex (Finset.mem_range.1 hj) hxj
  have hlf : LocallyFinite W := by
    intro x
    obtain ⟨m, hm⟩ := hmemD x
    refine ⟨D m, (hDo m).mem_nhds hm, (Set.finite_singleton m).subset ?_⟩
    rintro j ⟨y, hyW, hyD⟩
    by_contra hj
    exact disjoint_left.1 (hDdisj j m hj) ((hW j).2.1 hyW) hyD
  refine ⟨⋃ m, W m, ⟨hlf.isClosed_iUnion (fun m => (hW m).1.1),
    isOpen_iUnion fun m => (hW m).1.2⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨m, hm⟩ := hmemD x
    exact mem_iUnion.2 ⟨m, (hW m).2.2.1 ⟨hx, hm⟩⟩
  · exact disjoint_iUnion_left.2 fun m => (hW m).2.2.2
end PositivityTheory.RgUd.TP.Loc.Psplit
