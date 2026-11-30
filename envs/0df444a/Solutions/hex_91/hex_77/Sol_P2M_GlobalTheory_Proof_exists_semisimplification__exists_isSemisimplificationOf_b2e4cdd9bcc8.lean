-- Prove2me | solution 1 for P2M_GlobalTheory_Proof_exists_semisimplification__exists_isSemisimplificationOf_b2e4cdd9bcc8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:33:36.701704+00:00
-- url     : https://prove2.me/submissions/32885559-ef00-461f-a1c6-fc0b32c10f7c

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_cf.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_SemisimplificationConstituents
import Definitions.hex_1b.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsSemisimplificationOf
import Theorems.hex_9a.hex_a1.Thm_P2M_GlobalTheory_Proof_exists_semisimplification__partial_of_stable_c7ccd27d772b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.exists_semisimplification'
variable {k Γ : Type} [Field k] [Group Γ] {V : Type} [AddCommGroup V] [Module k V]
namespace GlobalTheory.Proof.exists_semisimplification'
theorem _root_.solution : ∀ {k Γ : Type} [Field k] [Group Γ] {V : Type} [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] (ρ : Representation k Γ V),
    ∃ s : Representation k Γ V, GlobalTheory.IndefiniteRowSideFullHecke.SemisimplificationConstituents.IsSemisimplificationOf s ρ := by
  intro k Γ _ _ V _ _ _ ρ
  obtain ⟨s, m, Ws, -, hcomp, hst, hind, hsup, htri⟩ :=
    partial_of_stable ρ ⊤ (fun _ _ _ => Submodule.mem_top)
  refine ⟨s, ?_⟩
  unfold GlobalTheory.IndefiniteRowSideFullHecke.SemisimplificationConstituents.IsSemisimplificationOf IsSS
  refine ⟨?_, m, fun j => Ws j, LinearEquiv.refl k V, fun j => hst j j.isLt, ?_, ?_⟩
  · intro W hW
    obtain ⟨W', hW', hd, hs⟩ := hcomp W le_top hW
    exact ⟨W', hW', hd, codisjoint_iff.mpr hs⟩
  · rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨?_, ?_⟩
    · rw [iSupIndep_iff_supIndep_univ]
      intro t _ i _ hit
      have h := hind (t := t.map Fin.valEmbedding)
        (by
          intro x hx
          obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
          exact Finset.mem_range.mpr a.isLt)
        (Finset.mem_range.mpr i.isLt)
        (by
          intro hx
          obtain ⟨a, ha, hai⟩ := Finset.mem_map.mp hx
          exact hit (Fin.ext hai ▸ ha))
      rw [Finset.sup_map] at h
      exact h
    · refine eq_top_iff.mpr ?_
      rw [← hsup]
      exact Finset.sup_le fun i hi => le_iSup_of_le (⟨i, Finset.mem_range.mp hi⟩ : Fin m) le_rfl
  · intro j g v hv
    refine Submodule.mem_map.mpr ⟨ρ g v - s g v, ?_, rfl⟩
    have hle2 : (Finset.range j).sup Ws ≤ ⨆ j' ∈ Set.Iio j, Ws (j' : ℕ) := by
      refine Finset.sup_le fun i hi => ?_
      have hij : i < (j : ℕ) := Finset.mem_range.mp hi
      exact le_iSup₂_of_le (⟨i, hij.trans j.isLt⟩ : Fin m)
        (show (⟨i, hij.trans j.isLt⟩ : Fin m) < j from hij) le_rfl
    exact hle2 (htri j j.isLt g v hv)
end GlobalTheory.Proof.exists_semisimplification'
