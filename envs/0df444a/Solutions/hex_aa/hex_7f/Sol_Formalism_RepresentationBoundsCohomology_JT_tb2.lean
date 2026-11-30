-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JT.tb2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:39:01.799285+00:00
-- url     : https://prove2.me/submissions/d01ad78f-8a5c-4735-a24a-f15743050499

import Definitions.hex_ac.hex_36.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_CharacterJumpProofs_MemAnnih
import Definitions.hex_fd.hex_3c.Def_Formalism_WachLatticeTwists_HodgeTateChains_CorrectedHypothesisWConsequences
import Definitions.hex_e4.hex_c0.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_FirstSummandActionMem
import Definitions.hex_ab.hex_d7.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_TheoremNFiveDeltaClause
import Definitions.hex_16.hex_f1.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_CharacterJumpProofs_InChiSplit
import Theorems.hex_91.hex_7a.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_tbLen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JT
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
namespace Formalism.RepresentationBoundsCohomology.JT
theorem _root_.solution : StatTB2 := by
  intro O _ _ _ X _ _ Hc F deg hQ ℓ c
  obtain ⟨Cy, _, _, ι, π, hι, hex, hcy⟩ := hQ
  set B : Submodule O X := Hc ⊓ divBy F ((ℓ : O) ^ c) with hB
  let N : Submodule O (Hc ⧸ F.comap Hc.subtype) :=
    LinearMap.ker (LinearMap.lsmul O (Hc ⧸ F.comap Hc.subtype) ((ℓ : O) ^ c))
  let f : B →ₗ[O] (Hc ⧸ F.comap Hc.subtype) :=
    (F.comap Hc.subtype).mkQ ∘ₗ Submodule.inclusion (inf_le_left : B ≤ Hc)
  have hf0 : ∀ x : B, f x = 0 ↔ (x : X) ∈ F := by
    intro x
    simp only [f, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_inclusion]
  have hN : ∀ x, f x ∈ N := by
    intro x
    have hx : ((ℓ : O) ^ c) • (x : X) ∈ F := x.2.2
    show ((ℓ : O) ^ c) • f x = 0
    rw [← map_smul, hf0]
    exact hx
  let g : (B ⧸ F.comap B.subtype) →ₗ[O] N :=
    (F.comap B.subtype).liftQ (f.codRestrict N hN) (by
      intro x hx
      rw [LinearMap.mem_ker]
      apply Subtype.ext
      exact (hf0 x).2 hx)
  have hg : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot]
    apply Submodule.ker_liftQ_eq_bot
    intro x hx
    rw [LinearMap.mem_ker] at hx
    exact (hf0 x).1 (congrArg Subtype.val hx)
  have h1 := Module.length_le_of_injective g hg
  have h2 := tbLen O (Fin deg) _ Cy ι π hι hex hcy N ℓ c (fun x hx => hx)
  refine h1.trans (h2.trans (le_of_eq ?_))
  rw [Fintype.card_fin]
  ring
end Formalism.RepresentationBoundsCohomology.JT
