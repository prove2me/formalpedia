-- Prove2me | solution 1 for GlobalTheory.TorsionForm.OneVec.StrPull.mem_join_natAdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:10:31.151414+00:00
-- url     : https://prove2.me/submissions/3fe047c4-38b5-4704-ad3e-836171a32404

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_77.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrPullOperatorEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
open scoped Real ContDiff
set_option autoImplicit false
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec GlobalTheory.TorsionForm.OneVec.StrPull
namespace GlobalTheory.TorsionForm.OneVec.StrPull
theorem _root_.solution {m g : ℕ} (S : Finset (Fin m)) (I : Finset (Fin g)) (c : Fin g) :
    Fin.natAdd m c ∈ join S I ↔ c ∈ I := by
  simp only [join, Finset.mem_union, Finset.mem_map]
  constructor
  · rintro (⟨a, ha, h⟩ | ⟨a, ha, h⟩)
    · have h' := congrArg Fin.val h
      simp at h'
      omega
    · have h' := congrArg Fin.val h
      simp at h'
      rwa [← Fin.ext h']
  · intro h; exact Or.inr ⟨c, h, rfl⟩
end GlobalTheory.TorsionForm.OneVec.StrPull
