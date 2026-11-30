-- Prove2me | solution 1 for GlobalTheory.EtaleOverDirectedUnion.fg_le_member
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:27:08.309346+00:00
-- url     : https://prove2.me/submissions/776444ec-90d1-4758-a095-94b013554f8d

import Mathlib
import Definitions.hex_17.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalRingOfLocalizationStatement
import Definitions.hex_dd.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleAdjoinBaseChangeImageStatement
import Definitions.hex_89.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleOverDirectedUnionEssEtaleLocal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct
open GlobalTheory GlobalTheory.EtaleOverDirectedUnion
namespace GlobalTheory.EtaleOverDirectedUnion
theorem _root_.solution {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {ι : Type} [Preorder ι]
    [IsDirected ι (· ≤ ·)] [Nonempty ι] (Si : ι → Subalgebra R S) (hmono : Monotone Si)
    (hcov : ∀ s : S, ∃ i, s ∈ Si i) (A₀ : Subalgebra R S) (h : A₀.FG) :
    ∃ i, A₀ ≤ Si i := by
  classical
  obtain ⟨t, rfl⟩ := h
  choose f hf using hcov
  obtain ⟨M, hM⟩ := Finset.exists_le (t.image f)
  exact ⟨M, Algebra.adjoin_le fun s hs => hmono (hM _ (Finset.mem_image_of_mem f hs)) (hf s)⟩
end GlobalTheory.EtaleOverDirectedUnion
