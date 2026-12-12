-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.mem_TSet_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T09:41:43.933382+00:00
-- url     : https://prove2.me/submissions/78c599f8-56fc-47d5-bdfd-3a1681a13b66

import Definitions.hex_4e.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_RestPlOf
import Definitions.hex_33.hex_7c.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_ProdRangeZmod
import Definitions.hex_f3.hex_30.Def_Formalism_SharpRestriction_GrowthBounds_AevalValuation_ValGen
import Definitions.hex_e4.hex_2c.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_MemTSetIff
import Theorems.hex_03.hex_c9.Thm_Formalism_MainNotions_NormalSetCounting_mem_NSet_inl
import Theorems.hex_b8.hex_ef.Thm_Formalism_MainNotions_NormalSetCounting_mem_NSet_inr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.Proposition5Numerics Formalism.MainNotions.TraceSpectra
  Formalism.MainNotions.NormalSetCounting
open Formalism.MainNotions.TestSideWords.TwistedFiltration.G3 Formalism.MainNotions.TestSideWords.TwistedFiltration.G1
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {n' r : ℕ} [NeZero n'] [NeZero r]
  {Fr : Frames n' r} {L₁ N₁ : ℕ} {J : ℕ} [NeZero J] (Dt : SignedChainData p O r J)
namespace Formalism.MainNotions.PairMembershipBlocks
theorem _root_.solution (j : ZMod J) (mm : Fin r) (s : Fin (Dt.nL j) ⊕ Fin r) :
    (⟨j, s⟩ : TL J Dt.nL r) ∈ Dt.TSet j mm ↔ (⟨j, s⟩ : TL J Dt.nL r) ∈ NSet Dt.nL j (Dt.nL j + (r - 1 - mm.val)) := by
  rcases s with l | m
  · rw [mem_NSet_inl]
    constructor
    · intro _
      have := l.isLt
      omega
    · intro _
      exact Or.inl ⟨l, rfl⟩
  · rw [mem_NSet_inr]
    have h1 := m.isLt
    have h2 := mm.isLt
    constructor
    · rintro (⟨l, h⟩ | ⟨m', hm, h⟩)
      · cases h
      · cases h
        have : mm.val < m.val := hm
        omega
    · intro h
      exact Or.inr ⟨m, (by show mm.val < m.val; omega), rfl⟩
end Formalism.MainNotions.PairMembershipBlocks
