-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.XXb.exists_of_rename
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T18:50:11.416064+00:00
-- url     : https://prove2.me/submissions/bdc3fc9f-7e8f-49ad-bb38-3d6f3ff46d7a

import Definitions.hex_b2.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PosULeIff
import Definitions.hex_46.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PosTLSurj
import Definitions.hex_ce.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ThresholdGeOddPosition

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
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.Proposition5Numerics.XXb
variable {O : Type} [CommRing O] {r K : ℕ}
namespace Formalism.MainNotions.Proposition5Numerics.XXb
theorem _root_.solution {σ τ : Type} (f : σ → τ) (A : MvPolynomial σ O) (a : τ →₀ ℕ) (ha : a ∈ (rename f A).support) :
    ∃ u ∈ A.support, Finsupp.mapDomain f u = a := by
  by_contra hc
  push_neg at hc
  have h0 : (rename f A).coeff a = 0 := MvPolynomial.coeff_rename_eq_zero f A a (fun u hu => by
    by_contra hu0
    exact hc u (MvPolynomial.mem_support_iff.mpr hu0) hu)
  exact (MvPolynomial.mem_support_iff.mp ha) h0
end Formalism.MainNotions.Proposition5Numerics.XXb
