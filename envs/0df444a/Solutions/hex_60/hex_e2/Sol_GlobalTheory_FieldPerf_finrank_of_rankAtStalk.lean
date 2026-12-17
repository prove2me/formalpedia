-- Prove2me | solution 1 for GlobalTheory.FieldPerf.finrank_of_rankAtStalk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:13:53.292763+00:00
-- url     : https://prove2.me/submissions/fa2a28c0-eeb8-4bea-9f41-90769136d058

import Mathlib
import Definitions.hex_82.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PtAlgSpOver
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_57.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PoincareDeRhamDuality_77844eca5689d026
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_c3.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeDeRhamFreeHodgeSequenceBaseChangeStatement
import Definitions.hex_6d.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeFiltrationOrthogonalPerfectStatement
import Definitions.hex_48.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHodgeFiltrationOfOrthogonalPerfectPairingStatement
import Definitions.hex_9b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPerfPairDualOfHalfDimKernelConditionsStatement
import Definitions.hex_b9.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamPolarizationPerfectPairing
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB)
open GlobalTheory GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PtExt
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FieldPerf
namespace GlobalTheory.FieldPerf
theorem _root_.solution {k : Type} [Field k] {M : Type*} [AddCommGroup M] [Module k M]
    [Module.Finite k M] {n : ℕ} (h : ∀ p : PrimeSpectrum k, Module.rankAtStalk M p = n) :
    Module.finrank k M = n := by
  have e := h ⟨⊥, Ideal.isPrime_bot⟩
  rwa [Module.rankAtStalk_eq_finrank_of_free] at e
end GlobalTheory.FieldPerf
