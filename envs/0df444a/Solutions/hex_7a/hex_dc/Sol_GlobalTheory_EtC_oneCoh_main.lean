-- Prove2me | solution 1 for GlobalTheory.EtC.oneCoh_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:14:12.516223+00:00
-- url     : https://prove2.me/submissions/bc090b23-d74f-4cf2-add1-6fa2b9345413

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_7b.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrictlyHenselianLocalRingAcyclicEverySheaf
import Definitions.hex_64.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStrictHenselizationAtMaximalStatement
import Definitions.hex_c4.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishesOnEtaleNeighbourhood
import Definitions.hex_e8.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorIntegerRingAlmostAllPlaces
import Theorems.hex_a3.hex_d9.Thm_GlobalTheory_EtC_OneCoh_dies_on_etale_with_point

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
namespace GlobalTheory.EtC
theorem _root_.solution : ∀ (q : ℕ) [NeZero q] (B : Type) [CommRing B], IsUnit (q : B) → ∀ (P : Ideal B) [P.IsMaximal], IsSepClosed (IsLocalRing.ResidueField (Localization.AtPrime P)) → ∀ (m i : ℤ), 0 < m → ∀ y : Ht q (sp B) m i, ∃ (D : Type) (_ : CommRing D) (_ : Algebra B D) (_ : Algebra.Etale B D) (Q : Ideal D), Q.IsPrime ∧ Q.comap (algebraMap B D) = P ∧ (∀ d : D, ∃ b : B, d - algebraMap B D b ∈ Q) ∧ pull _ (spMap (algebraMap B D)) _ _ y = 0 :=
  fun q _ B _ hq P _ hsep m i hm y => GlobalTheory.EtC.OneCoh.dies_on_etale_with_point q B hq P hsep m i hm y
end GlobalTheory.EtC
