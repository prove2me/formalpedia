-- Prove2me | solution 1 for GlobalTheory.T.ramificationIdx_dvd_of_galois_degree_dvd_unit_dvr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:20:30.16282+00:00
-- url     : https://prove2.me/submissions/c29c2215-b3f3-41fe-9580-0837ef5190e9

import Mathlib
import Definitions.hex_99.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamificationIdxDvdOfGaloisDegreeDvdUnitDvr
import Mathlib
import Definitions.hex_dc.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamificationIdxDvdOfGaloisDegreeDvdUnitDvrStatement
import Theorems.hex_7b.hex_c0.Thm_GlobalTheory_RamGalDVR_ramGal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (S K L : Type) [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [Field K] [Algebra S K]
    [IsFractionRing S K] [Field L] [Algebra K L] [Algebra S L] [IsScalarTower S K L]
    [FiniteDimensional K L] [IsGalois K L] (q : ℕ), 0 < q → IsUnit (q : S) →
    Module.finrank K L ∣ q →
    (∀ P : Ideal (integralClosure S L), P.IsMaximal → P.ramificationIdx S ∣ q) ∧
    (∀ P : Ideal (integralClosure S L), P.IsMaximal → ∀ [P.LiesOver (maximalIdeal S)],
      Algebra.IsSeparable (S ⧸ maximalIdeal S) (integralClosure S L ⧸ P)) := by
  first | (exact @GlobalTheory.RamGalDVR.ramGal) | (exact GlobalTheory.RamGalDVR.ramGal) | (intros; apply GlobalTheory.RamGalDVR.ramGal  <;> assumption)
end _root_.GlobalTheory.T
