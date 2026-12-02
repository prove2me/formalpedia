-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LcSp.isLcA_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T12:21:09.065157+00:00
-- url     : https://prove2.me/submissions/c702bb2a-362d-4dd4-8f71-25c21f1a67e6

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_32.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoeffIterateVerschiebung
import Theorems.hex_07.hex_ff.Thm_GlobalTheory_CompanionTheory_LcSp_acr_ext
import Theorems.hex_83.hex_b0.Thm_GlobalTheory_CompanionTheory_LcSp_exists_cast
import Theorems.hex_d5.hex_26.Thm_GlobalTheory_CompanionTheory_LcSp_exists_pair

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LcSp
variable {l : ℕ} [Fact l.Prime] (A : PAlg l) (n : ℕ)
variable {A n}
variable (hI : LcIdem) (H : RIn l) (hA : A.IsTest)
include hI H hA
namespace GlobalTheory.CompanionTheory.LcSp
theorem _root_.solution {f g : LocallyConstant (SU A) (ZMod (l ^ n))} {x y z : A.Acr n}
    (hx : IsLcA A n f x) (hy : IsLcA A n g y) (hz : IsLcA A n (f + g) z) : z = x + y := by
  obtain ⟨e, he, h⟩ := exists_pair hI H hA f g
  obtain ⟨c, hc⟩ := exists_cast A n
  refine acr_ext A n e he fun ab => ?_
  have h1 := hx (e ab) ab.1 (he.idem ab) fun p hp => (h ab p hp).1
  have h2 := hy (e ab) ab.2 (he.idem ab) fun p hp => (h ab p hp).2
  have h3 := hz (e ab) (ab.1 + ab.2) (he.idem ab) fun p hp => by
    change f p + g p = _
    rw [(h ab p hp).1, (h ab p hp).2]
  rw [h3, mul_add, h1, h2, ← hc, ← hc, ← hc, map_add, mul_add]
end GlobalTheory.CompanionTheory.LcSp
