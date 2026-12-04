-- Prove2me | solution 1 for GlobalTheory.SmallJumpExample.cloud_large
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:37:05.509532+00:00
-- url     : https://prove2.me/submissions/53124b88-7395-40c9-8e32-4bd278c8c634

import Mathlib
import Definitions.hex_79.hex_14.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_BlockSumMultiplicities
import Definitions.hex_fa.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLetterOfLocalEmbedding
import Definitions.hex_ed.hex_58.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SecondTwistSmallIffExactlyAtAndFinClause
import Definitions.hex_f1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusIsDomainBdRIsField
import Definitions.hex_44.hex_f1.Def_Development_AbelianVarietyTheory_Counterexamples_HeckeCharacterExamples_SecondTwistCrystallineSmallOfJumpsOfCrys

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SmallJumpExample
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.FrobeniusOrbits GlobalTheory.HTW GlobalTheory.IndefiniteRowSideFullHecke
open scoped Formalism.Per
variable {D : D7} (L : SizeData₂ D)
namespace GlobalTheory.SmallJumpExample
theorem _root_.solution (g : D.R.GG) (j : Fin D.R.m) (s : Bool)
    (h : (etaHat L : ℤ) < szT (hcAt D g) j s) (i : Fin (D.R.k - 1)) :
    ¬ |dj (hcAt D g) j s ⌊(hcAt D g).v i⌋| ≤ (etaHat L : ℤ) := by
  have h0 := (L.cloud_v (D.eTau.symm ⟨plc g, plc_mem g⟩) i).1
  have h1 : 0 ≤ ⌊(hcAt D g).v i⌋ := Int.floor_nonneg.2 (by exact_mod_cast h0)
  unfold dj
  unfold szT at h
  rw [abs_le]
  split_ifs at h ⊢ <;> omega
end GlobalTheory.SmallJumpExample
