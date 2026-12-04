-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ContUniv.sharp_s_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T02:21:32.512264+00:00
-- url     : https://prove2.me/submissions/681d8c55-e093-415e-91e0-17b08aa2fd9c

import Mathlib
import Definitions.hex_48.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLimHom
import Definitions.hex_35.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EpsilonCyclotomicElementPropertiesStatement
import Definitions.hex_27.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentsUniqueForEpsilonRoot
import Theorems.hex_28.hex_96.Thm_CrystallineSemistableComparison_PAlg_oC_theta0
import Theorems.hex_fc.hex_bf.Thm_GroundTheory_PAdicHodge_AInf_map_teichmuller


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ContUniv
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.ContUniv
theorem _root_.solution (t : PAlg l) (x : Ob l) :
    t.sharp (t.s x) = t.oC (theta0 l (WittVector.teichmuller l x)) := by
  rw [oC_theta0, sW, WittVector.map_teichmuller]
  rfl
end GlobalTheory.CompanionTheory.ContUniv
