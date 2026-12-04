-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ContUniv.contMap_ind
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:16:15.009672+00:00
-- url     : https://prove2.me/submissions/4f3a53e7-1a24-46da-9d64-034dd7e56717

import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_3d.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLocallyConstantToZModPow
import Definitions.hex_6b.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulSubEqZeroOfSum
import Theorems.hex_af.hex_aa.Thm_GlobalTheory_CompanionTheory_ContUniv_ev_ind
import Theorems.hex_26.hex_48.Thm_GlobalTheory_CompanionTheory_ContUniv_cont_ext
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ContUniv
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.ContUniv
theorem _root_.solution {A A' : PAlg l} (φ : A ⟶ A') (m : ℕ) (c : ZMod (l ^ m)) :
    Hom.f (contMap φ ℤ_[l]) (ind A m c) = ind A' m c := by
  refine cont_ext fun z => ?_
  change Hom.f φ (Hom.f (A.evCont z) (ind A m c)) = _
  rw [ev_ind, ev_ind]
  split_ifs <;> simp
end GlobalTheory.CompanionTheory.ContUniv
