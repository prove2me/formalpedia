-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FNatProof.fNat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T16:49:41.951389+00:00
-- url     : https://prove2.me/submissions/7ac6bb8e-9e79-4871-83ca-aafa394df936

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_64.hex_a9.Def_BuildAid_D3
import Definitions.hex_7f.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeomPtGeomMap
import Theorems.hex_96.hex_9c.Thm_GlobalTheory_CompanionTheory_FNatProof_nat_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FNatProof
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace GlobalTheory.CompanionTheory.FNatProof
theorem _root_.solution : CrystallineSemistableComparison.E.EtNat → CrystallineSemistableComparison.E.FNat := by
  intro hE E hN l _ H r K M N u hu n j x
  haveI : NeZero (l ^ n) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  exact nat_step hE E.gen hN H r u hu n j x
end GlobalTheory.CompanionTheory.FNatProof
