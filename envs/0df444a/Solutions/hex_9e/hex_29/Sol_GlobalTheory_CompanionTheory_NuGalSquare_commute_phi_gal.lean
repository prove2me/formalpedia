-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NuGalSquare.commute_phi_gal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:39:58.7327+00:00
-- url     : https://prove2.me/submissions/af10dac0-f413-401b-a0b1-0414e955be86

import Mathlib
import Definitions.hex_6f.hex_4c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusFactorisation_PullT
import Definitions.hex_77.hex_e3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_CrSEqOne
import Definitions.hex_3f.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TeichmullerNuGaloisCompat
import Theorems.hex_49.hex_a4.Thm_GroundTheory_LocalField_WeilGroup_ext
import Theorems.hex_e5.hex_35.Thm_GroundTheory_PAdicHodge_ACris_phi_gal_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison.PAlg CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NuGalSquare
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace GlobalTheory.CompanionTheory.NuGalSquare
theorem _root_.solution (σ : Gal(PadicAlgCl l/K)) : Commute (ACris.phi ℂ_[l] l) (ACris.galCris σ) :=
  RingHom.ext fun a => ACris.phi_gal_smul σ a
end GlobalTheory.CompanionTheory.NuGalSquare
