-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatOKElem.bdr_eval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T15:30:03.44765+00:00
-- url     : https://prove2.me/submissions/9de29636-b0d0-47fd-852e-8ca9179de9b6

import Mathlib
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_9a.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegerMemLatticeSubBound
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_PAdicHodge_IsAdicSum_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
open Polynomial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatOKElem
variable (l : ℕ) [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.LatOKElem
theorem _root_.solution (E₀ : ℤ_[l][X]) (xa : PadicAlgCl l) :
    ((E₀.map (IsPerfectoidField.padicIntToWitt (K := ℂ_[l]) l)).map
      (wittToBDeRhamPlus (normInteger ℂ_[l]) l)).eval (algClToBdR l xa) =
      algClToBdR l (aeval xa (E₀.map (PadicInt.Coe.ringHom (p := l)))) := by
  rw [← Polynomial.aeval_algHom_apply, Polynomial.aeval_def, Polynomial.eval₂_map,
    Polynomial.map_map, Polynomial.eval_map]
  congr 1
  ext q
  exact (IsPerfectoidField.algebraMap_padic_coe l q).symm
end GlobalTheory.CompanionTheory.LatOKElem
