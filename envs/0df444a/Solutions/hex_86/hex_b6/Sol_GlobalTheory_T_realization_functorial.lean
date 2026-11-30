-- Prove2me | solution 1 for GlobalTheory.T.realization_functorial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:55:56.558419+00:00
-- url     : https://prove2.me/submissions/af89d923-53b6-4cf7-a2f9-70ce6bd38445

import Mathlib
import Definitions.hex_f3.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealizationFunctorial
import Mathlib
import Definitions.hex_15.hex_35.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_OneSTr
import Definitions.hex_ec.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealizationFunctorialStatement
import Theorems.hex_ae.hex_30.Thm_GlobalTheory_CompanionTheory_KapRhoHom_rho_hom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison.Pb.Kap
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {Λ A B K Λ' A' B' : Type} [CommRing Λ] [CommRing A] [CommRing B] [Field K] [CommRing Λ'] [CommRing A'] [CommRing B'] (C : Chain.{1} Λ A B K) (C' : Chain.{1} Λ' A' B' K) (h : Hom C C'), C.Good → C'.Good → h.Good → ∀ {j : ℕ} (x : ∀ n, C.S n j) (f : Module.Dual K (C.V j) →+ B), C.Rho x f → C'.Rho (fun n => h.fS n j (x n)) (h.tr j f) := by
  first | exact @GlobalTheory.CompanionTheory.KapRhoHom.rho_hom | exact GlobalTheory.CompanionTheory.KapRhoHom.rho_hom | (intros; apply GlobalTheory.CompanionTheory.KapRhoHom.rho_hom <;> assumption)
end _root_.GlobalTheory.T
