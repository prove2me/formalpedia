-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSZeta.measurable_lowS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:13:58.745644+00:00
-- url     : https://prove2.me/submissions/0f1da249-6fa3-488b-aea6-1483c7cb22a9

import Mathlib
import Definitions.hex_83.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModuleCpowDetInverseTwist
import Definitions.hex_9d.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableOnLowerZetaIntegrand
import Theorems.hex_a9.hex_97.Thm_GlobalTheory_CompanionTheory_RSZeta_measurableSet_dyShell
import Theorems.hex_b7.hex_99.Thm_GlobalTheory_CompanionTheory_RSZeta_measurable_lowW
import Theorems.hex_5b.hex_c5.Thm_GlobalTheory_CompanionTheory_RSZeta_measurable_Dt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSZeta
namespace GlobalTheory.CompanionTheory.RSZeta
theorem _root_.solution {H : G2 → ℂ} (hH : Aut H) (σ : ℝ) (n : ℕ) : Measurable (lowS H σ n) :=
  (measurable_lowW hH σ).indicator (measurable_Dt (measurableSet_dyShell n))
end GlobalTheory.CompanionTheory.RSZeta
