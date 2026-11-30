-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HolOm.PhiO_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T16:17:38.825745+00:00
-- url     : https://prove2.me/submissions/cad78bcf-a57d-4cae-ab8d-e998ef042a58

import Mathlib
import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_bc.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HolomorphicFunctionFacts
import Theorems.hex_17.hex_09.Thm_GlobalTheory_CompanionTheory_HolOm_PhiO_on
import Theorems.hex_0d.hex_db.Thm_GlobalTheory_CompanionTheory_HolOm_PhiO_off
import Theorems.hex_50.hex_cb.Thm_GlobalTheory_CompanionTheory_HolOm_contDiffOn_PhiM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix ReciprocityTheory.ChartRestriction.DS.S7
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HolOm
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
open PositivityTheory.RgDs.K
namespace GlobalTheory.CompanionTheory.HolOm
theorem _root_.solution (μ : Fin n → ℤ) : PhiO μ ∈ OmF n :=
  ⟨(contDiffOn_PhiM μ).congr fun _ hz => PhiO_on hz, fun _ hz => PhiO_off hz⟩
end GlobalTheory.CompanionTheory.HolOm
