-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HolOm.lop_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T16:17:42.852503+00:00
-- url     : https://prove2.me/submissions/a62e6c2f-4985-41a1-8f2f-86805bc43945

import Mathlib
import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_bc.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HolomorphicFunctionFacts
import Theorems.hex_3a.hex_2f.Thm_GlobalTheory_CompanionTheory_HolOm_lop_on
import Theorems.hex_6b.hex_41.Thm_GlobalTheory_CompanionTheory_HolOm_lop_off
import Theorems.hex_fe.hex_22.Thm_GlobalTheory_CompanionTheory_HolOm_contDiffOn_dir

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
theorem _root_.solution {Y : Matrix (Fin n) (Fin n) ℂ} {F : Matrix (Fin n) (Fin n) ℂ → ℂ} (hF : F ∈ OmF n) :
    lop Y F ∈ OmF n := by
  refine ⟨?_, fun z hz => lop_off hz⟩
  exact (contDiffOn_dir Y hF.1).neg.congr fun z hz => lop_on hz
end GlobalTheory.CompanionTheory.HolOm
