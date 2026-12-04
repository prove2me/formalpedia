-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Holtb.negConj_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:41:56.289585+00:00
-- url     : https://prove2.me/submissions/83b16362-7efc-499e-a70e-9b996f58ed53

import Mathlib
import Definitions.hex_e4.hex_1c.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_ContinuousQuad
import Definitions.hex_fb.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_ZOfSurjBdd
import Definitions.hex_a7.hex_db.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_SphericalSectionUnipotentInvariant
import Definitions.hex_ac.hex_0f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_HolomorphicTheta_ContinuousWeightFactor
import Theorems.hex_da.hex_03.Thm_PositivityTheory_SiegelWeilFormula_Holtb_negConj_eq
import Theorems.hex_5f.hex_11.Thm_P2M_PositivityTheory_Rg_Sw_HSt_HolTPf_neg_conj_mem__4256e8db2409


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Metric Set Filter Topology
open scoped ComplexOrder
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Holtb
open PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula PositivityTheory.Rg.Sw.HSt.HolTPf
variable {n : ℕ}
namespace PositivityTheory.SiegelWeilFormula.Holtb
theorem _root_.solution {W : Fin n → Fin n → ℂ} (hW : W ∈ Dom n) : negConj W ∈ Dom n := by
  rw [negConj_eq]; exact neg_conj_mem' hW
end PositivityTheory.SiegelWeilFormula.Holtb
