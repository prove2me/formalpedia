-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedNonzeroSection_evHom_cellRes_ea85e23a3233
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:19:26.532986+00:00
-- url     : https://prove2.me/submissions/55bafa89-817b-45b2-8bc7-2baac9d8df56

import Mathlib
import Definitions.hex_c1.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGeneratedNonzeroSection
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
import Definitions.hex_fd.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGeneratedNonzeroSection
import Theorems.hex_6e.hex_57.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_cellMon_mono_f8d3d71db184
import Theorems.hex_8c.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_cellMon_mono_db6bb9ec07e6
import Theorems.hex_d5.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_cellRes_mk_8366d4b2abcb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GeneratedNonzeroSection
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
variable {Ω : Type} [Field Ω] [CharZero Ω] (y : (Σ k, ι k) → Ω)
variable {y}
variable (y)
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.GeneratedNonzeroSection
theorem _root_.solution {J I : ∀ k, Finset (ι k)} (hJI : ∀ k, J k ⊆ I k) (hI : NonzeroOn y I)
    (hJ : NonzeroOn y J) (x : LocalizedModule (KH.cellMon ℚ J) (MRingOver ℚ ι ⧸ KH.genIdeal y)) :
    evHom y I hI (KH.cellRes ℚ (MRingOver ℚ ι ⧸ KH.genIdeal y) J I x) = evHom y J hJ x := by
  induction x using LocalizedModule.induction_on with
  | h m t =>
    rw [GenTwistGenerated.cellRes_mk (GenOnFibres.cellMon_mono hJI), evHom_mk, evHom_mk]
end GroundTheory.Heights₂.Heights.HilbertSamuel.GeneratedNonzeroSection
