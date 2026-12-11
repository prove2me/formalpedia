-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.StdChart.mem_P
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-11T05:00:39.371533+00:00
-- url     : https://prove2.me/submissions/2a707570-5a8f-4ec8-8fe9-0a48548957d3

import Mathlib
import Definitions.hex_74.hex_51.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_EisensteinChartSplitting_TChartSplit
import Definitions.hex_e9.hex_db.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FrameConj
import Definitions.hex_1c.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousRxSymm
import Definitions.hex_d9.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemUpperHalf
import Theorems.hex_64.hex_67.Thm_GlobalTheory_CompanionTheory_StdChart_stab_iff
import Theorems.hex_42.hex_01.Thm_GlobalTheory_Member_AALev_stab_iff
import Theorems.hex_06.hex_4e.Thm_GlobalTheory_PlaceComp_StabLoc_stab_iff
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped NNReal Matrix TensorProduct
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open PositivityTheory.RgEis ResidueKilled.Tr
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.StdChart
variable (D : D7) {n : ℕ} (χ : (AE D)ˣ →* Circle)
namespace GlobalTheory.CompanionTheory.StdChart
theorem _root_.solution (g : GlobalTheory.StdUnn.G D n) :
    g ∈ GlobalTheory.StdUnn.P D n ↔ Psi D χ n g ∈ (adCM D.sp.cm.sig χ).uQ (-1) (Set.univ : Set (Fin n)) :=
  stab_iff D _
end GlobalTheory.CompanionTheory.StdChart
