-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NormPoly.polEq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:40:35.949626+00:00
-- url     : https://prove2.me/submissions/39b65d75-7c66-4854-a397-8c9cf36ce3bf

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_b3.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsRegEllIffMemEll
import Theorems.hex_80.hex_9e.Thm_GlobalTheory_CompanionTheory_NormPoly_polE_translate
import Theorems.hex_97.hex_c8.Thm_GlobalTheory_CompanionTheory_NormPoly_charpoly_map_nrm
import Theorems.hex_79.hex_a9.Thm_GlobalTheory_CompanionTheory_NormPoly_isRegEll_iff_mem_Ell
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host
open GlobalTheory.BCT PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G8
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NormPoly
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.CompanionTheory.NormPoly
theorem _root_.solution : PolEq := by
  intro E _ _ _ n u hu d
  rw [polE_translate hu]
  refine ⟨isRegEll_iff_mem_Ell d, fun v => ⟨charpoly_map_nrm v.embedding d, fun h => ?_⟩⟩
  unfold EllC
  rw [charpoly_map_nrm]
  exact ⟨h.1.map, fun z hz => h.2 v.embedding z hz⟩
end GlobalTheory.CompanionTheory.NormPoly
