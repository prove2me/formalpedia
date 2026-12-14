-- Prove2me | solution 4 for GlobalTheory.CompanionTheory.CompIsoProof.continuous_glMap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:58:55.686616+00:00
-- url     : https://prove2.me/submissions/0248f58f-ffc6-4549-b894-f92b06f82b93

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_5e.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousCoordinate
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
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
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G8
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CompIsoProof
theorem solution {R S : Type} [CommRing R] [CommRing S] [TopologicalSpace R] [TopologicalSpace S]
    (f : R →+* S) (hf : Continuous f) (a : ℕ) :
    Continuous (GeneralLinearGroup.map f : GL (Fin a) R →* GL (Fin a) S) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
