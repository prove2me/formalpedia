-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.SaGen.DensePair.inf_proj_fin
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:40:54.234305+00:00
-- url     : https://prove2.me/submissions/0e9d865f-4151-4515-ac5e-6c5c9460ef2a

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_45.hex_16.Def_GroundTheory_GlobalFields_Adele_WeakApprox
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_f8.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DenseDiagonalTwoPlaces
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.DensePair
variable {F : Type} [Field F] [NumberField F]
theorem solution (w : InfinitePlace F) (v : HeightOneSpectrum (𝓞 F)) (y : v.adicCompletion F) :
    (placeMapInf w).proj ((placeMapFin v).inj y) = 0 := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold placeMapInf; try unfold proj; try unfold placeMapFin; first | rfl | omega | ring | norm_num | simp_all | grind)
