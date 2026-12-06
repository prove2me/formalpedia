-- Prove2me | solution 2 for GlobalTheory.LocalReps.exists_isCosetRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T22:27:43.457189+00:00
-- url     : https://prove2.me/submissions/dadb08dd-d882-46d5-a8dd-39a78b8483db

import Mathlib
import Definitions.hex_f3.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisOfRegularForms
import Definitions.hex_de.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankWeightComponentEq
import Definitions.hex_b3.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeOperatorOffDifferent
import Definitions.hex_31.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommuteAtSubgroup
import Definitions.hex_a5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAnti
import Definitions.hex_d2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertPlaceHeckeDoubleCosetsInverseRepsLabel
import Definitions.hex_df.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRepresentativesOfSupport
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_24.hex_ac.Thm_GlobalTheory_HeckeOrthSum_not_dvd_different
import Theorems.hex_34.hex_f2.Thm_GlobalTheory_InertDoubleCoset_inert_double_cosets
import Theorems.hex_16.hex_e7.Thm_GlobalTheory_SphericalComm_exists_unif_of_not_dvd
import Theorems.hex_4c.hex_60.Thm_GlobalTheory_SplitPlace_split_local


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult Formalism.IndefR.Links GlobalTheory.SphPar
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LocalReps
theorem _root_.solution : ∀ {D : D7} (V : HSp D) (P : HeightOneSpectrum (𝓞 D.host.E)) (e f : Formalism.L2.Theta.AE D) (α : GA D V), IsPrimeIdem P e f → SuppF V f α → ∃ R : Finset (GA D V), (∀ γ ∈ R, SuppF V f γ) ∧ IsCosetRep V {k | k ∈ KsphC V ∅ ∧ SuppF V f k} α R := by
  intro D V P e f α hP hα
  rcases id hP with ⟨he, rfl⟩ | ⟨rfl, -⟩
  · exact (GlobalTheory.SplitPlace.split_local V P e he).2.1 α hα
  · exact (GlobalTheory.InertDoubleCoset.inert_double_cosets V P f hP
      (GlobalTheory.SphericalComm.exists_unif_of_not_dvd P (GlobalTheory.HeckeOrthSum.not_dvd_different D P)) α hα).2.1
end GlobalTheory.LocalReps
