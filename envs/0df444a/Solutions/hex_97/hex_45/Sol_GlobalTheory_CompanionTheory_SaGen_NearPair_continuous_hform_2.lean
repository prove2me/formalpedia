-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.SaGen.NearPair.continuous_hform
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:57:23.838961+00:00
-- url     : https://prove2.me/submissions/492079df-b997-43d7-b68c-ace82cfd0db4

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_a0.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryQuadraticPairPerturbNearby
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.NearPair
variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {M : ℕ}
theorem solution (c : R →+* R) (hc : Continuous c) (Jm : Matrix (Fin M) (Fin M) R) :
    Continuous fun a : Fin M → R => Formalism.UG.hform c Jm a a := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
