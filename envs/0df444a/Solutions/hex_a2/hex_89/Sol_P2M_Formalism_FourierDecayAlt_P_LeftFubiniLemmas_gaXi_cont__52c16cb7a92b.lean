-- Prove2me | solution 1 for P2M_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_gaXi_cont__52c16cb7a92b
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:24:39.34803+00:00
-- url     : https://prove2.me/submissions/624d6eb0-bd3d-417a-beb2-587f8260b25e

import Definitions.hex_1d.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerBZero
import Definitions.hex_7b.hex_18.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EmbeddedGroupMeasurePreserving
import Definitions.hex_a5.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralConvergesAbs
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_3a.hex_c0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AestronglyMeasurableGermIntegrand
import Theorems.hex_eb.hex_10.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_gaXi_cont2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LeftFubiniLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k p ρ : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
theorem solution (σ : Equiv.Perm (Fin p)) (d : Fin p → ℂ) (Z : G.Mat 0) (γ : B.Mat k ρ) :
    Continuous (fun ξ : U.Xi k p 0 ρ σ => U.gaXi k ρ σ d ξ Z γ) := by
  have h0 := gaXi_cont2 (k := k) (ρ := ρ) σ d Z
  have hc : Continuous (fun ξ : U.Xi k p 0 ρ σ => (ξ, γ)) := by fun_prop
  exact Continuous.comp (g := fun q : U.Xi k p 0 ρ σ × B.Mat k ρ => U.gaXi k ρ σ d q.1 Z q.2)
    (f := fun ξ : U.Xi k p 0 ρ σ => (ξ, γ)) h0 hc
