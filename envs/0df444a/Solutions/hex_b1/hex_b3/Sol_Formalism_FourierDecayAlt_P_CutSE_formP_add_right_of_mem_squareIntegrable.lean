-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.formP_add_right_of_mem_squareIntegrable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T15:03:34.037575+00:00
-- url     : https://prove2.me/submissions/741d52ee-02aa-4ac0-a4e4-fda893b39079

import Definitions.hex_43.hex_e9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WaveOperatorLeL2Subspace
import Definitions.hex_8d.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DecayPairEstimate
import Definitions.hex_72.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEDecayAsm
import Theorems.hex_40.hex_6d.Thm_Formalism_FourierDecayAlt_P_CutSE_formP_add_left_of_mem_squareIntegrable
import Theorems.hex_ca.hex_22.Thm_Formalism_FourierDecayAlt_P_CutSE_formP_swap_eq_conj
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB Formalism.FourierDecayAlt.P5.HerC
  Formalism.FourierDecayAlt.P5.HerD
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp]
  [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp]
  [FiniteDimensional ℂ Wq] {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
variable (μ : Measure (Mt k r)) [SFinite μ] (hμ : B.IsHaarOn (Glev k r (Fin.last r)) μ) (c : Fin r → ℂ)
include hμ
namespace Formalism.FourierDecayAlt.P.CutSE
theorem _root_.solution {u v1 v2 : RadSp k r z z' π π'} (hu : u ∈ squareIntegrableSmoothSubmoduleGL k r z z' π π' μ hμ)
    (h1 : v1 ∈ squareIntegrableSmoothSubmoduleGL k r z z' π π' μ hμ) (h2 : v2 ∈ squareIntegrableSmoothSubmoduleGL k r z z' π π' μ hμ) :
    LocFacts₂ μ 0 u (v1 + v2) c = LocFacts₂ μ 0 u v1 c + LocFacts₂ μ 0 u v2 c := by
  rw [formP_swap_eq_conj, formP_add_left_of_mem_squareIntegrable μ hμ c h1 h2 hu, map_add, ← formP_swap_eq_conj, ← formP_swap_eq_conj]
end Formalism.FourierDecayAlt.P.CutSE
