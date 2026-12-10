-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PerfVB.form_mem_of_mem_smul_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T13:48:45.672484+00:00
-- url     : https://prove2.me/submissions/98016df4-3045-4874-bc3e-afd8b8894e71

import Mathlib
import Definitions.hex_78.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiftSemiTmul
import Definitions.hex_53.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiftReductionZeroOfMaximal
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge GlobalTheory.CompanionTheory.PerfVB
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerfVB
namespace GlobalTheory.CompanionTheory.PerfVB
theorem _root_.solution {A N : Type} [CommRing A] [AddCommGroup N] [Module A N]
    (J : Ideal A) (φ : N →ₗ[A] A) {n : N} (h : n ∈ J • (⊤ : Submodule A N)) : φ n ∈ J := by
  refine Submodule.smul_induction_on h ?_ ?_
  · intro r hr n _
    rw [map_smul, smul_eq_mul]
    exact J.mul_mem_right _ hr
  · intro x y hx hy
    rw [map_add]
    exact J.add_mem hx hy
end GlobalTheory.CompanionTheory.PerfVB
