-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SatakeStable.coeff_gMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T15:55:44.352339+00:00
-- url     : https://prove2.me/submissions/4f0b78ac-0004-4881-a193-ccca010a7a87

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_fb.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipCMemIntegralGL
import Theorems.hex_1d.hex_db.Thm_GlobalTheory_CompanionTheory_SatakeStable_unipC_mem_integralGL
import Theorems.hex_31.hex_e1.Thm_GlobalTheory_CompanionTheory_SatakeStable_coeff_mul_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa
  GroundTheory.Automorphic.Spherical PositivityTheory.JacquetShalikaLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeStable
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
attribute [local instance] GlobalTheory.CompanionTheory.SatakeStable.fintypeResidueStable
variable {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (GL (Fin n) F) V}
  {B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} {v : V}
namespace GlobalTheory.CompanionTheory.SatakeStable
theorem _root_.solution (hU : Unit' ρ B) (hv : ∀ g ∈ integralGL F n, ρ g v = v) (S : Finset (Fin n))
    (c : Pairs S → 𝓀[F]) :
    B v (ρ (gMat S c) v) = B v (ρ (torusPow F n (lamS S)) v) := by
  have h := coeff_mul_mul hU hv (unipC_mem_integralGL S c) (one_mem _) (torusPow F n (lamS S))
  rw [mul_one] at h
  exact h
end GlobalTheory.CompanionTheory.SatakeStable
