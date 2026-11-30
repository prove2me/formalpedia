-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TraceSpec.trace_aeval_powMat_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:39:58.537925+00:00
-- url     : https://prove2.me/submissions/75f15b08-09cd-419f-a7de-7848c9af9e5e

import Mathlib
import Definitions.hex_67.hex_65.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TracePowerSumModEq
import Definitions.hex_1f.hex_27.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TraceIntegralSubringExtension
import Theorems.hex_a6.hex_ad.Thm_GlobalTheory_TraceAeval_powMat_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Module
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TraceSpec
open GlobalTheory.TraceAeval (powMat powMat_map)
namespace GlobalTheory.CompanionTheory.TraceSpec
theorem _root_.solution {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ)
    {g : R[X]} (hg : g.Monic) (p : R[X]) :
    (aeval (powMat n (g.map f)) (p.map f)).trace = f (aeval (powMat n g) p).trace := by
  rw [← powMat_map f n hg]
  have h : aeval ((powMat n g).map f) (p.map f) = (aeval (powMat n g) p).map f := by
    have h1 := hom_eval₂ p (algebraMap R (Matrix (Fin n) (Fin n) R))
      (f.mapMatrix (m := Fin n)) (powMat n g)
    have h2 : (f.mapMatrix (m := Fin n)).comp (algebraMap R (Matrix (Fin n) (Fin n) R))
        = (algebraMap S (Matrix (Fin n) (Fin n) S)).comp f := by
      ext a i j
      simp [Matrix.algebraMap_matrix_apply, apply_ite f]
    rw [h2] at h1
    rw [aeval_def, eval₂_map]
    exact h1.symm
  rw [h]
  simp [Matrix.trace]
end GlobalTheory.CompanionTheory.TraceSpec
