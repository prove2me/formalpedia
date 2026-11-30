-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagBun.Adapted.linearIndependent_of_red
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:03:03.034136+00:00
-- url     : https://prove2.me/submissions/b2b6f41c-1f2b-4180-8a90-287d4be609ae

import Mathlib
import Definitions.hex_4e.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordTieCompEquiv
import Definitions.hex_ff.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagBasisChangeIntegral
import Theorems.hex_1e.hex_fb.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Adapted_exists_isUnit_det_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Adapted
open IsLocalRing
variable {K : Type} [Field K] (R : Subring K) [IsLocalRing R]
namespace GlobalTheory.CompanionTheory.Ar.FlagBun.Adapted
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ} (v : ι → Fin r → R)
    (h : LinearIndependent (ResidueField R) (fun a i => residue R (v a i))) :
    LinearIndependent K (fun a i => (v a i : K)) := by
  obtain ⟨Q, hQ⟩ := exists_isUnit_det_mul R v h
  let MK : Matrix (Fin r) ι K := Matrix.of fun i a => (v a i : K)
  let QK : Matrix ι (Fin r) K := Q.map R.subtype
  have hA : QK * MK = (Q * Matrix.of fun i a => v a i).map R.subtype := by
    rw [Matrix.map_mul]
    rfl
  have hdet2 : (QK * MK).det = (((Q * Matrix.of fun i a => v a i).det : R) : K) := by
    rw [hA]
    exact (RingHom.map_det R.subtype _).symm
  have hne : (QK * MK).det ≠ 0 := by
    rw [hdet2]
    exact_mod_cast hQ.ne_zero
  have hu : IsUnit (QK * MK).det := isUnit_iff_ne_zero.mpr hne
  have hinj : Function.Injective MK.mulVec := by
    intro x y hxy
    have h2 : (QK * MK).mulVec x = (QK * MK).mulVec y := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxy]
    calc x = ((QK * MK)⁻¹ * (QK * MK)).mulVec x := by
          rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
      _ = (QK * MK)⁻¹.mulVec ((QK * MK).mulVec x) := by rw [Matrix.mulVec_mulVec]
      _ = (QK * MK)⁻¹.mulVec ((QK * MK).mulVec y) := by rw [h2]
      _ = y := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
  exact Matrix.mulVec_injective_iff.mp hinj
end GlobalTheory.CompanionTheory.Ar.FlagBun.Adapted
