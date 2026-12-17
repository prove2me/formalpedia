-- Prove2me | solution 1 for WeilConjectures.exists_vconj_of_conj_dual
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-11-30T06:35:34.134982+00:00
-- url     : https://prove2.me/submissions/eb86507d-621c-4a63-807f-d53ec5d89372

import Mathlib
import Theorems.hex_67.hex_21.Thm_WeilConjectures_exists_linearEquiv_conj_eq_dualTranspose

/-- From a dual-Frobenius intertwiner `eMid.conj F = (q • F⁻¹)*`, compose `eMid` with the inverse
of a dual-transpose conjugator `d` for `B := q • F⁻¹` (`d.conj B = B.dualMap`). -/
theorem solution
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]
    (F : V ≃ₗ[K] V) (q : K)
    (eMid : V ≃ₗ[K] Module.Dual K V)
    (he : eMid.conj (F : V →ₗ[K] V) = (q • (F.symm : V →ₗ[K] V)).dualMap) :
    ∃ (gMid : V ≃ₗ[K] V),
      gMid.conj (F : V →ₗ[K] V) = q • (F.symm : V →ₗ[K] V) := by
  set B : V →ₗ[K] V := q • (F.symm : V →ₗ[K] V)
  obtain ⟨d, hd⟩ := WeilConjectures.exists_linearEquiv_conj_eq_dualTranspose B
  refine ⟨eMid.trans d.symm, ?_⟩
  have hconj : (eMid.trans d.symm).conj (F : V →ₗ[K] V) =
      d.symm.conj (eMid.conj (F : V →ₗ[K] V)) := by
    ext x
    simp [LinearEquiv.conj_apply, LinearEquiv.trans_apply]
  have hback : d.symm.conj (d.conj B) = B := by
    ext x
    simp [LinearEquiv.conj_apply]
  calc (eMid.trans d.symm).conj (F : V →ₗ[K] V)
      = d.symm.conj (eMid.conj (F : V →ₗ[K] V)) := hconj
    _ = d.symm.conj B.dualMap := by rw [he]
    _ = d.symm.conj (d.conj B) := by rw [hd]
    _ = B := hback
