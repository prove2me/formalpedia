-- Prove2me | solution 1 for GlobalTheory.RegSSClass.nilpotent_eq_zero_of_commute_sep
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T22:47:11.278455+00:00
-- url     : https://prove2.me/submissions/4efdd235-9aab-4651-865d-3e09199b8a85

import Mathlib
set_option autoImplicit false

theorem nilp_alg_aux {K : Type} [Field K] [IsAlgClosed K] {n : ℕ}
    {A N : Matrix (Fin n) (Fin n) K} (hA : A.charpoly.Separable) (hN : IsNilpotent N) (hc : Commute A N) :
    N = 0 := by
  set f : Module.End K (Fin n → K) := Matrix.toLin' A with hf
  set g : Module.End K (Fin n → K) := Matrix.toLin' N with hg
  have hfc : f.charpoly = A.charpoly := Matrix.charpoly_toLin' A
  have hcomm : Commute f g := by
    exact hc.map (Matrix.toLinAlgEquiv' (R := K) (n := Fin n))
  have hgn : IsNilpotent g := hN.map (Matrix.toLinAlgEquiv' (R := K) (n := Fin n))
  have hW : ∀ μ : K, f.maxGenEigenspace μ ≤ LinearMap.ker g := by
    intro μ
    set W := f.maxGenEigenspace μ
    have hmaps : Set.MapsTo g W W := Module.End.mapsTo_maxGenEigenspace_of_comm hcomm μ
    set g' := g.restrict hmaps
    have hg'n : IsNilpotent g' := Module.End.isNilpotent.restrict hmaps hgn
    have hd : Module.finrank K W ≤ 1 := by
      rw [LinearMap.finrank_maxGenEigenspace_eq, hfc]
      exact Polynomial.rootMultiplicity_le_one_of_separable hA μ
    have hpow : g' ^ Module.finrank K W = 0 := by
      have := LinearMap.aeval_self_charpoly g'
      rwa [hg'n.charpoly_eq_X_pow_finrank, map_pow, Polynomial.aeval_X] at this
    have h1 : g' ^ 1 = 0 := pow_eq_zero_of_le hd hpow
    intro v hv
    have := LinearMap.congr_fun h1 ⟨v, hv⟩
    simp only [pow_one, LinearMap.zero_apply] at this
    rw [LinearMap.mem_ker]
    have := congrArg Subtype.val this
    exact this
  have htop : LinearMap.ker g = ⊤ := by
    rw [eq_top_iff, ← Module.End.iSup_maxGenEigenspace_eq_top f]
    exact iSup_le hW
  have : g = 0 := LinearMap.ker_eq_top.mp htop
  exact Matrix.toLin'.injective (by rw [← hg, this, map_zero])

theorem solution {K : Type} [Field K] {n : ℕ}
    {A N : Matrix (Fin n) (Fin n) K} (hA : A.charpoly.Separable) (hN : IsNilpotent N) (hc : Commute A N) :
    N = 0 := by
  let φ : K →+* AlgebraicClosure K := algebraMap K (AlgebraicClosure K)
  have hA' : (A.map φ).charpoly.Separable := by
    rw [Matrix.charpoly_map]; exact hA.map
  have hN' : IsNilpotent (N.map φ) := hN.map φ.mapMatrix
  have hc' : Commute (A.map φ) (N.map φ) := hc.map φ.mapMatrix
  have h0 : N.map φ = 0 := nilp_alg_aux hA' hN' hc'
  ext i j
  have := congrFun (congrFun h0 i) j
  simpa [Matrix.map_apply] using this
