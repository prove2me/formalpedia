-- Prove2me | solution 1 for GlobalTheory.HTFaith.integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T22:38:58.394172+00:00
-- url     : https://prove2.me/submissions/b080699f-3f68-4800-9456-fc321eaebf58

import Mathlib
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_cb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorOrderFaithfulLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
open scoped TensorProduct
open GlobalTheory GlobalTheory.HTFaith
namespace GlobalTheory.HTFaith
theorem _root_.solution (p : ℕ) [Fact p.Prime] (D : GlobalTheory.UPel.HT.Datum p) (c : 𝓞 D.F)
    (h : ∀ y : D.La, ∃ z : D.La, algebraMap (𝓞 D.F) D.O c • y = (p : ℤ) • z) :
    ∃ c' : 𝓞 D.F, c = (p : ℤ) • c' := by
  classical
  haveI := D.freeLa; haveI := D.finLa
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hfaith : ∀ q : 𝓞 D.F, (∀ y : D.La, algebraMap (𝓞 D.F) D.O q • y = 0) → q = 0 := by
    intro q hq
    by_contra hq0
    have hI : Ideal.span {q} ≠ ⊥ := by simpa [Ideal.span_singleton_eq_bot] using hq0
    have hne : Ideal.absNorm (Ideal.span {q}) ≠ 0 := fun h => hI (Ideal.absNorm_eq_zero_iff.1 h)
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {q}))
    haveI : Nontrivial D.La := Module.nontrivial_of_finrank_pos (R := ℤ) (by
      rw [D.rankLa]
      have := D.m_pos; have := D.n_pos
      have := Module.finrank_pos (R := ℚ) (M := D.F)
      positivity)
    obtain ⟨y, hy⟩ := exists_ne (0 : D.La)
    apply hy
    have h1 : algebraMap (𝓞 D.F) D.O (r * q) • y = 0 := by rw [map_mul, mul_smul, hq, smul_zero]
    rw [hr, map_natCast, Nat.cast_smul_eq_nsmul] at h1
    have h2 : ((Ideal.absNorm (Ideal.span {q}) : ℕ) : ℤ) • y = 0 := by rw [natCast_zsmul]; exact h1
    exact (smul_eq_zero.1 h2).resolve_left (by exact_mod_cast hne)
  choose z hz using h
  have hadd : ∀ y1 y2, z (y1 + y2) = z y1 + z y2 := by
    intro y1 y2
    apply smul_right_injective D.La hp0
    show (p : ℤ) • z (y1 + y2) = (p : ℤ) • (z y1 + z y2)
    rw [← hz, smul_add, smul_add, ← hz, ← hz]
  let g : D.La →ₗ[ℤ] D.La := (AddMonoidHom.mk' z hadd).toIntLinearMap
  have hg : ∀ y, g y = z y := fun y => rfl
  obtain ⟨P, hPm, hP⟩ := LinearMap.isIntegral g
  let ψ : 𝓞 D.F →+* Module.End ℤ D.La :=
    (Module.toModuleEnd ℤ (S := D.O) D.La).comp (algebraMap (𝓞 D.F) D.O)
  have hψ : ∀ q y, ψ q y = algebraMap (𝓞 D.F) D.O q • y := fun q y => rfl
  have hψc : ψ c = (p : ℤ) • g := by
    ext y; rw [hψ, hz, LinearMap.smul_apply, hg]
  set d := P.natDegree
  have hQ : Polynomial.aeval (ψ c) (P.scaleRoots (p : ℤ)) = 0 := by
    rw [hψc, Polynomial.aeval_eq_sum_range, Polynomial.natDegree_scaleRoots]
    have h1 : ∀ i ∈ Finset.range (d + 1), (P.scaleRoots (p : ℤ)).coeff i • ((p : ℤ) • g) ^ i
        = (p : ℤ) ^ d • (P.coeff i • g ^ i) := by
      intro i hi
      rw [Polynomial.coeff_scaleRoots, smul_pow, smul_smul, smul_smul]
      congr 1
      rw [_root_.mul_assoc, pow_sub_mul_pow _ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)), _root_.mul_comm]
    rw [Finset.sum_congr rfl h1, ← Finset.smul_sum, ← Polynomial.aeval_eq_sum_range, Polynomial.aeval_def, hP, smul_zero]
  have hQ0 : Polynomial.aeval c (P.scaleRoots (p : ℤ)) = 0 := by
    apply hfaith
    have h2 : ψ (Polynomial.aeval c (P.scaleRoots (p : ℤ))) = Polynomial.aeval (ψ c) (P.scaleRoots (p : ℤ)) :=
      (Polynomial.aeval_algHom_apply ψ.toIntAlgHom c _).symm
    intro y
    rw [← hψ, h2, hQ, LinearMap.zero_apply]
  have hQF : Polynomial.aeval (c : D.F) (P.scaleRoots (p : ℤ)) = 0 := by
    have h3 := congrArg (algebraMap (𝓞 D.F) D.F) hQ0
    rwa [← Polynomial.aeval_algebraMap_apply, map_zero] at h3
  set gam : D.F := (c : D.F) / (p : D.F)
  have hpF : (p : D.F) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hgam : Polynomial.aeval gam P = 0 := by
    have h4 := Polynomial.scaleRoots_eval₂_mul (p := P) (algebraMap ℤ D.F) gam (p : ℤ)
    have h5 : algebraMap ℤ D.F (p : ℤ) * gam = (c : D.F) := by
      simp only [gam, map_natCast, eq_intCast, Int.cast_natCast]; field_simp
    rw [h5, ← Polynomial.aeval_def, hQF, ← Polynomial.aeval_def] at h4
    have h6 : algebraMap ℤ D.F (p : ℤ) ^ P.natDegree ≠ 0 := by
      apply pow_ne_zero; simpa using hpF
    exact (mul_eq_zero.1 h4.symm).resolve_left h6
  have hint : IsIntegral ℤ gam := ⟨P, hPm, by rw [← Polynomial.aeval_def]; exact hgam⟩
  refine ⟨⟨gam, (mem_integralClosure_iff ℤ D.F).2 hint⟩, ?_⟩
  apply RingOfIntegers.ext
  change (c : D.F) = (p : ℤ) • gam
  rw [zsmul_eq_mul, Int.cast_natCast]
  simp only [gam]
  field_simp
end GlobalTheory.HTFaith
