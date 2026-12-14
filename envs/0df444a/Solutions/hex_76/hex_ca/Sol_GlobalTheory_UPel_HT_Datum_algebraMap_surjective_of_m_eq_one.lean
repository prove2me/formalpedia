-- Prove2me | solution 1 for GlobalTheory.UPel.HT.Datum.algebraMap_surjective_of_m_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:07:37.672466+00:00
-- url     : https://prove2.me/submissions/98871968-19e3-4dbd-9a9a-7442bf04a60b

import Mathlib
import Definitions.hex_90.hex_80.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsTjCorrDiagModel
import Definitions.hex_3c.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BiholomorphicLiftSystem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.ES
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT
variable {p : ℕ} [Fact p.Prime]

theorem solution :
    ∀ (p : ℕ) [Fact p.Prime] (D : Datum p), D.m = 1 → Function.Surjective (algebraMap (𝓞 D.F) D.O) := by
  intro p _ D hm
  classical
  have hfree : Module.Free ℤ D.O := D.freeO
  have hfin : Module.Finite ℤ D.O := D.finO
  have hinj : Function.Injective (fun x : D.O => TensorProduct.tmul ℤ x (1 : PadicInt p)) := by
    have h1 : Function.Injective (LinearMap.lTensor D.O (Algebra.linearMap ℤ (PadicInt p))) :=
      Module.Flat.lTensor_preserves_injective_linearMap _ (fun a b hab => by
        simpa only [Algebra.linearMap_apply, algebraMap_int_eq, eq_intCast, Int.cast_inj] using hab)
    have h2 : (fun x : D.O => TensorProduct.tmul ℤ x (1 : PadicInt p)) =
        (LinearMap.lTensor D.O (Algebra.linearMap ℤ (PadicInt p))) ∘ (TensorProduct.rid ℤ D.O).symm := by
      funext x
      rw [Function.comp_apply, TensorProduct.rid_symm_apply, LinearMap.lTensor_tmul, Algebra.linearMap_apply,
        _root_.map_one]
    rw [h2]
    exact h1.comp (TensorProduct.rid ℤ D.O).symm.injective
  obtain ⟨φ⟩ := D.splitP
  have hsub : Subsingleton (Fin D.m) := by
    rw [hm]
    infer_instance
  have hcomm : ∀ u v : TensorProduct ℤ D.O (PadicInt p), u * v = v * u := by
    intro u v
    apply φ.injective
    rw [_root_.map_mul, _root_.map_mul]
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_subsingleton _ i, Fintype.sum_subsingleton _ i,
      Subsingleton.elim j i, _root_.mul_comm]
  have hO : ∀ x y : D.O, x * y = y * x := by
    intro x y
    apply hinj
    have h1 : ∀ a b : D.O, TensorProduct.tmul ℤ (a * b) (1 : PadicInt p) =
        TensorProduct.tmul ℤ a (1 : PadicInt p) * TensorProduct.tmul ℤ b (1 : PadicInt p) := by
      intro a b
      rw [Algebra.TensorProduct.tmul_mul_tmul, _root_.mul_one]
    show TensorProduct.tmul ℤ (x * y) (1 : PadicInt p) = TensorProduct.tmul ℤ (y * x) (1 : PadicInt p)
    rw [h1, h1, hcomm]
  have hnt : Nontrivial D.O := by
    apply Module.nontrivial_of_finrank_pos (R := ℤ)
    rw [D.rankO, hm, one_pow, _root_.one_mul]
    exact Module.finrank_pos
  have hinjA : Function.Injective (algebraMap (𝓞 D.F) D.O) := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    by_contra hc0
    have hI : RingHom.ker (algebraMap (𝓞 D.F) D.O) ≠ ⊥ := by
      intro h
      have hcm : c ∈ RingHom.ker (algebraMap (𝓞 D.F) D.O) := hc
      rw [h, Ideal.mem_bot] at hcm
      exact hc0 hcm
    have hN : Ideal.absNorm (RingHom.ker (algebraMap (𝓞 D.F) D.O)) ≠ 0 :=
      fun h => hI (Ideal.absNorm_eq_zero_iff.mp h)
    have hmem := Ideal.absNorm_mem (RingHom.ker (algebraMap (𝓞 D.F) D.O))
    rw [RingHom.mem_ker, map_natCast] at hmem
    have h2 : ((Ideal.absNorm (RingHom.ker (algebraMap (𝓞 D.F) D.O)) : ℕ) : ℤ) • (1 : D.O) = 0 := by
      rw [Int.smul_one_eq_cast, Int.cast_natCast]
      exact hmem
    rcases smul_eq_zero.mp h2 with h | h
    · exact hN (by exact_mod_cast h)
    · exact one_ne_zero h
  intro x
  obtain ⟨c, e, he, hx⟩ := D.central x (fun y => hO x y)
  have hxint : _root_.IsIntegral ℤ x := Algebra.IsIntegral.isIntegral x
  obtain ⟨P, hPm, hP⟩ := hxint
  have h1 : Polynomial.aeval (algebraMap ℤ D.O e * x) (P.scaleRoots e) = 0 :=
    Polynomial.scaleRoots_aeval_eq_zero (by rw [Polynomial.aeval_def]; exact hP)
  have hex : algebraMap ℤ D.O e * x = algebraMap (𝓞 D.F) D.O c := by
    rw [← hx, zsmul_eq_mul, algebraMap_int_eq, eq_intCast]
  rw [hex, Polynomial.aeval_algebraMap_apply] at h1
  have h3 : Polynomial.aeval c (P.scaleRoots e) = 0 := by
    apply hinjA
    rw [h1, _root_.map_zero]
  have h4 : Polynomial.aeval (algebraMap (𝓞 D.F) D.F c) (P.scaleRoots e) = 0 := by
    rw [Polynomial.aeval_algebraMap_apply, h3, _root_.map_zero]
  have he' : (algebraMap ℤ D.F e) ≠ 0 := by
    rw [algebraMap_int_eq, eq_intCast]
    exact Int.cast_ne_zero.mpr he
  have h5 : Polynomial.aeval (algebraMap (𝓞 D.F) D.F c / algebraMap ℤ D.F e) P = 0 := by
    have h6 := Polynomial.scaleRoots_eval₂_mul (p := P) (algebraMap ℤ D.F)
      (algebraMap (𝓞 D.F) D.F c / algebraMap ℤ D.F e) e
    rw [mul_div_cancel₀ _ he'] at h6
    simp only [← Polynomial.aeval_def] at h6
    rw [h4] at h6
    exact (mul_eq_zero.mp h6.symm).resolve_left (pow_ne_zero _ he')
  have hint : _root_.IsIntegral ℤ (algebraMap (𝓞 D.F) D.F c / algebraMap ℤ D.F e) :=
    ⟨P, hPm, by rw [← Polynomial.aeval_def]; exact h5⟩
  obtain ⟨c', hc'⟩ : ∃ c' : 𝓞 D.F, algebraMap (𝓞 D.F) D.F c' =
      algebraMap (𝓞 D.F) D.F c / algebraMap ℤ D.F e :=
    ⟨⟨_, (mem_integralClosure_iff ℤ D.F).mpr hint⟩, rfl⟩
  refine ⟨c', ?_⟩
  have hcc : c = (e : 𝓞 D.F) * c' := by
    apply NumberField.RingOfIntegers.coe_injective
    rw [_root_.map_mul, map_intCast, hc', ← eq_intCast (algebraMap ℤ D.F) e, mul_div_cancel₀ _ he']
  have h7 : e • (algebraMap (𝓞 D.F) D.O c' - x) = 0 := by
    rw [smul_sub, hx, hcc, _root_.map_mul, map_intCast, ← zsmul_eq_mul, sub_self]
  rcases smul_eq_zero.mp h7 with h | h
  · exact absurd h he
  · exact sub_eq_zero.mp h
