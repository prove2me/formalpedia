-- Prove2me | solution 1 for APSCounting893.Main.direct_affine_section_certificate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T10:06:20.297867+00:00
-- url     : https://prove2.me/submissions/4180c9e0-378e-4f14-bfcb-aca0415ede0a

import Definitions.hex_46.hex_5a.Def_APSCounting893_Main_Geometry
import Definitions.hex_d5.hex_36.Def_APSCounting893_Main_RandomReduction
import Mathlib
import Mathlib.FieldTheory.FinTrdeg
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Theorems.hex_ba.hex_75.Thm_APSCounting893_Main_jacobian_independence_criterion
import Theorems.hex_8a.hex_1b.Thm_OAI_PiExponent_FormalInterpolation_mvPolynomial_exists_coordinate_transcendence_basis
import Theorems.hex_54.hex_08.Thm_OAI_PiExponent_FormalInterpolation_mvPolynomial_quotient_dimension_eq_fraction_field_trdeg_toNat
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma evaluation_substitution {K : Type} [Field K] {n m : ℕ}
    (F : PolynomialMap K n m) (p : Polynomials K m) (x : Affine K n) :
    eval x (eval₂Hom MvPolynomial.C F p) = eval (evaluate F x) p := by
  have heq : (eval x).comp (eval₂Hom MvPolynomial.C F) = eval (evaluate F x) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro i; simp [evaluate]
  exact RingHom.congr_fun heq p

lemma image_vanishingIdeal_eq_kernel {K : Type} [Field K] [Infinite K] {n m : ℕ}
    (F : PolynomialMap K n m) :
    vanishingIdeal K (Set.range (evaluate F)) = RingHom.ker (eval₂Hom MvPolynomial.C F) := by
  ext p
  constructor
  · intro hp
    rw [RingHom.mem_ker]
    apply MvPolynomial.funext
    intro x
    rw [evaluation_substitution]
    simpa only [map_zero, aeval_def, Algebra.algebraMap_self, eval₂_id] using
      hp (evaluate F x) (Set.mem_range_self x)
  · intro hp y hy
    obtain ⟨x, rfl⟩ := hy
    rw [RingHom.mem_ker] at hp
    rw [aeval_def, Algebra.algebraMap_self, eval₂_id, ← evaluation_substitution, hp, map_zero]

lemma hasAPS_iff_annihilator {n m : ℕ} (F : PolynomialMap ℂ n m) :
    hasAPS F ↔ ∀ p ∈ annihilator F, eval (0 : Affine ℂ m) p = 0 := by
  unfold hasAPS imageClosure RSCapacity.zClosure
  rw [image_vanishingIdeal_eq_kernel]
  rfl

lemma isAlgSet_zeroLocus {K : Type} [Field K] {n : ℕ}
    (I : Ideal (Polynomials K n)) : RSCapacity.IsAlgSet (zeroLocus K I) := by
  refine ⟨I, ?_⟩
  ext x
  simp only [mem_zeroLocus_iff, RSCapacity.zeroSet, Set.mem_setOf_eq,
    aeval_def, Algebra.algebraMap_self, eval₂_id, SetLike.mem_coe]

lemma isAlgSet_eq_zeroLocus {K : Type} [Field K] {n : ℕ}
    {X : Set (Affine K n)} (hX : RSCapacity.IsAlgSet X) :
    X = zeroLocus K (vanishingIdeal K X) := by
  apply Set.Subset.antisymm (zeroLocus_vanishingIdeal_le X)
  obtain ⟨S, rfl⟩ := hX
  intro x hx p hp
  have hv : p ∈ vanishingIdeal K (RSCapacity.zeroSet S) := by
    intro y hy
    simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using hy p hp
  simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using hx p hv

lemma irreducibleAffine_ideal_prime {K : Type} [Field K] {n : ℕ}
    {X : Set (Affine K n)} (hX : IrreducibleAffine X) :
    (vanishingIdeal K X).IsPrime := by
  refine ⟨?_, ?_⟩
  · intro htop
    obtain ⟨x, hx⟩ := hX.1
    have hone : (1 : Polynomials K n) ∈ vanishingIdeal K X := by rw [htop]; trivial
    have := hone x hx
    simpa using this
  · intro p q hpq
    let A := RSCapacity.zeroSet ({p} : Set (Polynomials K n))
    let B := RSCapacity.zeroSet ({q} : Set (Polynomials K n))
    have hAB : X ⊆ A ∪ B := by
      intro x hx
      have hprod : eval x p * eval x q = 0 := by
        simpa only [map_mul, aeval_def, Algebra.algebraMap_self, eval₂_id] using hpq x hx
      rcases mul_eq_zero.mp hprod with hp | hq
      · left; simpa [A, RSCapacity.zeroSet] using hp
      · right; simpa [B, RSCapacity.zeroSet] using hq
    rcases hX.2.2 A B ⟨{p}, rfl⟩ ⟨{q}, rfl⟩ hAB with hA | hB
    · left
      intro x hx
      simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using (hA hx) p (Set.mem_singleton p)
    · right
      intro x hx
      simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using (hB hx) q (Set.mem_singleton q)

lemma prime_ideal_irreducibleAffine {K : Type} [Field K] {n : ℕ}
    {X : Set (Affine K n)} (hne : X.Nonempty) (hclosed : RSCapacity.IsAlgSet X)
    (hprime : (vanishingIdeal K X).IsPrime) : IrreducibleAffine X := by
  classical
  refine ⟨hne, hclosed, ?_⟩
  intro A B hA hB hAB
  by_cases hXA : X ⊆ A
  · exact Or.inl hXA
  by_cases hXB : X ⊆ B
  · exact Or.inr hXB
  obtain ⟨x, hx, hxA⟩ := Set.not_subset.mp hXA
  obtain ⟨y, hy, hyB⟩ := Set.not_subset.mp hXB
  rw [isAlgSet_eq_zeroLocus hA] at hxA
  rw [isAlgSet_eq_zeroLocus hB] at hyB
  simp only [mem_zeroLocus_iff, not_forall, exists_prop] at hxA hyB
  obtain ⟨p, hpA, hpx⟩ := hxA
  obtain ⟨q, hqB, hqy⟩ := hyB
  have hpq : p * q ∈ vanishingIdeal K X := by
    intro z hz
    rcases hAB hz with hzA | hzB
    · simp only [map_mul, hpA z hzA, zero_mul]
    · simp only [map_mul, hqB z hzB, mul_zero]
  rcases hprime.mem_or_mem hpq with hpX | hqX
  · exact (hpx (hpX x hx)).elim
  · exact (hqy (hqX y hy)).elim

lemma vanishingIdeal_zClosure {K : Type} [Field K] {n : ℕ} (X : Set (Affine K n)) :
    vanishingIdeal K (RSCapacity.zClosure X) = vanishingIdeal K X := by
  apply le_antisymm
  · exact vanishingIdeal_anti_mono (zeroLocus_vanishingIdeal_le X)
  · intro p hp x hx
    exact hx p hp

lemma irreducibleAffine_imageClosure {K : Type} [Field K] [Infinite K] {n m : ℕ}
    (F : PolynomialMap K n m) : IrreducibleAffine (imageClosure F) := by
  apply prime_ideal_irreducibleAffine
  · exact ⟨evaluate F 0, zeroLocus_vanishingIdeal_le _ (Set.mem_range_self 0)⟩
  · exact isAlgSet_zeroLocus _
  · unfold imageClosure
    rw [vanishingIdeal_zClosure, image_vanishingIdeal_eq_kernel]
    exact RingHom.ker_isPrime _

noncomputable def coordinatePullback {K : Type} [Field K] {n m : ℕ}
    (X : Set (Affine K n)) (F : PolynomialMap K n m) :
    Polynomials K m →+* CoordinateRing X :=
  (Ideal.Quotient.mk (vanishingIdeal K X)).comp (eval₂Hom MvPolynomial.C F)

noncomputable def coordinatePullbackAlgebra {K : Type} [Field K] {n m : ℕ}
    (X : Set (Affine K n)) (F : PolynomialMap K n m) :
    Algebra (Polynomials K m) (CoordinateRing X) := (coordinatePullback X F).toAlgebra

lemma finiteMorphism_module_finite {K : Type} [Field K] {n m : ℕ}
    (X : Set (Affine K n)) (F : PolynomialMap K n m) (hfinite : FiniteMorphism X F) :
    letI : Algebra (Polynomials K m) (CoordinateRing X) := coordinatePullbackAlgebra X F
    Module.Finite (Polynomials K m) (CoordinateRing X) := by
  classical
  letI : Algebra (Polynomials K m) (CoordinateRing X) := coordinatePullbackAlgebra X F
  have halg : algebraMap (Polynomials K m) (CoordinateRing X) = coordinatePullback X F := rfl
  obtain ⟨s, generators, hgen⟩ := hfinite
  let g : Fin s → CoordinateRing X := fun i => Ideal.Quotient.mk _ (generators i)
  rw [Module.finite_def, Submodule.fg_def]
  refine ⟨Set.range g, Set.finite_range g, ?_⟩
  rw [Submodule.eq_top_iff']
  intro b
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨coefficients, hcoeff⟩ := hgen p
  have hz : p - ∑ i : Fin s, (eval₂Hom MvPolynomial.C F (coefficients i)) * generators i ∈
      vanishingIdeal K X := by
    intro x hx
    simp only [aeval_def, Algebra.algebraMap_self, eval₂_id, map_sub, map_sum, map_mul,
      evaluation_substitution, sub_eq_zero]
    exact hcoeff x hx
  have heq : Ideal.Quotient.mk (vanishingIdeal K X) p =
      ∑ i : Fin s, coefficients i • g i := by
    apply sub_eq_zero.mp
    have h := (Ideal.Quotient.eq_zero_iff_mem).mpr hz
    simpa only [map_sub, map_sum, map_mul, Algebra.smul_def,
      halg, coordinatePullback, RingHom.comp_apply, g] using h
  rw [heq]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

lemma coordinatePullback_injective_of_dominant {K : Type} [Field K] [Infinite K] {n m : ℕ}
    (X : Set (Affine K n)) (F : PolynomialMap K n m)
    (hdom : RSCapacity.zClosure (evaluate F '' X) = Set.univ) :
    Function.Injective (coordinatePullback X F) := by
  rw [RingHom.injective_iff_ker_eq_bot]
  apply le_antisymm ?_ bot_le
  intro p hp
  have hz : eval₂Hom MvPolynomial.C F p ∈ vanishingIdeal K X :=
    Ideal.Quotient.eq_zero_iff_mem.mp hp
  have hpI : p ∈ vanishingIdeal K (evaluate F '' X) := by
    rintro y ⟨x, hx, rfl⟩
    simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id, evaluation_substitution] using hz x hx
  rw [Ideal.mem_bot]
  apply MvPolynomial.funext
  intro y
  have hy : y ∈ RSCapacity.zClosure (evaluate F '' X) := by rw [hdom]; trivial
  simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id, map_zero] using hy p hpI

noncomputable def hahnValuationRing : ValuationSubring PuiseuxAmbient :=
  (AddValuation.toValuation (HahnSeries.addVal ℚ ℂ)).valuationSubring

lemma constant_in_hahnValuationRing (c : ℂ) : HahnSeries.C c ∈ hahnValuationRing := by
  change 0 ≤ (HahnSeries.single (0 : ℚ) c).orderTop
  exact HahnSeries.orderTop_single_le

lemma positive_series_relation {m : ℕ} (p : Polynomials ℂ m)
    (y : Affine PuiseuxAmbient m) (hy : ∀ i, 0 < (y i).orderTop)
    (hrel : MvPolynomial.eval₂ HahnSeries.C y p = 0) :
    eval (0 : Affine ℂ m) p = 0 := by
  classical
  let V := hahnValuationRing
  let c0 : ℂ →+* V :=
    { toFun := fun c => ⟨HahnSeries.C c, constant_in_hahnValuationRing c⟩
      map_zero' := Subtype.ext (HahnSeries.C.map_zero)
      map_one' := Subtype.ext (HahnSeries.C.map_one)
      map_add' := fun a b => Subtype.ext (HahnSeries.C.map_add a b)
      map_mul' := fun a b => Subtype.ext (HahnSeries.C.map_mul a b) }
  let z : Fin m → V := fun i => ⟨y i, le_of_lt (hy i)⟩
  have hz : MvPolynomial.eval₂ c0 z p = 0 := by
    apply Subtype.val_injective
    change V.subtype (MvPolynomial.eval₂ c0 z p) = 0
    rw [MvPolynomial.hom_eval₂]
    exact hrel
  let res := IsLocalRing.residue V
  have hzi (i : Fin m) : res (z i) = 0 := by
    apply (IsLocalRing.residue_eq_zero_iff _).mpr
    apply (Valuation.mem_maximalIdeal_iff (v := AddValuation.toValuation (HahnSeries.addVal ℚ ℂ))).mpr
    exact hy i
  let phi : ℂ →+* IsLocalRing.ResidueField V := res.comp c0
  have heq : MvPolynomial.eval₂ phi (fun _ : Fin m => 0) p = 0 := by
    have h := congrArg res hz
    rw [MvPolynomial.hom_eval₂] at h
    simpa only [hzi, map_zero] using h
  apply phi.injective
  rw [map_zero]
  have hmap : phi (eval (0 : Affine ℂ m) p) = MvPolynomial.eval₂ phi (fun _ : Fin m => 0) p := by
    simpa only [RingHom.comp_id, Pi.zero_apply, map_zero, eval₂_id] using
      (MvPolynomial.hom_eval₂ p (RingHom.id ℂ) phi (0 : Affine ℂ m))
  exact hmap.trans heq

lemma approximateVanishing_implies_hasAPS {n m : ℕ} (F : PolynomialMap ℂ n m)
    (hF : (approximateVanishing F).Nonempty) : hasAPS F := by
  rw [hasAPS_iff_annihilator]
  obtain ⟨x, hx⟩ := hF
  intro p hp
  apply positive_series_relation p (fun j => MvPolynomial.eval₂ HahnSeries.C x (F j)) hx.2
  have heq : (MvPolynomial.eval₂Hom HahnSeries.C x).comp (MvPolynomial.eval₂Hom MvPolynomial.C F) =
      MvPolynomial.eval₂Hom HahnSeries.C (fun j => MvPolynomial.eval₂ HahnSeries.C x (F j)) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro j; simp
  have hp0 : MvPolynomial.eval₂Hom MvPolynomial.C F p = 0 := hp
  have h := RingHom.congr_fun heq p
  rw [RingHom.comp_apply, hp0, map_zero] at h
  exact h.symm

end APSCounting893.Main
end Component_0

section Component_1

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma totalDegree_pderiv_lt {K : Type*} [CommRing K] [IsDomain K] {ι : Type*}
    (p : MvPolynomial (ι) K) (i : ι) (h : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree < p.totalDegree := by
  classical
  have hs (e : ι →₀ ℕ) (he : e ∈ (pderiv i p).support) :
      e.sum (fun _ k => k) + 1 ≤ p.totalDegree := by
    have hcoef := MvPolynomial.mem_support_iff.mp he
    rw [MvPolynomial.coeff_pderiv] at hcoef
    have hq : p.coeff (e + Finsupp.single i 1) ≠ 0 :=
      fun hz => hcoef (by rw [hz, zero_mul])
    have hh := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hq)
    have heq : (e + Finsupp.single i 1).sum (fun _ k => k) = e.sum (fun _ k => k) + 1 := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
      simp
    rwa [heq] at hh
  have hd : 0 < p.totalDegree := by
    obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr h
    have hh := hs e he
    omega
  have hb : (pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
    rw [MvPolynomial.totalDegree]
    apply Finset.sup_le
    intro e he
    have hh := hs e he
    omega
  omega

lemma eq_C_of_forall_pderiv_zero {K : Type*} [CommRing K] [IsDomain K] [CharZero K] {ι : Type*}
    (p : MvPolynomial (ι) K) (hp : ∀ i, pderiv i p = 0) :
    p = MvPolynomial.C (p.coeff 0) := by
  classical
  ext e
  by_cases he : e = 0
  · subst e
    simp
  have hi : ∃ i, e i ≠ 0 := by
    by_contra h
    push Not at h
    exact he (Finsupp.ext h)
  obtain ⟨i, hi⟩ := hi
  have hle : Finsupp.single i 1 ≤ e := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
  have hre : e - Finsupp.single i 1 + Finsupp.single i 1 = e := tsub_add_cancel_of_le hle
  have hc := congrArg (MvPolynomial.coeff (e - Finsupp.single i 1)) (hp i)
  rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero, hre] at hc
  have hval : (e - Finsupp.single i 1 : ι →₀ ℕ) i + 1 = e i := by
    simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
    omega
  have hn : (((e - Finsupp.single i 1 : ι →₀ ℕ) i : ℕ) : K) + 1 ≠ 0 := by
    have hh : (((e - Finsupp.single i 1 : ι →₀ ℕ) i + 1 : ℕ) : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by omega)
    simpa only [Nat.cast_add, Nat.cast_one] using hh
  have hpc : p.coeff e = 0 := (mul_eq_zero.mp hc).resolve_right hn
  simp [MvPolynomial.coeff_C, Ne.symm he, hpc]

lemma pderiv_aeval_chain {K : Type*} [CommRing K] [IsDomain K] {ι κ : Type*} [Fintype ι]
    (F : ι → MvPolynomial (κ) K) (p : MvPolynomial (ι) K) (j : κ) :
    pderiv j (MvPolynomial.aeval F p) =
      ∑ i, MvPolynomial.aeval F (pderiv i p) * pderiv j (F i) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp [MvPolynomial.aeval_C, MvPolynomial.pderiv_C]
  | add p q hp hq =>
    simp only [map_add, hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p k hp =>
    simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.pderiv_mul, hp,
      map_add, MvPolynomial.pderiv_X, map_mul, MvPolynomial.aeval_X]
    simp only [add_mul, Finset.sum_add_distrib]
    have h1 : (∑ i, MvPolynomial.aeval F (pderiv i p) * pderiv j (F i)) * F k =
        ∑ i, MvPolynomial.aeval F (pderiv i p) * F k * pderiv j (F i) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    rw [h1]
    congr 1
    simp [Pi.single_apply, Finset.mul_sum, mul_assoc]

end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma parameterMap_eval_zero {n r : ℕ} (p : SectionParameter n r) :
    evaluate (parameterMap p) (0 : Affine ℂ r) = fun i => (p.2 i : ℂ) := by
  funext i
  simp [evaluate,parameterMap]
lemma parameterMap_pderiv {n r : ℕ} (p : SectionParameter n r) (i : Fin n) (j : Fin r) :
    pderiv j (parameterMap p i)=MvPolynomial.C (p.1 i j : ℂ) := by
  classical
  simp [parameterMap,MvPolynomial.pderiv_X,Pi.single_apply]
lemma parameterMap_jacobian_zero {n r : ℕ} (p : SectionParameter n r)
    (q : MvPolynomial (Fin n) ℂ) (j : Fin r) :
    MvPolynomial.eval (0 : Affine ℂ r)
      (pderiv j (MvPolynomial.aeval (parameterMap p) q)) =
        ∑ a : Fin n, MvPolynomial.eval (fun i => (p.2 i : ℂ)) (pderiv a q)*
          (p.1 a j : ℂ) := by
  classical
  rw [pderiv_aeval_chain]
  simp only [map_sum,map_mul,parameterMap_pderiv,MvPolynomial.eval_C]
  apply Finset.sum_congr rfl
  intro a ha
  have he : MvPolynomial.eval (0 : Affine ℂ r)
      (MvPolynomial.aeval (parameterMap p) (pderiv a q))=
      MvPolynomial.eval (fun i => (p.2 i : ℂ)) (pderiv a q) := by
    change MvPolynomial.eval (0 : Affine ℂ r)
      (MvPolynomial.eval₂Hom MvPolynomial.C (parameterMap p) (pderiv a q))=_
    rw [evaluation_substitution,parameterMap_eval_zero]
  exact congrArg (fun z => z*(p.1 a j : ℂ)) he
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace APSCounting893.Main

lemma polynomial_matrix_det_degree {K : Type} [CommRing K] {σ : Type} {r : ℕ}
    (A : Matrix (Fin r) (Fin r) (MvPolynomial σ K)) (D : ℕ)
    (hA : ∀ i j,(A i j).totalDegree≤D) : A.det.totalDegree≤r*D := by
  classical
  rw [Matrix.det_apply]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro e he
  change (((Equiv.Perm.sign e : ℤ) • ∏ i,A (e i) i)).totalDegree≤_
  apply (MvPolynomial.totalDegree_smul_le _ _).trans
  apply (MvPolynomial.totalDegree_finsetProd _ _).trans
  calc
    (∑ i : Fin r,(A (e i) i).totalDegree) ≤ ∑ _i : Fin r,D := Finset.sum_le_sum (fun i hi => hA _ _)
    _ = r*D := by simp

end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
set_option maxHeartbeats 400000
open MvPolynomial
namespace APSCounting893.Main
lemma totalDegree_eval₂_bounded_general {K L σ : Type} [CommRing K] [CommRing L] {n : ℕ}
    (f : K →+* L) (g : Fin n → MvPolynomial σ L) (D : ℕ)
    (hg : ∀ i, (g i).totalDegree ≤ D) (p : MvPolynomial (Fin n) K) :
    (eval₂Hom (MvPolynomial.C.comp f) g p).totalDegree ≤ D * p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro e he
  rw [eval₂Hom_monomial]
  apply (totalDegree_mul _ _).trans
  simp only [RingHom.coe_comp, Function.comp_apply, totalDegree_C, zero_add]
  rw [Finsupp.prod_pow]
  apply (totalDegree_finsetProd _ _).trans
  apply le_trans (Finset.sum_le_sum (fun i _ =>
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hg i))))
  rw [← Finset.sum_mul]
  simpa [Finsupp.sum_fintype, Nat.mul_comm] using Nat.mul_le_mul_right D (le_totalDegree he)

end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
noncomputable def directAffineCertificateMatrix {K : Type} [Field K] {n r : ℕ}
    (F : Fin r → MvPolynomial (Fin n) K) :
    Matrix (Fin r) (Fin r) (MvPolynomial (Fin n × Fin (r+1)) K) :=
  fun i j => ∑ a : Fin n,
    (MvPolynomial.eval₂Hom MvPolynomial.C
      (fun l => MvPolynomial.X (l,Fin.last r)) (pderiv a (F i)))*
        MvPolynomial.X (a,j.castSucc)
lemma direct_affine_translation_eval {K : Type} [Field K] {n r : ℕ}
    (s : Fin n × Fin (r+1) → K) (p : MvPolynomial (Fin n) K) :
    MvPolynomial.eval s
      (MvPolynomial.eval₂Hom MvPolynomial.C (fun l => MvPolynomial.X (l,Fin.last r)) p)=
        MvPolynomial.eval (fun l => s (l,Fin.last r)) p := by
  have he : (MvPolynomial.eval s).comp
      (MvPolynomial.eval₂Hom MvPolynomial.C (fun l => MvPolynomial.X (l,Fin.last r)))=
      MvPolynomial.eval (fun l => s (l,Fin.last r)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · intro i
      simp
  exact RingHom.congr_fun he p
lemma direct_affine_certificate_matrix_eval {K : Type} [Field K] {n r : ℕ}
    (F : Fin r → MvPolynomial (Fin n) K) (s : Fin n × Fin (r+1) → K) :
    (directAffineCertificateMatrix F).map (MvPolynomial.eval s)=
      fun i j => ∑ a : Fin n,
        MvPolynomial.eval (fun l => s (l,Fin.last r)) (pderiv a (F i))*s (a,j.castSucc) := by
  ext i j
  simp only [Matrix.map_apply,directAffineCertificateMatrix,map_sum,map_mul,
    direct_affine_translation_eval,MvPolynomial.eval_X]
lemma direct_affine_certificate_degree {K : Type} [Field K] {n r : ℕ}
    (F : Fin r → MvPolynomial (Fin n) K) (d : ℕ) (hd : 1 ≤ d)
    (hF : ∀ i, (F i).totalDegree ≤ d) :
    (directAffineCertificateMatrix F).det.totalDegree ≤ r*d := by
  classical
  apply polynomial_matrix_det_degree
  intro i j
  apply MvPolynomial.totalDegree_finsetSum_le
  intro a ha
  apply (MvPolynomial.totalDegree_mul _ _).trans
  have hDeriv : (pderiv a (F i)).totalDegree ≤ d-1 := by
    by_cases hz : pderiv a (F i)=0
    · simp [hz]
    · have hh := totalDegree_pderiv_lt (F i) a hz
      have hfi := hF i
      omega
  have hSub := totalDegree_eval₂_bounded_general (RingHom.id K)
    (fun l : Fin n => (MvPolynomial.X (l,Fin.last r) : MvPolynomial (Fin n × Fin (r+1)) K))
    1 (fun l => by simp) (pderiv a (F i))
  simp only [RingHom.comp_id,one_mul] at hSub
  have hX : (MvPolynomial.X (a,j.castSucc) : MvPolynomial (Fin n × Fin (r+1)) K).totalDegree=1 := by simp
  omega
end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
namespace APSCounting893.Main
open MvPolynomial
noncomputable def composePolynomialMap {K : Type} [Field K] {n m r : ℕ}
    (F : PolynomialMap K n m) (G : PolynomialMap K m r) : PolynomialMap K n r :=
  fun j => MvPolynomial.eval₂Hom MvPolynomial.C F (G j)

lemma evaluate_composePolynomialMap {K : Type} [Field K] {n m r : ℕ}
    (F : PolynomialMap K n m) (G : PolynomialMap K m r) (x : Affine K n) :
    evaluate (composePolynomialMap F G) x = evaluate G (evaluate F x) := by
  funext j
  exact evaluation_substitution F (G j) x

end APSCounting893.Main
end Component_6

section Component_7
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma imageClosure_vanishingIdeal_eq_kernel {K : Type} [Field K] [Infinite K] {n m : ℕ}
    (F : PolynomialMap K n m) :
    vanishingIdeal K (imageClosure F) = RingHom.ker (MvPolynomial.aeval F).toRingHom := by
  rw [imageClosure,vanishingIdeal_zClosure,image_vanishingIdeal_eq_kernel]
  rfl

noncomputable def imageCoordinateAlgebraMap {K : Type} [Field K] [Infinite K] {n m : ℕ}
    (F : PolynomialMap K n m) : CoordinateRing (imageClosure F) →ₐ[K] MvPolynomial (Fin n) K :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval F) (fun p hp => by
    rw [imageClosure_vanishingIdeal_eq_kernel] at hp
    exact hp)

lemma imageCoordinateAlgebraMap_mk {K : Type} [Field K] [Infinite K] {n m : ℕ}
    (F : PolynomialMap K n m) (p : Polynomials K m) :
    imageCoordinateAlgebraMap F (Ideal.Quotient.mk (vanishingIdeal K (imageClosure F)) p) =
      MvPolynomial.aeval F p := rfl

lemma imageCoordinateAlgebraMap_injective {K : Type} [Field K] [Infinite K] {n m : ℕ}
    (F : PolynomialMap K n m) : Function.Injective (imageCoordinateAlgebraMap F) := by
  apply (injective_iff_map_eq_zero (imageCoordinateAlgebraMap F).toRingHom).mpr
  intro x hx
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [imageClosure_vanishingIdeal_eq_kernel]
  change MvPolynomial.aeval F p = 0
  change imageCoordinateAlgebraMap F (Ideal.Quotient.mk _ p) = 0 at hx
  rw [imageCoordinateAlgebraMap_mk] at hx
  exact hx

lemma imageCoordinateAlgebraMap_coordinate {K : Type} [Field K] [Infinite K] {n m : ℕ}
    (F : PolynomialMap K n m) (j : Fin m) :
    imageCoordinateAlgebraMap F (coordinate (imageClosure F) j) = F j := by
  change imageCoordinateAlgebraMap F (Ideal.Quotient.mk _ (MvPolynomial.X j)) = F j
  rw [imageCoordinateAlgebraMap_mk,MvPolynomial.aeval_X]

end APSCounting893.Main
end Component_7

section Component_8
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 100000
set_option maxSynthPendingDepth 5
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma prime_quotient_dimension_lower_of_independent {m r : ℕ}
    (P : Ideal (MvPolynomial (Fin (m+1)) ℂ)) [P.IsPrime]
    (v : Fin r → MvPolynomial (Fin (m+1)) ℂ ⧸ P) (hv : AlgebraicIndependent ℂ v) :
    ((r : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin (m+1)) ℂ ⧸ P) := by
  classical
  let A := MvPolynomial (Fin (m+1)) ℂ ⧸ P
  let L := FractionRing A
  letI : Algebra.EssFiniteType A L := Algebra.EssFiniteType.of_isLocalization L (nonZeroDivisors A)
  letI : Algebra.EssFiniteType ℂ L := Algebra.EssFiniteType.comp ℂ A L
  let f : A →ₐ[ℂ] L := IsScalarTower.toAlgHom ℂ A L
  have hfield := hv.map' (f := f) (IsFractionRing.injective A L)
  have hcard := hfield.cardinalMk_le_trdeg
  have hfinite := trdeg_lt_aleph0 ℂ L
  have hnat := Cardinal.toNat_le_toNat hcard hfinite
  have hn : r ≤ (Algebra.trdeg ℂ L).toNat := by simpa using hnat
  rw [OAI.PiExponent.FormalInterpolation.mvPolynomial_quotient_dimension_eq_fraction_field_trdeg_toNat P]
  exact_mod_cast hn

end APSCounting893.Main
end Component_8

section Component_9
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma image_dimension_lower_of_independent_coordinates {n m r : ℕ}
    (F : PolynomialMap ℂ n (m+1)) (g : Fin r → Fin (m+1))
    (hF : AlgebraicIndependent ℂ (F ∘ g)) :
    ((r : ℕ∞) : WithBot ℕ∞) ≤ RSCapacity.algDim (imageClosure F) := by
  classical
  let P := vanishingIdeal ℂ (imageClosure F)
  letI : P.IsPrime := irreducibleAffine_ideal_prime (irreducibleAffine_imageClosure F)
  have hcoord : AlgebraicIndependent ℂ (fun i => coordinate (imageClosure F) (g i)) := by
    apply AlgebraicIndependent.of_comp (imageCoordinateAlgebraMap F)
    have he : (imageCoordinateAlgebraMap F ∘ (fun i => coordinate (imageClosure F) (g i))) = F ∘ g := by
      funext i
      exact imageCoordinateAlgebraMap_coordinate F (g i)
    rw [he]
    exact hF
  exact prime_quotient_dimension_lower_of_independent P _ hcoord

end APSCounting893.Main
end Component_9

section Component_10
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma closed_subset_eq_of_dimension {K : Type} [Field K] {m r : ℕ}
    (X Y : Set (Affine K m)) (hX : RSCapacity.IsAlgSet X) (hY : IrreducibleAffine Y)
    (hXY : X ⊆ Y) (hYdim : RSCapacity.algDim Y = ((r : ℕ∞) : WithBot ℕ∞))
    (hXdim : ((r : ℕ∞) : WithBot ℕ∞) ≤ RSCapacity.algDim X) : X = Y := by
  classical
  let I := vanishingIdeal K Y
  let J := vanishingIdeal K X
  have hIJ : I ≤ J := vanishingIdeal_anti_mono hXY
  have heq : I = J := by
    by_contra hne
    have hlt : I < J := lt_of_le_of_ne hIJ hne
    obtain ⟨p,hpJ,hpI⟩ := SetLike.exists_of_lt hlt
    letI : I.IsPrime := irreducibleAffine_ideal_prime hY
    let f : (Polynomials K m ⧸ I) →+* (Polynomials K m ⧸ J) := Ideal.Quotient.factor hIJ
    have hf : Function.Surjective f := Ideal.Quotient.factor_surjective hIJ
    have hpn : Ideal.Quotient.mk I p ≠ 0 := fun h => hpI (Ideal.Quotient.eq_zero_iff_mem.mp h)
    have hzero : f (Ideal.Quotient.mk I p) = 0 := by
      rw [Ideal.Quotient.factor_mk,Ideal.Quotient.eq_zero_iff_mem]
      exact hpJ
    have hd := ringKrullDim_succ_le_of_surjective f hf (mem_nonZeroDivisors_iff_ne_zero.mpr hpn) hzero
    change ringKrullDim (Polynomials K m ⧸ I) = ((r : ℕ∞) : WithBot ℕ∞) at hYdim
    change ((r : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim (Polynomials K m ⧸ J) at hXdim
    have hh := (add_le_add hXdim le_rfl).trans hd
    rw [hYdim] at hh
    have hbad : r+1 ≤ r := by exact_mod_cast hh
    omega
  rw [isAlgSet_eq_zeroLocus hX,isAlgSet_eq_zeroLocus hY.2.1]
  exact congrArg (MvPolynomial.zeroLocus K) heq.symm

end APSCounting893.Main
end Component_10

section Component_11
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma imageClosure_compose_subset {K : Type} [Field K] {n a m : ℕ}
    (P : PolynomialMap K a n) (F : PolynomialMap K n m) :
    imageClosure (composePolynomialMap P F) ⊆ imageClosure F := by
  apply MvPolynomial.zeroLocus_anti_mono
  apply MvPolynomial.vanishingIdeal_anti_mono
  rintro y ⟨x,rfl⟩
  exact ⟨evaluate P x,(evaluate_composePolynomialMap P F x).symm⟩

lemma imageClosure_section_eq_of_independent_coordinates {n a m r : ℕ}
    (P : PolynomialMap ℂ a n) (F : PolynomialMap ℂ n (m+1))
    (hdim : RSCapacity.algDim (imageClosure F) = ((r : ℕ∞) : WithBot ℕ∞))
    (g : Fin r → Fin (m+1))
    (hG : AlgebraicIndependent ℂ ((composePolynomialMap P F) ∘ g)) :
    imageClosure (composePolynomialMap P F) = imageClosure F := by
  apply closed_subset_eq_of_dimension
  · exact (irreducibleAffine_imageClosure _).2.1
  · exact irreducibleAffine_imageClosure F
  · exact imageClosure_compose_subset P F
  · exact hdim
  · exact image_dimension_lower_of_independent_coordinates _ g hG

end APSCounting893.Main
end Component_11

section Component_12
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma direct_affine_section_criterion {n m r : ℕ} (F : PolynomialMap ℂ n (m+1))
    (hdim : RSCapacity.algDim (imageClosure F)=((r : ℕ∞) : WithBot ℕ∞))
    (g : Fin r → Fin (m+1)) (s : Fin n × Fin (r+1) → ℚ)
    (hs : MvPolynomial.eval (fun a => (s a : ℂ))
      (directAffineCertificateMatrix (F ∘ g)).det≠0) :
    imageClosure (composePolynomialMap
      (parameterMap ((fun i j => s (i,j.castSucc)),(fun i => s (i,Fin.last r)))) F)=
        imageClosure F := by
  classical
  let p : SectionParameter n r :=
    ((fun i j => s (i,j.castSucc)),(fun i => s (i,Fin.last r)))
  let H := composePolynomialMap (parameterMap p) F
  have hMatrix : (Matrix.of (fun i j : Fin r => pderiv j ((H ∘ g) i))).map
      (MvPolynomial.eval (0 : Affine ℂ r))=
      (directAffineCertificateMatrix (F ∘ g)).map
        (MvPolynomial.eval (fun a => (s a : ℂ))) := by
    rw [direct_affine_certificate_matrix_eval]
    ext i j
    change MvPolynomial.eval (0 : Affine ℂ r)
      (pderiv j (MvPolynomial.aeval (parameterMap p) (F (g i))))=_
    rw [parameterMap_jacobian_zero]
    rfl
  have hDet : (Matrix.of (fun i j : Fin r => pderiv j ((H ∘ g) i))).det≠0 := by
    intro hz
    apply hs
    rw [RingHom.map_det]
    change ((directAffineCertificateMatrix (F ∘ g)).map
      (MvPolynomial.eval (fun a => (s a : ℂ)))).det=0
    rw [←hMatrix]
    have he := congrArg (MvPolynomial.eval (0 : Affine ℂ r)) hz
    rw [RingHom.map_det,map_zero] at he
    exact he
  apply imageClosure_section_eq_of_independent_coordinates _ F hdim g
  apply (jacobian_independence_criterion _).mpr
  exact ⟨id,Function.injective_id,hDet⟩
end APSCounting893.Main
end Component_12

section Component_13
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
open MvPolynomial
lemma direct_affine_certificate_nonzero {K : Type} [Field K] [Infinite K] {n r : ℕ}
    (F : Fin r → MvPolynomial (Fin n) K) (j : Fin r → Fin n)
    (hJ : (Matrix.of (fun i l => pderiv (j l) (F i))).det≠0) :
    (directAffineCertificateMatrix F).det≠0 := by
  classical
  obtain ⟨x,hx⟩ : ∃ x : Fin n → K,
      MvPolynomial.eval x (Matrix.of (fun i l => pderiv (j l) (F i))).det≠0 := by
    by_contra hh
    push Not at hh
    apply hJ
    apply MvPolynomial.funext
    intro x
    simpa only [map_zero] using hh x
  let s : Fin n × Fin (r+1) → K := fun a =>
    Fin.lastCases (x a.1) (fun l => if a.1=j l then 1 else 0) a.2
  have hTranslation : (fun a => s (a,Fin.last r))=x := by
    funext a
    simp only [s,Fin.lastCases_last]
  have hMatrix :
      (directAffineCertificateMatrix F).map (MvPolynomial.eval s)=
        (Matrix.of (fun i l => pderiv (j l) (F i))).map (MvPolynomial.eval x) := by
    rw [direct_affine_certificate_matrix_eval,hTranslation]
    ext i l
    simp [s,Matrix.map_apply,Matrix.of_apply]
  intro hz
  apply hx
  rw [RingHom.map_det]
  change ((Matrix.of (fun i l => pderiv (j l) (F i))).map (MvPolynomial.eval x)).det=0
  rw [←hMatrix]
  have he := congrArg (MvPolynomial.eval s) hz
  rw [RingHom.map_det,map_zero] at he
  exact he
end APSCounting893.Main
end Component_13

section Component_14
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma exists_independent_image_coordinates {n m r : ℕ} (F : PolynomialMap ℂ n (m+1))
    (hdim : RSCapacity.algDim (imageClosure F) = ((r : ℕ∞) : WithBot ℕ∞)) :
    ∃ g : Fin r → Fin (m+1), Function.Injective g ∧ AlgebraicIndependent ℂ (F ∘ g) := by
  classical
  let S := MvPolynomial (Fin (m+1)) ℂ
  let R := MvPolynomial (Fin n) ℂ
  let P : Ideal S := RingHom.ker (MvPolynomial.aeval F).toRingHom
  letI : P.IsPrime := RingHom.ker_isPrime _
  obtain ⟨s,hind,hcard⟩ := OAI.PiExponent.FormalInterpolation.mvPolynomial_exists_coordinate_transcendence_basis P
  have hDim := OAI.PiExponent.FormalInterpolation.mvPolynomial_quotient_dimension_eq_fraction_field_trdeg_toNat P
  have hP : vanishingIdeal ℂ (imageClosure F) = P := by
    rw [imageClosure,vanishingIdeal_zClosure,image_vanishingIdeal_eq_kernel]
    rfl
  change ringKrullDim (S ⧸ vanishingIdeal ℂ (imageClosure F)) = ((r : ℕ∞) : WithBot ℕ∞) at hdim
  rw [hP] at hdim
  have htr : (Algebra.trdeg ℂ (FractionRing (S ⧸ P))).toNat = r := by
    exact_mod_cast hDim.symm.trans hdim
  have hsr : s.card = r := hcard.trans htr
  let f₀ : (S ⧸ P) →ₐ[ℂ] FractionRing (S ⧸ P) := IsScalarTower.toAlgHom ℂ (S ⧸ P) _
  have he (i : s) : f₀ (Ideal.Quotient.mk P (MvPolynomial.X i.1)) =
      algebraMap S (FractionRing (S ⧸ P)) (MvPolynomial.X i.1) := by
    dsimp only [f₀]
    rw [IsScalarTower.toAlgHom_apply,IsScalarTower.algebraMap_apply S (S ⧸ P) (FractionRing (S ⧸ P))]
    rfl
  have hquot : AlgebraicIndependent ℂ (fun i : s => Ideal.Quotient.mk P (MvPolynomial.X i.1)) := by
    apply AlgebraicIndependent.of_comp f₀
    have hef : (f₀ ∘ (fun i : s => Ideal.Quotient.mk P (MvPolynomial.X i.1))) =
        fun i : s => algebraMap S (FractionRing (S ⧸ P)) (MvPolynomial.X i.1) := funext he
    rw [hef]
    exact hind
  let f : (S ⧸ P) →ₐ[ℂ] R := Ideal.Quotient.liftₐ P (MvPolynomial.aeval F) (fun p hp => hp)
  have hfapp (p : S) : f (Ideal.Quotient.mk P p) = MvPolynomial.aeval F p := rfl
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero f.toRingHom).mpr
    intro x hx
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change MvPolynomial.aeval F p = 0
    change f (Ideal.Quotient.mk P p) = 0 at hx
    rw [hfapp] at hx
    exact hx
  have hindF : AlgebraicIndependent ℂ (fun i : s => F i.1) := by
    have hh := hquot.map' hf
    have hefun : (f ∘ (fun i : s => Ideal.Quotient.mk P (MvPolynomial.X i.1))) =
        fun i : s => F i.1 := by
      funext i
      change f (Ideal.Quotient.mk P (MvPolynomial.X i.1)) = F i.1
      rw [hfapp,MvPolynomial.aeval_X]
    rw [hefun] at hh
    exact hh
  let e : Fin r ≃ s := Fintype.equivOfCardEq (by simpa only [Fintype.card_fin,Fintype.card_coe] using hsr.symm)
  refine ⟨fun i => (e i).1,Subtype.val_injective.comp e.injective,?_⟩
  exact hindF.comp e e.injective

end APSCounting893.Main
end Component_14

section Component_15
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma direct_affine_section_certificate {n m r : ℕ} (F : PolynomialMap ℂ n (m+1))
    (hdim : RSCapacity.algDim (imageClosure F)=((r : ℕ∞) : WithBot ℕ∞)) :
    ∃ q : MvPolynomial (Fin n × Fin (r+1)) ℂ,
      q≠0 ∧ q.totalDegree ≤ r*inputDegree F ∧
      ∀ s : Fin n × Fin (r+1) → ℚ,
        MvPolynomial.eval (fun a => (s a : ℂ)) q≠0 →
        imageClosure (fun i => MvPolynomial.eval₂Hom MvPolynomial.C
          (parameterMap ((fun a j => s (a,j.castSucc)),(fun a => s (a,Fin.last r)))) (F i))=
          imageClosure F := by
  classical
  obtain ⟨g,hg,hInd⟩ := exists_independent_image_coordinates F hdim
  obtain ⟨j,hj,hJ⟩ := (jacobian_independence_criterion (F ∘ g)).mp hInd
  refine ⟨(directAffineCertificateMatrix (F ∘ g)).det,
    direct_affine_certificate_nonzero _ j hJ,?_,?_⟩
  · apply direct_affine_certificate_degree _ (inputDegree F) (le_max_left _ _)
    intro i
    exact (Finset.le_sup (f:=fun i => (F i).totalDegree)
      (Finset.mem_univ (g i))).trans (le_max_right _ _)
  · intro s hs
    exact direct_affine_section_criterion F hdim g s hs
end APSCounting893.Main
end Component_15

open APSCounting893.Main
theorem solution {n m r : ℕ}
    (F : PolynomialMap ℂ n (m+1))
    (hdim : RSCapacity.algDim (imageClosure F)=((r : ℕ∞) : WithBot ℕ∞)) :
    ∃ q : MvPolynomial (Fin n × Fin (r+1)) ℂ,
      q≠0 ∧ q.totalDegree ≤ r*inputDegree F ∧
      ∀ s : Fin n × Fin (r+1) → ℚ,
        MvPolynomial.eval (fun a => (s a : ℂ)) q≠0 →
        imageClosure (fun i => MvPolynomial.eval₂Hom MvPolynomial.C
          (parameterMap ((fun a j => s (a,j.castSucc)),(fun a => s (a,Fin.last r)))) (F i))=
          imageClosure F := by
  exact direct_affine_section_certificate F hdim
