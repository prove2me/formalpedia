-- Prove2me | solution 1 for APSCounting893.Main.rational_dimension_boundary
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T14:38:52.039687+00:00
-- url     : https://prove2.me/submissions/540cdc68-77a5-44d7-9466-bd6d83a9def8

import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
import Definitions.hex_46.hex_5a.Def_APSCounting893_Main_Geometry
import Definitions.hex_9d.hex_93.Def_APSCounting893_Main_SampledResultant
import Mathlib
import Theorems.hex_4a.hex_48.Thm_APSCounting893_Main_aps_dimension_boundary_cases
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
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

noncomputable def coefficientFunctional {K E σ : Type} [Field K] [Field E] [Algebra K E]
    (φ : E →ₗ[K] K) (p : MvPolynomial σ E) : MvPolynomial σ K :=
  AddMonoidAlgebra.map φ.toAddMonoidHom p

lemma coefficientFunctional_coeff {K E σ : Type} [Field K] [Field E] [Algebra K E]
    (φ : E →ₗ[K] K) (p : MvPolynomial σ E) (e : σ →₀ ℕ) :
    (coefficientFunctional φ p).coeff e = φ (p.coeff e) := rfl

lemma coefficientFunctional_degree_le {K E σ : Type} [Field K] [Field E] [Algebra K E]
    (φ : E →ₗ[K] K) (p : MvPolynomial σ E) :
    (coefficientFunctional φ p).totalDegree ≤ p.totalDegree := by
  classical
  rw [MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro e he
  apply MvPolynomial.le_totalDegree
  apply MvPolynomial.mem_support_iff.mpr
  intro h
  have hq := MvPolynomial.mem_support_iff.mp he
  rw [coefficientFunctional_coeff,h,map_zero] at hq
  exact hq rfl

lemma coefficientFunctional_sum_monomials {K E σ : Type} [Field K] [Field E] [Algebra K E]
    (φ : E →ₗ[K] K) (p : MvPolynomial σ E) :
    coefficientFunctional φ p = ∑ e ∈ p.support, MvPolynomial.monomial e (φ (p.coeff e)) := by
  classical
  apply MvPolynomial.ext
  intro e
  rw [coefficientFunctional_coeff,MvPolynomial.coeff_sum]
  by_cases he : e ∈ p.support
  · simp [MvPolynomial.coeff_monomial,he]
  · have hzero := MvPolynomial.notMem_support_iff.mp he
    simp [MvPolynomial.coeff_monomial,he,hzero]

lemma coefficientFunctional_eval {K E σ : Type} [Field K] [Field E] [Algebra K E]
    (φ : E →ₗ[K] K) (p : MvPolynomial σ E) (x : σ → K) :
    MvPolynomial.eval x (coefficientFunctional φ p) =
      φ (MvPolynomial.eval (fun j => algebraMap K E (x j)) p) := by
  classical
  rw [coefficientFunctional_sum_monomials]
  conv_rhs => rw [MvPolynomial.eval_eq]
  simp only [MvPolynomial.eval_sum,MvPolynomial.eval_monomial,map_sum]
  apply Finset.sum_congr rfl
  intro e he
  have hmul : p.coeff e * e.prod (fun j k => algebraMap K E (x j)^k) =
      (e.prod (fun j k => x j^k)) • p.coeff e := by
    rw [Algebra.smul_def,map_finsuppProd]
    simp only [map_pow]
    exact mul_comm _ _
  change φ (p.coeff e) * e.prod (fun j k => x j^k) =
    φ (p.coeff e * e.prod (fun j k => algebraMap K E (x j)^k))
  rw [hmul,map_smul,smul_eq_mul,mul_comm]

lemma exists_base_coefficient_certificate {K E σ : Type} [Field K] [Field E] [Algebra K E]
    (p : MvPolynomial σ E) (hp : p ≠ 0) :
    ∃ q : MvPolynomial σ K, q ≠ 0 ∧ q.totalDegree ≤ p.totalDegree ∧
      ∀ x : σ → K, MvPolynomial.eval x q ≠ 0 →
        MvPolynomial.eval (fun j => algebraMap K E (x j)) p ≠ 0 := by
  classical
  have hex : ∃ e, p.coeff e ≠ 0 := by
    by_contra hh
    push_neg at hh
    apply hp
    ext e
    exact hh e
  obtain ⟨e,he⟩ := hex
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one K he
  refine ⟨coefficientFunctional φ p,?_,coefficientFunctional_degree_le φ p,?_⟩
  · intro h
    have hh := congrArg (MvPolynomial.coeff e) h
    rw [coefficientFunctional_coeff,hφ,MvPolynomial.coeff_zero] at hh
    exact one_ne_zero hh
  · intro x hx hpx
    rw [coefficientFunctional_eval,hpx,map_zero] at hx
    exact hx rfl

lemma exists_base_point_eval_ne_zero {K E σ : Type} [Field K] [Infinite K] [Field E] [Algebra K E]
    (p : MvPolynomial σ E) (hp : p ≠ 0) :
    ∃ x : σ → K, MvPolynomial.eval (fun j => algebraMap K E (x j)) p ≠ 0 := by
  classical
  obtain ⟨q,hq,hdegree,hgood⟩ := exists_base_coefficient_certificate (K := K) p hp
  have hex : ∃ x : σ → K, MvPolynomial.eval x q ≠ 0 := by
    by_contra hh
    push Not at hh
    apply hq
    apply MvPolynomial.funext
    intro x
    simpa only [map_zero] using hh x
  obtain ⟨x,hx⟩ := hex
  exact ⟨x,hgood x hx⟩

end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
open MvPolynomial
lemma coefficientFunctional_add {K E σ : Type} [Field K] [Field E] [Algebra K E]
    (φ : E →ₗ[K] K) (p q : MvPolynomial σ E) :
    coefficientFunctional φ (p+q)=coefficientFunctional φ p+coefficientFunctional φ q := by
  ext d
  simp only [coefficientFunctional_coeff,coeff_add,map_add]
lemma coefficientFunctional_monomial {K E σ : Type} [Field K] [Field E] [Algebra K E]
    (φ : E →ₗ[K] K) (d : σ →₀ ℕ) (c : E) :
    coefficientFunctional φ (monomial d c)=monomial d (φ c) := by
  classical
  ext e
  simp only [coefficientFunctional_coeff,coeff_monomial]
  split_ifs <;> simp only [map_zero]
lemma coefficientFunctional_mul_map {K E σ : Type} [Field K] [Field E] [Algebra K E]
    (φ : E →ₗ[K] K) (p : MvPolynomial σ E) (q : MvPolynomial σ K) :
    coefficientFunctional φ (p*MvPolynomial.map (algebraMap K E) q)=
      coefficientFunctional φ p*q := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    simp only [add_mul,coefficientFunctional_add,h₁,h₂]
  | monomial d c =>
    induction q using MvPolynomial.induction_on' with
    | add q₁ q₂ h₁ h₂ =>
      simp only [map_add,mul_add,coefficientFunctional_add,h₁,h₂]
    | monomial e a =>
      simp only [MvPolynomial.map_monomial,monomial_mul,coefficientFunctional_monomial]
      congr 1
      have h := φ.map_smul a c
      simpa only [Algebra.smul_def,smul_eq_mul,mul_comm,Algebra.algebraMap_self,RingHom.id_apply] using h
lemma coefficientFunctional_C {K E σ : Type} [Field K] [Field E] [Algebra K E]
    (φ : E →ₗ[K] K) (c : E) :
    coefficientFunctional φ (MvPolynomial.C c : MvPolynomial σ E)=MvPolynomial.C (φ c) := by
  exact coefficientFunctional_monomial φ 0 c
lemma coefficientFunctional_substitution {K E σ τ : Type} [Field K] [Field E] [Algebra K E]
    (φ : E →ₗ[K] K) (F : σ → MvPolynomial τ K) (p : MvPolynomial σ E) :
    coefficientFunctional φ
      (MvPolynomial.eval₂Hom MvPolynomial.C (fun i => MvPolynomial.map (algebraMap K E) (F i)) p)=
      MvPolynomial.eval₂Hom MvPolynomial.C F (coefficientFunctional φ p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp only [eval₂Hom_C,coefficientFunctional_C]
  | add p q hp hq => simp only [map_add,coefficientFunctional_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,eval₂Hom_X',coefficientFunctional_mul_map,hp]
    rw [show p*X i=p*MvPolynomial.map (algebraMap K E) (X i) by rw [map_X],
      coefficientFunctional_mul_map,map_mul,eval₂Hom_X']
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma origin_image_closure_iff_relations {K : Type} [Field K] [Infinite K] {n m : ℕ}
    (F : PolynomialMap K n m) :
    (0 : Affine K m) ∈ imageClosure F ↔
      ∀ p : Polynomials K m, MvPolynomial.eval₂Hom MvPolynomial.C F p=0 →
        MvPolynomial.eval (0 : Affine K m) p=0 := by
  unfold imageClosure RSCapacity.zClosure
  rw [image_vanishingIdeal_eq_kernel]
  rfl

lemma polynomial_image_evaluate_base_change {K E : Type} [Field K] [Field E]
    (f : K →+* E) {n m : ℕ} (F : PolynomialMap K n m) (x : Affine K n) :
    evaluate (fun i => MvPolynomial.map f (F i)) (fun j => f (x j))=
      fun i => f (evaluate F x i) := by
  funext i
  simp only [evaluate,MvPolynomial.eval_map]
  exact (MvPolynomial.eval₂_comp f x (F i)).symm

lemma origin_image_closure_over_extension_iff_base_relations {K E : Type}
    [Field K] [Field E] [Infinite E] [Algebra K E] {n m : ℕ}
    (F : PolynomialMap K n m) :
    (0 : Affine E m) ∈ imageClosure (fun i => MvPolynomial.map (algebraMap K E) (F i)) ↔
      ∀ p : Polynomials K m, MvPolynomial.eval₂Hom MvPolynomial.C F p=0 →
        MvPolynomial.eval (0 : Affine K m) p=0 := by
  classical
  let f := algebraMap K E
  let G : PolynomialMap E n m := fun i => MvPolynomial.map f (F i)
  rw [origin_image_closure_iff_relations]
  constructor
  · intro h p hp
    have hMapped : MvPolynomial.eval₂Hom MvPolynomial.C G (MvPolynomial.map f p)=0 := by
      have he := MvPolynomial.map_eval₂ f F p
      change MvPolynomial.map f (MvPolynomial.eval₂Hom MvPolynomial.C F p)=
        MvPolynomial.eval₂Hom MvPolynomial.C G (MvPolynomial.map f p) at he
      rw [←he,hp,map_zero]
    have hz := h (MvPolynomial.map f p) hMapped
    apply f.injective
    have he := MvPolynomial.eval₂_comp f (0 : Affine K m) p
    have hfZero : f ∘ (0 : Affine K m)=(0 : Affine E m) := by
      funext j
      exact map_zero f
    rw [hfZero] at he
    rw [MvPolynomial.eval_map,←he] at hz
    simpa only [map_zero] using hz
  · intro h p hp
    by_contra hz
    obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one K hz
    let q : Polynomials K m := coefficientFunctional φ p
    have hSub : MvPolynomial.eval₂Hom MvPolynomial.C F q=0 := by
      have he := coefficientFunctional_substitution φ F p
      rw [hp] at he
      rw [←he]
      ext d
      simp only [coefficientFunctional_coeff,coeff_zero,map_zero]
    have hq := h q hSub
    have hZero : (fun j : Fin m => algebraMap K E ((0 : Affine K m) j))=(0 : Affine E m) := by
      funext j
      exact map_zero _
    rw [show q=coefficientFunctional φ p from rfl,coefficientFunctional_eval,hZero,hφ] at hq
    exact one_ne_zero hq

lemma origin_image_closure_base_extension {K E : Type} [Field K] [Infinite K]
    [Field E] [Infinite E] [Algebra K E] {n m : ℕ} (F : PolynomialMap K n m) :
    (0 : Affine E m) ∈ imageClosure (fun i => MvPolynomial.map (algebraMap K E) (F i)) ↔
      (0 : Affine K m) ∈ imageClosure F :=
  (origin_image_closure_over_extension_iff_base_relations F).trans
    (origin_image_closure_iff_relations F).symm
end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
namespace APSCounting893.Main
lemma rational_polynomial_aps_iff_complex {n m : ℕ}
    (F : Fin m → MvPolynomial (Fin n) ℚ) :
    PolynomialAPS CoefficientPresentation.rational F ↔
      hasAPS (fun i => MvPolynomial.map (algebraMap ℚ ℂ) (F i)) := by
  have hAlg := origin_image_closure_base_extension (E:=AlgebraicClosure ℚ) F
  have hComplex := origin_image_closure_base_extension (E:=ℂ) F
  have hModel : PolynomialAPS CoefficientPresentation.rational F ↔
      (0 : Affine (AlgebraicClosure ℚ) m) ∈ imageClosure
        (fun i => MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ)) (F i)) := by
    change (0 : Affine (AlgebraicClosure ℚ) m) ∈ RSCapacity.zClosure
      (Set.range (fun x i => MvPolynomial.eval₂ (algebraMap ℚ (AlgebraicClosure ℚ)) x (F i))) ↔
      (0 : Affine (AlgebraicClosure ℚ) m) ∈ imageClosure _
    have he : evaluate (fun i => MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ)) (F i))=
        (fun x i => MvPolynomial.eval₂ (algebraMap ℚ (AlgebraicClosure ℚ)) x (F i)) := by
      funext x i
      exact MvPolynomial.eval_map _ _ _
    rw [imageClosure,he]
  exact hModel.trans (hAlg.trans hComplex.symm)
end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma empty_output_hasAPS {n : ℕ} (F : PolynomialMap ℂ n 0) : hasAPS F := by
  apply MvPolynomial.zeroLocus_vanishingIdeal_le (Set.range (evaluate F))
  refine ⟨0,?_⟩
  exact Subsingleton.elim _ _
lemma full_dimension_hasAPS_general {n m : ℕ} (F : PolynomialMap ℂ n m)
    (h : RSCapacity.algDim (imageClosure F)=((m : ℕ∞) : WithBot ℕ∞)) : hasAPS F := by
  cases m with
  | zero => exact empty_output_hasAPS F
  | succ m => exact (aps_dimension_boundary_cases F).2 h
lemma zero_dimension_hasAPS_general {n m : ℕ} (F : PolynomialMap ℂ n m)
    (h : RSCapacity.algDim (imageClosure F)=0) :
    hasAPS F ↔ ∀ i,MvPolynomial.eval (0 : Affine ℂ n) (F i)=0 := by
  cases m with
  | zero =>
    constructor
    · intro _ i;exact Fin.elim0 i
    · intro _;exact empty_output_hasAPS F
  | succ m => exact (aps_dimension_boundary_cases F).1 h
lemma rational_origin_evaluation_zero {n : ℕ} (p : MvPolynomial (Fin n) ℚ) :
    MvPolynomial.eval (0 : Affine ℂ n) (MvPolynomial.map (algebraMap ℚ ℂ) p)=0 ↔
      p.coeff 0=0 := by
  rw [MvPolynomial.eval_map,MvPolynomial.eval₂_zero_apply]
  change algebraMap ℚ ℂ (p.coeff 0)=0 ↔ p.coeff 0=0
  exact (map_eq_zero_iff (algebraMap ℚ ℂ) (FaithfulSMul.algebraMap_injective ℚ ℂ))
lemma rational_dimension_boundary_proof {n : ℕ} (C : ArithmeticCircuit n) :
    (RSCapacity.algDim (imageClosure (rationalComplexPolynomials C))=0 →
      (PolynomialAPS .rational (circuitPolynomials .rational C) ↔
        ∀ o,(circuitPolynomials .rational C o).coeff 0=0)) ∧
    (RSCapacity.algDim (imageClosure (rationalComplexPolynomials C))=
      ((C.outputs.length : ℕ∞) : WithBot ℕ∞) →
      PolynomialAPS .rational (circuitPolynomials .rational C)) := by
  have hBridge := rational_polynomial_aps_iff_complex (circuitPolynomials .rational C)
  constructor
  · intro hDim
    apply hBridge.trans
    change hasAPS (rationalComplexPolynomials C) ↔ _
    apply (zero_dimension_hasAPS_general (rationalComplexPolynomials C) hDim).trans
    exact forall_congr' (fun o => rational_origin_evaluation_zero _)
  · intro hDim
    exact hBridge.mpr (full_dimension_hasAPS_general _ hDim)
end APSCounting893.Main
end Component_5

open APSCounting893.Main
theorem solution {n : ℕ} (C : ArithmeticCircuit n) :
    (RSCapacity.algDim (imageClosure (rationalComplexPolynomials C))=0 →
      (PolynomialAPS .rational (circuitPolynomials .rational C) ↔
        ∀ o,(circuitPolynomials .rational C o).coeff 0=0)) ∧
    (RSCapacity.algDim (imageClosure (rationalComplexPolynomials C))=
      ((C.outputs.length : ℕ∞) : WithBot ℕ∞) →
      PolynomialAPS .rational (circuitPolynomials .rational C)) := by
  exact APSCounting893.Main.rational_dimension_boundary_proof C
