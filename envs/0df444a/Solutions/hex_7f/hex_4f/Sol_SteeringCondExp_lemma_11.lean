-- Prove2me | solution 1 for SteeringCondExp.lemma_11
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:26:22.757332+00:00
-- url     : https://prove2.me/submissions/2565e015-d557-4b27-8788-452ee3d5e6d8

import Mathlib
import Definitions.hex_c2.hex_02.Def_SteeringCondExp_Operators

open scoped InnerProductSpace ComplexOrder

open SteeringCondExp
namespace L11Aux

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A closed span is invariant under a continuous linear map that maps the generators into it. -/
theorem closure_span_invariant (G : Set H) (y : H →L[ℂ] H)
    (hG : ∀ g ∈ G, y g ∈ (Submodule.span ℂ G).topologicalClosure) :
    ∀ k ∈ (Submodule.span ℂ G).topologicalClosure, y k ∈ (Submodule.span ℂ G).topologicalClosure := by
  have : (Submodule.span ℂ G).topologicalClosure ≤
      ((Submodule.span ℂ G).topologicalClosure).comap (y : H →ₗ[ℂ] H) := by
    apply Submodule.topologicalClosure_minimal
    · rw [Submodule.span_le]
      intro g hg
      exact hG g hg
    · exact (Submodule.isClosed_topologicalClosure _).preimage y.continuous
  exact fun k hk => this hk

/-- A closed span is contained in a closed submodule containing the generators. -/
theorem closure_span_le (G : Set H) (T : Submodule ℂ H) (hT : IsClosed (T : Set H))
    (hG : G ⊆ T) : (Submodule.span ℂ G).topologicalClosure ≤ T :=
  Submodule.topologicalClosure_minimal _ ((Submodule.span_le).mpr hG) hT

/-- The projection onto a closed subspace invariant under the commutant lies in the algebra. -/
theorem starProjection_mem (S : VonNeumannAlgebra H) (K : Submodule ℂ H)
    [K.HasOrthogonalProjection]
    (hK : ∀ y ∈ S.commutant, ∀ k ∈ K, y k ∈ K) : K.starProjection ∈ S := by
  rw [VonNeumannAlgebra.IsStarProjection.mem_iff isStarProjection_starProjection S]
  intro y hy
  rw [Submodule.range_starProjection, Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
  exact hK y hy

/-- The projection onto a closed subspace invariant under the algebra lies in the commutant. -/
theorem starProjection_mem_commutant (S : VonNeumannAlgebra H) (K : Submodule ℂ H)
    [K.HasOrthogonalProjection]
    (hK : ∀ y ∈ S, ∀ k ∈ K, y k ∈ K) : K.starProjection ∈ S.commutant := by
  apply starProjection_mem
  rw [VonNeumannAlgebra.commutant_commutant]
  exact hK

end L11Aux

open L11Aux in
/-- Lemma 11 (arXiv:2608.10783v1, p. 15): let `N ⊂ M` be von Neumann algebras and `q ∈ N`,
`p ∈ M` projections with `p ≤ q`, such that `a ↦ pap` is injective and multiplicative on `qNq`.
Then `p = qe` for some projection `e ∈ N′ ∩ M`; moreover, if `q` has central cover `1` in `N`,
then (for this `e`) the central cover of `p` in `eN` is `e` and the central cover of `e` in `N`
is `1`. -/
theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (N M : VonNeumannAlgebra H) (hNM : N ≤ M) (q p : H →L[ℂ] H) (hqN : q ∈ N)
    (hq : IsStarProjection q) (hpM : p ∈ M) (hp : IsStarProjection p) (hpq : q * p = p)
    (hmul : ∀ a ∈ cornerSet q N, ∀ b ∈ cornerSet q N, p * (a * b) * p = (p * a * p) * (p * b * p))
    (hinj : ∀ a ∈ cornerSet q N, ∀ b ∈ cornerSet q N, p * a * p = p * b * p → a = b) :
    ∃ e : H →L[ℂ] H, e ∈ N.commutant ∧ e ∈ M ∧ IsStarProjection e ∧ p = q * e ∧
      (IsCentralCover (N : Set (H →L[ℂ] H)) q 1 →
        IsCentralCover (leftCut e N) p e ∧ IsCentralCover (N : Set (H →L[ℂ] H)) e 1) := by
  -- basic facts about the projections
  have hq2 : q * q = q := hq.isIdempotentElem.eq
  have hqs : star q = q := hq.isSelfAdjoint.star_eq
  have hp2 : p * p = p := hp.isIdempotentElem.eq
  have hps : star p = p := hp.isSelfAdjoint.star_eq
  have hpq' : p * q = p := by
    have := congrArg star hpq
    rwa [star_mul, hqs, hps] at this
  have hcorner : ∀ x ∈ N, q * x * q ∈ cornerSet q N := fun x hx => ⟨x, hx, rfl⟩
  have hcorner_star : ∀ a ∈ cornerSet q N, star a ∈ cornerSet q N := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨star x, star_mem hx, ?_⟩
    simp only [star_mul, hqs, mul_assoc]
  -- step 1: `p` commutes with the corner `qNq`
  have h1p : (1 - p) * (1 - p) = 1 - p := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, hp2, sub_self, sub_zero]
  have hkey : ∀ a ∈ cornerSet q N, (1 - p) * star a * p = 0 := by
    intro a ha
    have hsa := hcorner_star a ha
    have hm := hmul a ha (star a) hsa
    rw [← CStarRing.star_mul_self_eq_zero_iff]
    have e1 : star ((1 - p) * star a * p) = p * a * (1 - p) := by
      simp only [star_mul, star_sub, star_one, hps, star_star, mul_assoc]
    rw [e1]
    calc p * a * (1 - p) * ((1 - p) * star a * p)
        = p * a * ((1 - p) * (1 - p)) * star a * p := by noncomm_ring
      _ = p * a * (1 - p) * star a * p := by rw [h1p]
      _ = p * (a * star a) * p - p * a * (p * p) * star a * p := by rw [hp2]; noncomm_ring
      _ = p * (a * star a) * p - (p * a * p) * (p * star a * p) := by noncomm_ring
      _ = 0 := by rw [hm, sub_self]
  have hcomm : ∀ a ∈ cornerSet q N, a * p = p * a := by
    intro a ha
    have h1 := hkey a ha
    have h2 := hkey (star a) (hcorner_star a ha)
    rw [star_star] at h2
    have e1 : star a * p = p * star a * p := by
      have : star a * p - p * star a * p = 0 := by rw [← h1]; noncomm_ring
      exact sub_eq_zero.mp this
    have e2 : a * p = p * a * p := by
      have : a * p - p * a * p = 0 := by rw [← h2]; noncomm_ring
      exact sub_eq_zero.mp this
    have e3 : p * a = p * a * p := by
      have := congrArg star e1
      simpa only [star_mul, star_star, hps, mul_assoc] using this
    rw [e2, ← e3]
  -- step 2: the projection `e` onto `[N p H]`
  set G : Set H := {v | ∃ n ∈ N, ∃ w : H, v = n (p w)} with hGdef
  set K : Submodule ℂ H := (Submodule.span ℂ G).topologicalClosure with hKdef
  have : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hGK : ∀ g ∈ G, g ∈ K := fun g hg => Submodule.le_topologicalClosure _ (Submodule.subset_span hg)
  have hpK : ∀ w, p w ∈ K := fun w => hGK _ ⟨1, one_mem _, w, rfl⟩
  have hKN : ∀ n ∈ N, ∀ k ∈ K, n k ∈ K := by
    intro n hn
    apply closure_span_invariant
    rintro _ ⟨n', hn', w, rfl⟩
    exact hGK _ ⟨n * n', mul_mem hn hn', w, rfl⟩
  have hKM : ∀ y ∈ M.commutant, ∀ k ∈ K, y k ∈ K := by
    intro y hy
    apply closure_span_invariant
    rintro _ ⟨n', hn', w, rfl⟩
    have hyn : n' * y = y * n' := VonNeumannAlgebra.mem_commutant_iff.mp hy n' (hNM hn')
    have hyp : p * y = y * p := VonNeumannAlgebra.mem_commutant_iff.mp hy p hpM
    refine hGK _ ⟨n', hn', y w, ?_⟩
    show (y * n' * p) w = (n' * p * y) w
    rw [← hyn, mul_assoc, ← hyp, ← mul_assoc]
  set e : H →L[ℂ] H := K.starProjection with hedef
  have heN : e ∈ N.commutant := starProjection_mem_commutant N K hKN
  have heM : e ∈ M := starProjection_mem M K hKM
  have he : IsStarProjection e := isStarProjection_starProjection
  have he2 : e * e = e := he.isIdempotentElem.eq
  have hes : star e = e := he.isSelfAdjoint.star_eq
  have hep : e * p = p := by
    ext w
    exact Submodule.starProjection_eq_self_iff.mpr (hpK w)
  have hpe : p * e = p := by
    have := congrArg star hep
    rwa [star_mul, hes, hps] at this
  have hqK : ∀ k ∈ K, p (q k) = q k := by
    have hT : IsClosed ((LinearMap.ker ((p * q - q : H →L[ℂ] H) : H →ₗ[ℂ] H)) : Set H) :=
      ContinuousLinearMap.isClosed_ker _
    have hle := closure_span_le G _ hT (by
      rintro _ ⟨n, hn, w, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
        ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply, sub_eq_zero]
      have hc := hcomm (q * n * q) (hcorner n hn)
      have hqpw : q (p w) = p w := by rw [← ContinuousLinearMap.mul_apply, hpq]
      have : q (n (p w)) = (q * n * q * p) w := by
        calc q (n (p w)) = q (n (q (p w))) := by rw [hqpw]
          _ = (q * n * q * p) w := rfl
      rw [this, hc]
      show (p * (p * (q * n * q))) w = (p * (q * n * q)) w
      rw [← mul_assoc, hp2])
    intro k hk
    have := hle hk
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.mul_apply, sub_eq_zero] at this
    exact this
  have hpqe : p = q * e := by
    ext v
    show p v = q (e v)
    have hk : e v ∈ K := K.starProjection_apply_mem v
    rw [← hqK _ hk]
    show p v = (p * q * e) v
    rw [hpq', hpe]
  refine ⟨e, heN, heM, he, hpqe, fun hq1 => ?_⟩
  -- step 3: central covers
  have hq1min := hq1.2.2.2.2
  -- a central projection `f` of `N` with `f p = p` is `1`
  have hkill : ∀ f ∈ N, (∀ y ∈ N, f * y = y * f) → IsStarProjection f → f * p = p → f = 1 := by
    intro f hf hcent hproj hfp
    have hfq : f * q = q * f := hcent q hqN
    have h0 : p * (q * (1 - f) * q) * p = p * (q * 0 * q) * p := by
      have : p * (q * (1 - f) * q) * p = (p * q) * (1 - f) * (q * p) := by noncomm_ring
      rw [this, hpq', hpq, mul_sub, mul_one, sub_mul, mul_assoc p f p, hfp, hp2, sub_self]
      simp
    have h1 := hinj _ (hcorner (1 - f) (sub_mem (one_mem _) hf)) _ (hcorner 0 (zero_mem _)) h0
    have h2 : q * (1 - f) * q = (1 - f) * q := by
      rw [mul_sub, mul_one, ← hfq, sub_mul, hq2, mul_assoc, hq2]
      noncomm_ring
    rw [h2, mul_zero, zero_mul, sub_mul, one_mul, sub_eq_zero] at h1
    have := hq1min f hf hcent hproj h1.symm
    simpa using this
  -- the central cover of `e` in `N` is `1`
  have hcov2 : IsCentralCover (N : Set (H →L[ℂ] H)) e 1 := by
    refine ⟨one_mem _, fun y _ => by simp, IsStarProjection.one _, one_mul e,
      fun f hf hcent hproj hfe => ?_⟩
    have hfp : f * p = p := by
      rw [hpqe, ← mul_assoc, hcent q hqN, mul_assoc, hfe]
    rw [hkill f hf hcent hproj hfp, one_mul]
  -- injectivity of the cut-down `n ↦ e n` on `N`
  have hinj_e : ∀ n ∈ N, e * n = 0 → n = 0 := by
    set G' : Set H := {v | ∃ a' ∈ N.commutant, ∃ w : H, v = a' (e w)} with hG'def
    set Z : Submodule ℂ H := (Submodule.span ℂ G').topologicalClosure with hZdef
    have : CompleteSpace Z := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    have hGZ : ∀ g ∈ G', g ∈ Z := fun g hg =>
      Submodule.le_topologicalClosure _ (Submodule.subset_span hg)
    have hZN' : ∀ y ∈ N.commutant, ∀ k ∈ Z, y k ∈ Z := by
      intro y hy
      apply closure_span_invariant
      rintro _ ⟨a', ha', w, rfl⟩
      exact hGZ _ ⟨y * a', mul_mem hy ha', w, rfl⟩
    have hZN : ∀ y ∈ N, ∀ k ∈ Z, y k ∈ Z := by
      intro y hy
      apply closure_span_invariant
      rintro _ ⟨a', ha', w, rfl⟩
      have h1 : y * a' = a' * y := VonNeumannAlgebra.mem_commutant_iff.mp ha' y hy
      have h2 : y * e = e * y := VonNeumannAlgebra.mem_commutant_iff.mp heN y hy
      refine hGZ _ ⟨a', ha', y w, ?_⟩
      show (y * a' * e) w = (a' * e * y) w
      rw [h1, mul_assoc, h2, ← mul_assoc]
    have hzN : Z.starProjection ∈ N := starProjection_mem N Z hZN'
    have hzN' : Z.starProjection ∈ N.commutant := starProjection_mem_commutant N Z hZN
    have hze : Z.starProjection * e = e := by
      ext w
      exact Submodule.starProjection_eq_self_iff.mpr (hGZ _ ⟨1, one_mem _, w, rfl⟩)
    have hz1 : Z.starProjection = 1 := by
      have := hcov2.2.2.2.2 _ hzN
        (fun y hy => (VonNeumannAlgebra.mem_commutant_iff.mp hzN' y hy).symm)
        isStarProjection_starProjection hze
      simpa using this
    intro n hn hen
    have hker : Z ≤ LinearMap.ker (n : H →ₗ[ℂ] H) := by
      apply closure_span_le G' _ (ContinuousLinearMap.isClosed_ker _)
      rintro _ ⟨a', ha', w, rfl⟩
      have h1 : n * a' = a' * n := VonNeumannAlgebra.mem_commutant_iff.mp ha' n hn
      have h2 : n * e = e * n := VonNeumannAlgebra.mem_commutant_iff.mp heN n hn
      simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      show (n * a' * e) w = 0
      rw [h1, mul_assoc, h2, hen, mul_zero]
      rfl
    ext v
    have hv : v ∈ Z := by
      rw [← Submodule.starProjection_eq_self_iff, hz1]
      rfl
    have := hker hv
    simpa using this
  refine ⟨⟨⟨1, one_mem _, mul_one e⟩, ?_, he, hep, ?_⟩, hcov2⟩
  · rintro _ ⟨n, hn, rfl⟩
    have h2 : n * e = e * n := VonNeumannAlgebra.mem_commutant_iff.mp heN n hn
    rw [← mul_assoc, he2, mul_assoc, h2, ← mul_assoc, he2]
  · rintro _ ⟨n₀, hn₀, rfl⟩ hcent hproj hfp
    beta_reduce at hcent hproj hfp ⊢
    have hcomm_e : ∀ m ∈ N, m * e = e * m := fun m hm =>
      VonNeumannAlgebra.mem_commutant_iff.mp heN m hm
    -- `n₀` is central in `N`
    have hcent0 : ∀ m ∈ N, n₀ * m = m * n₀ := by
      intro m hm
      have h := hcent (e * m) ⟨m, hm, rfl⟩
      have h' : e * (n₀ * m - m * n₀) = 0 := by
        have e1 : e * n₀ * (e * m) = e * (n₀ * m) := by
          rw [mul_assoc, ← mul_assoc n₀, hcomm_e n₀ hn₀, mul_assoc, ← mul_assoc, he2]
        have e2 : e * m * (e * n₀) = e * (m * n₀) := by
          rw [mul_assoc, ← mul_assoc m, hcomm_e m hm, mul_assoc, ← mul_assoc, he2]
        rw [e1, e2] at h
        rw [mul_sub, h, sub_self]
      exact sub_eq_zero.mp (hinj_e _ (sub_mem (mul_mem hn₀ hm) (mul_mem hm hn₀)) h')
    -- `n₀` is a projection
    have hsa0 : star n₀ = n₀ := by
      have h := hproj.isSelfAdjoint.star_eq
      rw [star_mul, hes, hcomm_e _ (star_mem hn₀)] at h
      have h' : e * (star n₀ - n₀) = 0 := by rw [mul_sub, h, sub_self]
      exact sub_eq_zero.mp (hinj_e _ (sub_mem (star_mem hn₀) hn₀) h')
    have hid0 : n₀ * n₀ = n₀ := by
      have h := hproj.isIdempotentElem.eq
      have e1 : e * n₀ * (e * n₀) = e * (n₀ * n₀) := by
        rw [mul_assoc, ← mul_assoc n₀, hcomm_e n₀ hn₀, mul_assoc, ← mul_assoc, he2]
      rw [e1] at h
      have h' : e * (n₀ * n₀ - n₀) = 0 := by rw [mul_sub, h, sub_self]
      exact sub_eq_zero.mp (hinj_e _ (sub_mem (mul_mem hn₀ hn₀) hn₀) h')
    have hproj0 : IsStarProjection n₀ := ⟨hid0, hsa0⟩
    have hp0 : n₀ * p = p := by
      calc n₀ * p = n₀ * (e * p) := by rw [hep]
        _ = e * n₀ * p := by rw [← mul_assoc, hcomm_e n₀ hn₀]
        _ = p := hfp
    have h1 := hkill n₀ hn₀ hcent0 hproj0 hp0
    rw [h1, mul_one, he2]

