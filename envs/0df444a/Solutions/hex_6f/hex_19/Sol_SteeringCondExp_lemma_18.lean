-- Prove2me | solution 1 for SteeringCondExp.lemma_18
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:39:02.821431+00:00
-- url     : https://prove2.me/submissions/0ddb2c38-d686-4b23-9d01-2a9c635512b2

import Mathlib
import Definitions.hex_c2.hex_02.Def_SteeringCondExp_Operators

open scoped InnerProductSpace ComplexOrder

open SteeringCondExp
namespace L18Aux

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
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

omit [CompleteSpace H] in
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

/-- `⟪u, a v⟫ = ⟪a⋆ u, v⟫`. -/
theorem inner_star_left (a : H →L[ℂ] H) (u v : H) : ⟪star a u, v⟫_ℂ = ⟪u, a v⟫_ℂ := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

/-- the null span is invariant under the commutant -/
theorem nullSpan_invariant (S : VonNeumannAlgebra H) (null : (H →L[ℂ] H) → Prop)
    (z : H →L[ℂ] H) (hz : z ∈ S.commutant) :
    ∀ m ∈ nullSpan (S : Set (H →L[ℂ] H)) null, z m ∈ nullSpan (S : Set (H →L[ℂ] H)) null := by
  have : nullSpan (S : Set (H →L[ℂ] H)) null ≤
      (nullSpan (S : Set (H →L[ℂ] H)) null).comap (z : H →ₗ[ℂ] H) := by
    unfold nullSpan
    apply iSup₂_le
    intro q hq
    rintro _ ⟨u, rfl⟩
    have hzq : q * z = z * q := VonNeumannAlgebra.mem_commutant_iff.mp hz q hq.1
    simp only [Submodule.mem_comap, ContinuousLinearMap.coe_coe]
    have : z (q u) = q (z u) := by
      show (z * q) u = (q * z) u
      rw [hzq]
    rw [this]
    exact (le_iSup₂ (f := fun (q : H →L[ℂ] H) (_ : q ∈ (S : Set (H →L[ℂ] H)) ∧ IsStarProjection q ∧ null q) =>
      LinearMap.range (q : H →ₗ[ℂ] H)) q hq) ⟨z u, rfl⟩
  exact fun m hm => this hm

/-- the support projection of a functional lies in the algebra -/
theorem supp_mem (S : VonNeumannAlgebra H) (φ : (H →L[ℂ] H) → ℂ) :
    supp (S : Set (H →L[ℂ] H)) φ ∈ S := by
  unfold supp suppSubspace
  apply starProjection_mem
  intro y hy k hk
  rw [Submodule.mem_orthogonal] at hk ⊢
  intro m hm
  rw [← inner_star_left]
  exact hk _ (nullSpan_invariant S _ (star y) (star_mem hy) m hm)

/-- the vectors of a normal representation of `φ` lie in the range of `supp φ` -/
theorem supp_vec (S : VonNeumannAlgebra H) (φ : (H →L[ℂ] H) → ℂ) (η : ℕ → H)
    (hη : ∀ a ∈ (S : Set (H →L[ℂ] H)), HasSum (fun n => ⟪η n, a (η n)⟫_ℂ) (φ a)) (n : ℕ) :
    supp (S : Set (H →L[ℂ] H)) φ (η n) = η n := by
  unfold supp
  rw [Submodule.starProjection_eq_self_iff]
  unfold suppSubspace
  rw [Submodule.mem_orthogonal]
  intro m hm
  have hle : nullSpan (S : Set (H →L[ℂ] H)) (fun q => φ q = 0) ≤
      LinearMap.ker ((innerSL ℂ (η n)) : H →ₗ[ℂ] ℂ) := by
    unfold nullSpan
    apply iSup₂_le
    rintro q ⟨hqS, hqP, hq0⟩
    rintro _ ⟨u, rfl⟩
    -- `q η_k = 0` for all `k`
    have hqs : star q = q := hqP.isSelfAdjoint.star_eq
    have hqq : q * q = q := hqP.isIdempotentElem.eq
    have hsum := hη q hqS
    rw [hq0] at hsum
    have hterm : ∀ k, ⟪η k, q (η k)⟫_ℂ = ((‖q (η k)‖ ^ 2 : ℝ) : ℂ) := by
      intro k
      calc ⟪η k, q (η k)⟫_ℂ = ⟪η k, q (q (η k))⟫_ℂ := by
            rw [← ContinuousLinearMap.mul_apply, hqq]
        _ = ⟪q (η k), q (η k)⟫_ℂ := by rw [← inner_star_left, hqs]
        _ = ((‖q (η k)‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
    simp only [hterm] at hsum
    have hsumR : HasSum (fun k => ‖q (η k)‖ ^ 2) 0 := by
      have := (Complex.hasSum_iff _ _).mp hsum
      simpa only [Complex.ofReal_re, Complex.zero_re] using this.1
    have hn0 : ‖q (η n)‖ ^ 2 = 0 := by
      apply le_antisymm
      · exact le_hasSum hsumR n (fun j _ => sq_nonneg _)
      · exact sq_nonneg _
    have hqn : q (η n) = 0 := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hn0
      exact norm_eq_zero.mp this
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply]
    rw [← inner_star_left, hqs, hqn, inner_zero_left]
  have := hle hm
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply] at this
  rw [← inner_conj_symm, this, map_zero]

section Factor

variable (A : VonNeumannAlgebra H) (hA : IsFactor A) (p : H →L[ℂ] H)
  (hpA : p ∈ A.commutant) (hp : IsStarProjection p) (hp0 : p ≠ 0)

include hA hpA hp0 in
/-- For a factor `A` and a nonzero projection `p ∈ A'`, the subspace `[A' p H]` is all of `H`. -/
theorem factor_dense :
    (Submodule.span ℂ {v | ∃ a' ∈ A.commutant, ∃ w : H, v = a' (p w)}).topologicalClosure = ⊤ := by
  set G : Set H := {v | ∃ a' ∈ A.commutant, ∃ w : H, v = a' (p w)} with hGdef
  set Z := (Submodule.span ℂ G).topologicalClosure with hZdef
  have : CompleteSpace Z := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hGZ : ∀ g ∈ G, g ∈ Z := fun g hg =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span hg)
  have hzA : Z.starProjection ∈ A := starProjection_mem A Z (by
    intro y hy
    apply closure_span_invariant
    rintro _ ⟨a', ha', w, rfl⟩
    exact hGZ _ ⟨y * a', mul_mem hy ha', w, rfl⟩)
  have hzA' : Z.starProjection ∈ A.commutant := starProjection_mem_commutant A Z (by
    intro y hy
    apply closure_span_invariant
    rintro _ ⟨a', ha', w, rfl⟩
    have h1 : y * a' = a' * y := VonNeumannAlgebra.mem_commutant_iff.mp ha' y hy
    have h2 : y * p = p * y := VonNeumannAlgebra.mem_commutant_iff.mp hpA y hy
    refine hGZ _ ⟨a', ha', y w, ?_⟩
    show (y * a' * p) w = (a' * p * y) w
    rw [h1, mul_assoc, h2, ← mul_assoc])
  obtain ⟨c, hc⟩ := hA _ hzA hzA'
  have hzp : Z.starProjection * p = p := by
    ext w
    exact Submodule.starProjection_eq_self_iff.mpr (hGZ _ ⟨1, one_mem _, w, rfl⟩)
  rw [hc, smul_mul_assoc, one_mul] at hzp
  have hc1 : c = 1 := by
    by_contra hne
    apply hp0
    have : (c - 1) • p = 0 := by rw [sub_smul, hzp, one_smul, sub_self]
    exact (smul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)
  rw [hc1, one_smul] at hc
  rw [eq_top_iff]
  intro v _
  rw [← Submodule.starProjection_eq_self_iff, hc]
  rfl

include hA hpA hp0 in
/-- For a factor `A` and a nonzero projection `p ∈ A'`, the cut-down `a ↦ a p` is injective. -/
theorem factor_inj : ∀ a ∈ A, a * p = 0 → a = 0 := by
  intro a ha hap
  have hdense := factor_dense A hA p hpA hp0
  have hker : (Submodule.span ℂ {v | ∃ a' ∈ A.commutant, ∃ w : H, v = a' (p w)}).topologicalClosure
      ≤ LinearMap.ker (a : H →ₗ[ℂ] H) := by
    apply closure_span_le _ _ (ContinuousLinearMap.isClosed_ker _)
    rintro _ ⟨a', ha', w, rfl⟩
    have h1 : a * a' = a' * a := VonNeumannAlgebra.mem_commutant_iff.mp ha' a ha
    simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    show (a * a' * p) w = 0
    rw [h1, mul_assoc, hap, mul_zero]
    rfl
  rw [hdense] at hker
  ext v
  have := hker (Submodule.mem_top (x := v))
  simpa using this

include hA hpA hp hp0 in
/-- For a factor `A` and a nonzero projection `p ∈ A'`, the cut-down reflects positivity. -/
theorem factor_pos : ∀ a ∈ A, 0 ≤ a * p → 0 ≤ a := by
  intro a ha hpos
  have hinj := factor_inj A hA p hpA hp0
  have hps : star p = p := hp.isSelfAdjoint.star_eq
  have hp2 : p * p = p := hp.isIdempotentElem.eq
  have hcomm : ∀ b ∈ A, b * p = p * b := fun b hb =>
    VonNeumannAlgebra.mem_commutant_iff.mp hpA b hb
  have hsa : IsSelfAdjoint a := by
    have h1 := (IsSelfAdjoint.of_nonneg hpos).star_eq
    rw [star_mul, hps, ← hcomm _ (star_mem ha)] at h1
    have h2 : (star a - a) * p = 0 := by rw [sub_mul, h1, sub_self]
    exact sub_eq_zero.mp (hinj _ (sub_mem (star_mem ha) ha) h2)
  have hnegA : a⁻ ∈ A := by
    rw [← VonNeumannAlgebra.commutant_commutant A, VonNeumannAlgebra.mem_commutant_iff]
    intro g hg
    have hag : Commute a g := VonNeumannAlgebra.mem_commutant_iff.mp hg a ha
    have := hag.cfcₙ_real (·⁻ : ℝ → ℝ)
    rw [← CFC.negPart_def] at this
    exact this.symm.eq
  have hnp : a⁻ * p = p * a⁻ := hcomm _ hnegA
  have hap : a * p = p * a := hcomm _ ha
  set n := a⁻ with hndef
  set d := n * p with hddef
  have e1 : d * (a * p) * d = (n * a * n) * p := by
    calc n * p * (a * p) * (n * p) = n * (p * a) * (p * n) * p := by noncomm_ring
      _ = n * (a * p) * (n * p) * p := by rw [← hap, ← hnp]
      _ = n * a * (p * n) * (p * p) := by noncomm_ring
      _ = n * a * (n * p) * p := by rw [← hnp, hp2]
      _ = n * a * n * (p * p) := by noncomm_ring
      _ = n * a * n * p := by rw [hp2]
  have e2 : n * a * n = -(n * n * n) := by
    have : n * a * n = n * (a⁺ - n) * n := by rw [hndef, CFC.posPart_sub_negPart a hsa]
    rw [this, mul_sub, sub_mul, hndef, CFC.negPart_mul_posPart, zero_mul, zero_sub]
  have e3 : d * d * d = (n * n * n) * p := by
    calc n * p * (n * p) * (n * p) = n * (p * n) * (p * n) * p := by noncomm_ring
      _ = n * (n * p) * (n * p) * p := by rw [← hnp]
      _ = n * n * (p * n) * (p * p) := by noncomm_ring
      _ = n * n * (n * p) * p := by rw [← hnp, hp2]
      _ = n * n * n * (p * p) := by noncomm_ring
      _ = n * n * n * p := by rw [hp2]
  have hd0 : 0 ≤ d := by
    have : d = star p * n * p := by
      rw [hps, hddef, ← hnp, mul_assoc, hp2]
    rw [this]
    exact star_left_conjugate_nonneg (CFC.negPart_nonneg a) p
  have hdsa : IsSelfAdjoint d := IsSelfAdjoint.of_nonneg hd0
  have h1 : 0 ≤ d * (a * p) * d := hdsa.conjugate_nonneg hpos
  have h2 : 0 ≤ d * d * d := conjugate_nonneg_of_nonneg hd0 hd0
  have hid : d * (a * p) * d = -(d * d * d) := by rw [e1, e2, e3, neg_mul]
  have h3 : d * d * d = 0 := by
    rw [hid] at h1
    exact le_antisymm (neg_nonneg.mp h1) h2
  have hd : d = 0 := by
    have h4 : star (d * d) * (d * d) = 0 := by
      rw [star_mul, hdsa.star_eq]
      calc d * d * (d * d) = d * (d * d * d) := by noncomm_ring
        _ = 0 := by rw [h3, mul_zero]
    have h5 : d * d = 0 := (CStarRing.star_mul_self_eq_zero_iff _).mp h4
    have h6 : star d * d = 0 := by rw [hdsa.star_eq, h5]
    exact (CStarRing.star_mul_self_eq_zero_iff _).mp h6
  have hn0 : n = 0 := hinj _ hnegA hd
  rw [← CFC.posPart_sub_negPart a hsa, ← hndef, hn0, sub_zero]
  exact CFC.posPart_nonneg a

include hA hpA hp hp0 in
/-- POVMs lift along the cut-down: if `Σ_x c_x p = p` strongly with `0 ≤ c_x ∈ A`, then
`Σ_x c_x = 1` strongly. -/
theorem factor_povm {ι : Type*} (c : ι → H →L[ℂ] H) (hcA : ∀ x, c x ∈ A) (hc0 : ∀ x, 0 ≤ c x)
    (hcs : ∀ v, HasSum (fun x => c x (p v)) (p v)) : ∀ w, HasSum (fun x => c x w) w := by
  have hps : star p = p := hp.isSelfAdjoint.star_eq
  have hp2 : p * p = p := hp.isIdempotentElem.eq
  have hcomm : ∀ b ∈ A, b * p = p * b := fun b hb =>
    VonNeumannAlgebra.mem_commutant_iff.mp hpA b hb
  -- the partial sums are bounded by `1`
  have hbound : ∀ F : Finset ι, ‖∑ x ∈ F, c x‖ ≤ 1 := by
    intro F
    set S := ∑ x ∈ F, c x with hS
    have hSA : S ∈ A := sum_mem (fun x _ => hcA x)
    have hS0 : 0 ≤ S := Finset.sum_nonneg (fun x _ => hc0 x)
    have hSsa : star S = S := (IsSelfAdjoint.of_nonneg hS0).star_eq
    have hT : 0 ≤ (1 - S) * p := by
      rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
      refine ⟨?_, fun v => ?_⟩
      · show star ((1 - S) * p) = (1 - S) * p
        rw [star_mul, hps, star_sub, star_one, hSsa, hcomm _ (sub_mem (one_mem _) hSA)]
      · -- `re ⟪(1 - S) p v, v⟫ ≥ 0`
        have hf0 : ∀ x, 0 ≤ (⟪v, c x (p v)⟫_ℂ).re := by
          intro x
          have hcx := (ContinuousLinearMap.nonneg_iff_isPositive _).mp (hc0 x)
          have : ⟪v, c x (p v)⟫_ℂ = ⟪p v, c x (p v)⟫_ℂ := by
            have e : c x (p v) = p (c x (p v)) := by
              show (c x * p) v = (p * (c x * p)) v
              rw [← mul_assoc, ← hcomm _ (hcA x), mul_assoc, hp2]
            conv_lhs => rw [e]
            rw [← inner_star_left, hps]
          rw [this]
          exact hcx.re_inner_nonneg_right (p v)
        have hsum : HasSum (fun x => (⟪v, c x (p v)⟫_ℂ).re) (⟪v, p v⟫_ℂ).re := by
          have h := (hcs v).mapL (innerSL ℂ v)
          simp only [innerSL_apply_apply] at h
          exact ((Complex.hasSum_iff _ _).mp h).1
        have hle := sum_le_hasSum F (fun x _ => hf0 x) hsum
        rw [ContinuousLinearMap.reApplyInnerSelf_apply]
        have : ((1 - S) * p) v = p v - ∑ x ∈ F, c x (p v) := by
          simp [hS, ContinuousLinearMap.sum_apply]
        rw [this, inner_sub_left, sum_inner, map_sub, map_sum]
        have h1 : RCLike.re ⟪p v, v⟫_ℂ = (⟪v, p v⟫_ℂ).re := by
          simpa using inner_re_symm (𝕜 := ℂ) (p v) v
        have h2 : ∀ x, RCLike.re ⟪c x (p v), v⟫_ℂ = (⟪v, c x (p v)⟫_ℂ).re := by
          intro x; simpa using inner_re_symm (𝕜 := ℂ) (c x (p v)) v
        simp only [h1, h2]
        linarith
    have h1S : 0 ≤ 1 - S := factor_pos A hA p hpA hp hp0 _ (sub_mem (one_mem _) hSA) hT
    have hS1 : S ≤ 1 := sub_nonneg.mp h1S
    calc ‖S‖ ≤ ‖(1 : H →L[ℂ] H)‖ := CStarAlgebra.norm_le_norm_of_nonneg_of_le hS0 hS1
      _ ≤ 1 := ContinuousLinearMap.norm_id_le
  -- convergence on the span of `A' p H`
  set G : Set H := {v | ∃ a' ∈ A.commutant, ∃ w : H, v = a' (p w)} with hGdef
  have hgen : ∀ g ∈ Submodule.span ℂ G, HasSum (fun x => c x g) g := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨a', ha', w, rfl⟩ := hg
      have h := (hcs w).mapL a'
      convert h using 1
      funext x
      have hca : c x * a' = a' * c x := VonNeumannAlgebra.mem_commutant_iff.mp ha' (c x) (hcA x)
      show (c x * a') (p w) = (a' * c x) (p w)
      rw [hca]
    | zero => simpa using (hasSum_zero : HasSum (fun _ : ι => (0 : H)) 0)
    | add u v _ _ hu hv => simpa [map_add] using hu.add hv
    | smul a u _ hu => simpa [map_smul] using hu.const_smul a
  -- the set of convergence points is closed (equicontinuity)
  have hclosed : IsClosed {w : H | HasSum (fun x => c x w) w} := by
    have hequi : Equicontinuous (fun F : Finset ι => ⇑(∑ x ∈ F, c x)) := by
      apply UniformEquicontinuous.equicontinuous
      apply LipschitzWith.uniformEquicontinuous _ 1
      intro F
      apply ((∑ x ∈ F, c x).lipschitz).weaken
      have := hbound F
      exact_mod_cast this
    have := hequi.isClosed_setOfPred_tendsto (l := (SummationFilter.unconditional ι).filter)
      (f := id) continuous_id
    convert this using 1
    ext w
    simp only [Set.mem_setOf_eq, HasSum, ContinuousLinearMap.sum_apply, id]
  intro w
  have hw : w ∈ (Submodule.span ℂ G).topologicalClosure := by
    rw [factor_dense A hA p hpA hp0]; trivial
  have hsub : ((Submodule.span ℂ G).topologicalClosure : Set H) ⊆ {w | HasSum (fun x => c x w) w} := by
    rw [Submodule.topologicalClosure_coe]
    exact closure_minimal (fun g hg => hgen g hg) hclosed
  exact hsub hw

end Factor

end L18Aux

open L18Aux in
/-- Lemma 18 (arXiv:2608.10783v1, p. 17): let `A, B` be commuting factors on `H`, `ω` a normal
state on `B(H)` and `p = supp(ω_B) ∈ B`. Then `A` can steer `B` relative to `ω` on `H` iff `Ap`
can steer `pBp` relative to `ω` on `pH`. -/
theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (A B : VonNeumannAlgebra H) (hAB : A ≤ B.commutant) (hA : IsFactor A) (hB : IsFactor B)
    (ω : (H →L[ℂ] H) → ℂ) (hω : IsNormalStateOn Set.univ 1 ω) :
    CanSteer (A : Set (H →L[ℂ] H)) (B : Set (H →L[ℂ] H)) 1 ω ↔
      CanSteer (rightCut A (supp (B : Set (H →L[ℂ] H)) ω))
        (cornerSet (supp (B : Set (H →L[ℂ] H)) ω) B) (supp (B : Set (H →L[ℂ] H)) ω) ω := by
  obtain ⟨⟨η, _hηs, hη⟩, hω1⟩ := hω
  have hη' : ∀ a, HasSum (fun n => ⟪η n, a (η n)⟫_ℂ) (ω a) := fun a => hη a (Set.mem_univ a)
  have hω_eq : ∀ a b : H →L[ℂ] H, (∀ n, ⟪η n, a (η n)⟫_ℂ = ⟪η n, b (η n)⟫_ℂ) → ω a = ω b := by
    intro a b h
    have hb := hη' b
    rw [show (fun n => ⟪η n, b (η n)⟫_ℂ) = fun n => ⟪η n, a (η n)⟫_ℂ from
      funext fun n => (h n).symm] at hb
    exact (hη' a).unique hb
  set p := supp (B : Set (H →L[ℂ] H)) ω with hpdef
  have hpB : p ∈ B := supp_mem B ω
  have hp : IsStarProjection p := by
    rw [hpdef]; unfold supp; exact isStarProjection_starProjection
  have hps : star p = p := hp.isSelfAdjoint.star_eq
  have hp2 : p * p = p := hp.isIdempotentElem.eq
  have hpη : ∀ n, p (η n) = η n := supp_vec B ω η (fun a _ => hη' a)
  have hpA : p ∈ A.commutant := by
    rw [VonNeumannAlgebra.mem_commutant_iff]
    intro g hg
    exact (VonNeumannAlgebra.mem_commutant_iff.mp (hAB hg) p hpB).symm
  have hcommA : ∀ a ∈ A, a * p = p * a := fun a ha =>
    VonNeumannAlgebra.mem_commutant_iff.mp hpA a ha
  have hω0 : ω 0 = 0 := (hη' 0).unique (by simpa using (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℂ)) 0))
  have hp0 : p ≠ 0 := by
    intro h0
    have h1 : ω p = 1 := by
      rw [← hω1]; apply hω_eq; intro n; rw [hpη n, ContinuousLinearMap.one_apply]
    rw [h0, hω0] at h1
    exact zero_ne_one h1
  have hinner_p : ∀ n (u : H), ⟪η n, p u⟫_ℂ = ⟪η n, u⟫_ℂ := by
    intro n u
    rw [← inner_star_left, hps, hpη]
  have hωpbp : ∀ b, ω (p * b * p) = ω b := by
    intro b
    apply hω_eq
    intro n
    show ⟪η n, p (b (p (η n)))⟫_ℂ = ⟪η n, b (η n)⟫_ℂ
    rw [hinner_p, hpη]
  constructor
  · -- `A` steers `B` ⇒ `Ap` steers `pBp`
    intro hL ι _ ψ hens
    obtain ⟨hψn, hψs⟩ := hens
    have hφn : ∀ x, IsNormalPosOn (B : Set (H →L[ℂ] H)) (fun b => ψ x (p * b * p)) := by
      intro x
      obtain ⟨ξ, hξs, hξ⟩ := hψn x
      refine ⟨fun n => p (ξ n), ?_, fun b hb => ?_⟩
      · refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_) hξs
        have h1 : ‖p (ξ n)‖ ≤ ‖ξ n‖ := by
          rw [hpdef]; unfold supp
          exact Submodule.norm_starProjection_apply_le _ _
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      · have := hξ (p * b * p) ⟨b, hb, rfl⟩
        convert this using 1
        funext n
        show ⟪p (ξ n), b (p (ξ n))⟫_ℂ = ⟪ξ n, p (b (p (ξ n)))⟫_ℂ
        rw [← inner_star_left p, hps]
    have hφs : ∀ b ∈ (B : Set (H →L[ℂ] H)), HasSum (fun x => ψ x (p * b * p)) (ω b) := by
      intro b hb
      rw [← hωpbp b]
      exact hψs _ ⟨b, hb, rfl⟩
    obtain ⟨a, ⟨haA, has⟩, hsteer⟩ := hL ι (fun x b => ψ x (p * b * p)) ⟨hφn, hφs⟩
    refine ⟨fun x => a x * p, ⟨fun x => ⟨⟨a x, (haA x).1, rfl⟩, ?_⟩, fun v => ?_⟩, fun x y hy => ?_⟩
    · show 0 ≤ a x * p
      have : a x * p = star p * a x * p := by
        rw [hps, ← hcommA _ (haA x).1, mul_assoc, hp2]
      rw [this]
      exact star_left_conjugate_nonneg (haA x).2 p
    · show HasSum (fun x => (a x * p) v) (p v)
      simpa using has (p v)
    · obtain ⟨b, hb, rfl⟩ := hy
      have hpbp : p * b * p ∈ (B : Set (H →L[ℂ] H)) := mul_mem (mul_mem hpB hb) hpB
      have h := hsteer x (p * b * p) hpbp
      have e1 : p * (p * b * p) * p = p * b * p := by
        calc p * (p * b * p) * p = (p * p) * b * (p * p) := by noncomm_ring
          _ = p * b * p := by rw [hp2]
      simp only [e1] at h
      show ψ x (p * b * p) = ω (p * b * p * (a x * p))
      rw [h]
      congr 1
      rw [hcommA _ (haA x).1]
      calc p * b * p * a x = p * b * (p * p) * a x := by rw [hp2]
        _ = p * b * p * (p * a x) := by noncomm_ring
  · -- `Ap` steers `pBp` ⇒ `A` steers `B`
    intro hR ι _ φ hens
    obtain ⟨hφn, hφs⟩ := hens
    have hsub : cornerSet p (B : Set (H →L[ℂ] H)) ⊆ (B : Set (H →L[ℂ] H)) := by
      rintro _ ⟨b, hb, rfl⟩
      exact mul_mem (mul_mem hpB hb) hpB
    obtain ⟨b', ⟨hb'mem, hb'sum⟩, hsteer⟩ := hR ι φ
      ⟨fun x => by
        obtain ⟨ξ, hξs, hξ⟩ := hφn x
        exact ⟨ξ, hξs, fun y hy => hξ y (hsub hy)⟩, fun y hy => hφs y (hsub hy)⟩
    choose c hcA hcp0 using fun x => (hb'mem x).1
    have hcp : ∀ x, c x * p = b' x := fun x => hcp0 x
    have hc0 : ∀ x, 0 ≤ c x := fun x =>
      factor_pos A hA p hpA hp hp0 _ (hcA x) (by rw [hcp x]; exact (hb'mem x).2)
    -- the vectors of each `φ x` lie in `pH`
    have hqB : (1 - p) ∈ (B : Set (H →L[ℂ] H)) := sub_mem (one_mem _) hpB
    have hq : IsStarProjection (1 - p) := hp.one_sub
    have hnorm_q : ∀ (ζ : ℕ → H) (z : ℂ),
        HasSum (fun n => ⟪ζ n, (1 - p) (ζ n)⟫_ℂ) z → HasSum (fun n => ‖(1 - p) (ζ n)‖ ^ 2) z.re := by
      intro ζ z h
      have hqs : star (1 - p) = 1 - p := hq.isSelfAdjoint.star_eq
      have hqq : (1 - p) * (1 - p) = 1 - p := hq.isIdempotentElem.eq
      have hterm : ∀ k, ⟪ζ k, (1 - p) (ζ k)⟫_ℂ = ((‖(1 - p) (ζ k)‖ ^ 2 : ℝ) : ℂ) := by
        intro k
        calc ⟪ζ k, (1 - p) (ζ k)⟫_ℂ = ⟪ζ k, (1 - p) ((1 - p) (ζ k))⟫_ℂ := by
              rw [← ContinuousLinearMap.mul_apply, hqq]
          _ = ⟪(1 - p) (ζ k), (1 - p) (ζ k)⟫_ℂ := by rw [← inner_star_left, hqs]
          _ = ((‖(1 - p) (ζ k)‖ ^ 2 : ℝ) : ℂ) := by
              rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
      simp only [hterm] at h
      have := (Complex.hasSum_iff _ _).mp h
      simpa only [Complex.ofReal_re] using this.1
    have hr0 : ∀ x, 0 ≤ (φ x (1 - p)).re := by
      intro x
      obtain ⟨ζ, -, hζ⟩ := hφn x
      exact (hnorm_q ζ _ (hζ _ hqB)).nonneg (fun n => sq_nonneg _)
    have hω1p : ω (1 - p) = 0 := by
      rw [← hω0]
      apply hω_eq
      intro n
      simp [hpη n]
    have hrsum : HasSum (fun x => (φ x (1 - p)).re) 0 := by
      have h := hφs (1 - p) hqB
      rw [hω1p] at h
      have := (Complex.hasSum_iff _ _).mp h
      simpa using this.1
    have hrx : ∀ x, (φ x (1 - p)).re = 0 := fun x =>
      le_antisymm (le_hasSum hrsum x (fun j _ => hr0 j)) (hr0 x)
    refine ⟨c, ⟨fun x => ⟨hcA x, hc0 x⟩, fun w => ?_⟩, fun x b hb => ?_⟩
    · have h := factor_povm A hA p hpA hp hp0 c hcA hc0 (fun v => by
        have := hb'sum v
        simpa [← hcp] using this) w
      simpa using h
    · obtain ⟨ξ, hξs, hξ⟩ := hφn x
      have hξp : ∀ n, p (ξ n) = ξ n := by
        intro n
        have h := hnorm_q ξ _ (hξ _ hqB)
        rw [hrx x] at h
        have h1 : ‖(1 - p) (ξ n)‖ ^ 2 = 0 :=
          le_antisymm (le_hasSum h n (fun j _ => sq_nonneg _)) (sq_nonneg _)
        have h2 : (1 - p) (ξ n) = 0 := by
          have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
          exact norm_eq_zero.mp this
        rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, sub_eq_zero] at h2
        exact h2.symm
      have hpbp : p * b * p ∈ (B : Set (H →L[ℂ] H)) := mul_mem (mul_mem hpB hb) hpB
      have e1 : φ x b = φ x (p * b * p) := by
        refine (hξ b hb).unique ?_
        convert hξ (p * b * p) hpbp using 1
        funext n
        show ⟪ξ n, b (ξ n)⟫_ℂ = ⟪ξ n, p (b (p (ξ n)))⟫_ℂ
        rw [← inner_star_left p, hps, hξp]
      rw [e1, hsteer x (p * b * p) ⟨b, hb, rfl⟩, ← hcp x]
      apply hω_eq
      intro n
      show ⟪η n, p (b (p (c x (p (η n)))))⟫_ℂ = ⟪η n, b (c x (η n))⟫_ℂ
      have hcpx : c x (p (η n)) = p (c x (η n)) := by
        show (c x * p) (η n) = (p * c x) (η n)
        rw [hcommA _ (hcA x)]
      rw [hinner_p, hpη, ← hcpx, hpη]
