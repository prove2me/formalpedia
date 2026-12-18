-- Prove2me | solution 1 for GaussFlowTest.theorem_D_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T10:13:01.834315+00:00
-- url     : https://prove2.me/submissions/b80ab4f8-deae-4545-9fd5-bdbdb687b06f

import Definitions.hex_e3.hex_c6.Def_GaussFlowTest_Basic
import Theorems.hex_ec.hex_07.Thm_GaussFlowTest_lemma_D_1

open GaussFlowTest GaussTesting

namespace W3D5

variable {ι : Type*}

theorem summable_norm_mul (f g : Ell2 ι) : Summable (fun i => ‖f i‖ * ‖g i‖) := by
  have hf := (memℓp_two_iff _).1 f.2
  have hg := (memℓp_two_iff _).1 g.2
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) ((hf.add hg).div_const 2)
  nlinarith [sq_nonneg (‖f i‖ - ‖g i‖)]

theorem norm_inner_C (a b : ℂ) : ‖inner ℂ a b‖ = ‖a‖ * ‖b‖ := by
  rw [RCLike.inner_apply', norm_mul, RCLike.norm_conj]

theorem summable_inner_norm (f g : Ell2 ι) : Summable (fun i => ‖inner ℂ (f i) (g i)‖) := by
  refine (summable_norm_mul f g).congr (fun i => ?_)
  rw [norm_inner_C]

theorem prodVec_apply {k : ℕ} (us : Fin k → Ell2 ι) (x : Fin k → ι) :
    prodVec us x = ∏ j, us j (x j) := rfl

theorem inner_prodVec : ∀ (k : ℕ) (us vs : Fin k → Ell2 ι),
    inner ℂ (prodVec us) (prodVec vs) = ∏ c, inner ℂ (us c) (vs c)
  | 0, us, vs => by
    rw [lp.inner_eq_tsum]
    rw [tsum_eq_single (fun i : Fin 0 => i.elim0) (fun b hb => absurd (Subsingleton.elim b _) hb)]
    simp [prodVec_apply]
  | k + 1, us, vs => by
    have ih := inner_prodVec k (fun c => us c.succ) (fun c => vs c.succ)
    rw [Fin.prod_univ_succ, ← ih]
    simp only [lp.inner_eq_tsum]
    rw [tsum_mul_tsum_of_summable_norm (summable_inner_norm _ _) (summable_inner_norm _ _),
      ← (Fin.consEquiv (fun _ : Fin (k + 1) => ι)).tsum_eq]
    congr 1
    ext ⟨y, x'⟩
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, prodVec_apply, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ]
    simp only [RCLike.inner_apply', map_mul, map_prod]
    ring

theorem tpow_eq_prodVec (k : ℕ) (ψ : Ell2 ι) : tpow k ψ = prodVec (fun _ => ψ) := rfl

theorem inner_tpow (k : ℕ) (ψ φ : Ell2 ι) : inner ℂ (tpow k ψ) (tpow k φ) = (inner ℂ ψ φ) ^ k := by
  rw [tpow_eq_prodVec, tpow_eq_prodVec, inner_prodVec]
  simp

theorem norm_tpow (k : ℕ) (ψ : Ell2 ι) (hψ : ‖ψ‖ = 1) : ‖tpow k ψ‖ = 1 := by
  have h := inner_tpow k ψ ψ
  have e1 : inner ℂ ψ ψ = 1 := by rw [inner_self_eq_norm_sq_to_K, hψ]; simp
  rw [e1, one_pow] at h
  have h3 : ‖tpow k ψ‖ ^ 2 = 1 := by
    rw [@norm_sq_eq_re_inner ℂ, h]; simp
  have h4 : 0 ≤ ‖tpow k ψ‖ := norm_nonneg _
  nlinarith

theorem reindexVec_apply {α β : Type*} (e : α ≃ β) (f : Ell2 β) (a : α) :
    reindexVec e f a = f (e a) := rfl

theorem tensorVec_apply {α β : Type*} (u : Ell2 α) (v : Ell2 β) (p : α × β) :
    tensorVec u v p = u p.1 * v p.2 := rfl

theorem inner_reindexVec {α β : Type*} (e : α ≃ β) (f g : Ell2 β) :
    inner ℂ (reindexVec e f) (reindexVec e g) = inner ℂ f g := by
  simp only [lp.inner_eq_tsum, reindexVec_apply]
  exact e.tsum_eq (fun b => inner ℂ (f b) (g b))

theorem inner_tensorVec {α β : Type*} (a c : Ell2 α) (b d : Ell2 β) :
    inner ℂ (tensorVec a b) (tensorVec c d) = inner ℂ a c * inner ℂ b d := by
  simp only [lp.inner_eq_tsum]
  rw [tsum_mul_tsum_of_summable_norm (summable_inner_norm a c) (summable_inner_norm b d)]
  congr 1
  ext ⟨x, y⟩
  simp only [tensorVec_apply, RCLike.inner_apply', map_mul]
  ring

open Classical

/-- the copies outside the block `e` -/
abbrev Rest {q N : ℕ} (e : Fin q ↪ Fin N) := {c : Fin N // c ∉ Set.range e}

noncomputable def splitEquiv {q N : ℕ} (e : Fin q ↪ Fin N) :
    (Fin N → ι) ≃ (Fin q → ι) × (Rest e → ι) :=
  (Equiv.piEquivPiSubtypeProd (fun c : Fin N => c ∈ Set.range e) (fun _ => ι)).trans
    (Equiv.prodCongr (Equiv.arrowCongr (Equiv.ofInjective e e.injective).symm (Equiv.refl ι))
      (Equiv.refl _))

theorem splitEquiv_fst {q N : ℕ} (e : Fin q ↪ Fin N) (x : Fin N → ι) :
    (splitEquiv e x).1 = fun a => x (e a) := by
  ext a
  simp [splitEquiv, Equiv.arrowCongr_apply]

theorem splitEquiv_snd {q N : ℕ} (e : Fin q ↪ Fin N) (x : Fin N → ι) :
    (splitEquiv e x).2 = fun r => x r.1 := rfl

noncomputable def piVec (R : Type*) [Fintype R] (ψ : Ell2 ι) : Ell2 (R → ι) :=
  reindexVec (Equiv.arrowCongr (Fintype.equivFin R) (Equiv.refl ι)) (tpow (Fintype.card R) ψ)

theorem piVec_apply (R : Type*) [Fintype R] (ψ : Ell2 ι) (u : R → ι) :
    piVec R ψ u = ∏ r, ψ (u r) := by
  change ∏ j : Fin (Fintype.card R), ψ (u ((Fintype.equivFin R).symm j)) = ∏ r, ψ (u r)
  exact Fintype.prod_equiv (Fintype.equivFin R).symm _ _ (fun j => rfl)

theorem inner_piVec (R : Type*) [Fintype R] (ψ φ : Ell2 ι) :
    inner ℂ (piVec R ψ) (piVec R φ) = (inner ℂ ψ φ) ^ (Fintype.card R) := by
  rw [piVec, piVec, inner_reindexVec, inner_tpow]

/-- the placed vector `A ⊗ ψ^{⊗ rest}` -/
noncomputable def plc {q N : ℕ} (e : Fin q ↪ Fin N) (ψ : Ell2 ι) (A : Ell2 (Fin q → ι)) :
    Ell2 (Fin N → ι) :=
  reindexVec (splitEquiv e) (tensorVec A (piVec (Rest e) ψ))

theorem plc_apply {q N : ℕ} (e : Fin q ↪ Fin N) (ψ : Ell2 ι) (A : Ell2 (Fin q → ι))
    (x : Fin N → ι) : plc e ψ A x = A (fun a => x (e a)) * ∏ r : Rest e, ψ (x r.1) := by
  rw [plc, reindexVec_apply, tensorVec_apply, piVec_apply, splitEquiv_fst, splitEquiv_snd]

theorem plc_symm_apply {q N : ℕ} (e : Fin q ↪ Fin N) (ψ : Ell2 ι) (A : Ell2 (Fin q → ι))
    (p : (Fin q → ι) × (Rest e → ι)) :
    plc e ψ A ((splitEquiv e).symm p) = A p.1 * piVec (Rest e) ψ p.2 := by
  rw [plc, reindexVec_apply, Equiv.apply_symm_apply, tensorVec_apply]

theorem plc_add {q N : ℕ} (e : Fin q ↪ Fin N) (ψ : Ell2 ι) (A B : Ell2 (Fin q → ι)) :
    plc e ψ (A + B) = plc e ψ A + plc e ψ B := by
  ext x
  simp only [plc_apply, lp.coeFn_add, Pi.add_apply, add_mul]

theorem plc_sub {q N : ℕ} (e : Fin q ↪ Fin N) (ψ : Ell2 ι) (A B : Ell2 (Fin q → ι)) :
    plc e ψ (A - B) = plc e ψ A - plc e ψ B := by
  ext x
  simp only [plc_apply, lp.coeFn_sub, Pi.sub_apply, sub_mul]

theorem plc_smul {q N : ℕ} (e : Fin q ↪ Fin N) (ψ : Ell2 ι) (c : ℂ) (A : Ell2 (Fin q → ι)) :
    plc e ψ (c • A) = c • plc e ψ A := by
  ext x
  simp only [plc_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem inner_plc {q N : ℕ} (e : Fin q ↪ Fin N) (ψ : Ell2 ι) (A B : Ell2 (Fin q → ι)) :
    inner ℂ (plc e ψ A) (plc e ψ B) =
      inner ℂ A B * (inner ℂ ψ ψ) ^ (Fintype.card (Rest e)) := by
  rw [plc, plc, inner_reindexVec, inner_tensorVec, inner_piVec]

theorem norm_plc_le {q N : ℕ} (e : Fin q ↪ Fin N) (ψ : Ell2 ι) (A : Ell2 (Fin q → ι)) :
    ‖plc e ψ A‖ ≤ ‖ψ‖ ^ (Fintype.card (Rest e)) * ‖A‖ := by
  have h := inner_plc e ψ A A
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h' : ‖plc e ψ A‖ ^ 2 = (‖ψ‖ ^ (Fintype.card (Rest e)) * ‖A‖) ^ 2 := by
    have h2 : ‖plc e ψ A‖ ^ 2 = ‖A‖ ^ 2 * (‖ψ‖ ^ 2) ^ (Fintype.card (Rest e)) := by
      exact_mod_cast h
    rw [h2]; ring
  have h1 : 0 ≤ ‖plc e ψ A‖ := norm_nonneg _
  have h3 : 0 ≤ ‖ψ‖ ^ (Fintype.card (Rest e)) * ‖A‖ := by positivity
  nlinarith

noncomputable def plcL {q N : ℕ} (e : Fin q ↪ Fin N) (ψ : Ell2 ι) :
    Ell2 (Fin q → ι) →L[ℂ] Ell2 (Fin N → ι) :=
  LinearMap.mkContinuous
    { toFun := plc e ψ
      map_add' := plc_add e ψ
      map_smul' := plc_smul e ψ }
    (‖ψ‖ ^ (Fintype.card (Rest e))) (fun A => norm_plc_le e ψ A)

theorem plcL_apply {q N : ℕ} (e : Fin q ↪ Fin N) (ψ : Ell2 ι) (A : Ell2 (Fin q → ι)) :
    plcL e ψ A = plc e ψ A := rfl

theorem single_eq_prodVec {k : ℕ} (y : Fin k → ι) :
    lp.single 2 y (1 : ℂ) = prodVec (fun b => lp.single 2 (y b) (1 : ℂ)) := by
  ext x
  rw [prodVec_apply]
  simp only [lp.single_apply, Pi.single_apply]
  by_cases h : x = y
  · subst h; simp
  · have : ∃ b, x b ≠ y b := by
      by_contra hc
      push_neg at hc
      exact h (funext hc)
    obtain ⟨b, hb⟩ := this
    rw [if_neg h]
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ b) (if_neg hb)

theorem prod_split {M : Type*} [CommMonoid M] {q N : ℕ} (e : Fin q ↪ Fin N) (f : Fin N → M) :
    ∏ c, f c = (∏ a, f (e a)) * ∏ r : Rest e, f r.1 := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun c => c ∈ Set.range e) f]
  congr 1
  convert (Fintype.prod_equiv (Equiv.ofInjective e e.injective) (fun a => f (e a))
    (fun c : {x // x ∈ Set.range e} => f c.1) (fun a => rfl)).symm using 2
  ext; simp

theorem tpow_eq_plc {q N : ℕ} (e : Fin q ↪ Fin N) (ψ : Ell2 ι) :
    tpow N ψ = plc e ψ (tpow q ψ) := by
  ext x
  rw [plc_apply]
  exact prod_split e (fun c => ψ (x c))

theorem plc_single {q N : ℕ} (e : Fin q ↪ Fin N) (ψ : Ell2 ι) (y : Fin q → ι) :
    plc e ψ (lp.single 2 y (1 : ℂ)) =
      prodVec (Function.extend e (fun a => lp.single 2 (y a) (1 : ℂ)) (fun _ => ψ)) := by
  ext x
  rw [plc_apply, prodVec_apply, prod_split e, single_eq_prodVec, prodVec_apply]
  congr 1
  · refine Finset.prod_congr rfl (fun a _ => ?_)
    rw [e.injective.extend_apply]
  · refine Finset.prod_congr rfl (fun r _ => ?_)
    rw [Function.extend_apply']
    rintro ⟨a, ha⟩
    exact r.2 ⟨a, ha⟩

theorem single_eq_smul {k : ℕ} (y : Fin k → ι) (c : ℂ) :
    (lp.single 2 y c : Ell2 (Fin k → ι)) = c • (lp.single 2 y (1 : ℂ) : Ell2 (Fin k → ι)) := by
  rw [← lp.single_smul]; simp

theorem inner_prodVec_plc_single {q N : ℕ} (e : Fin q ↪ Fin N) (ψ : Ell2 ι)
    (us : Fin N → Ell2 ι) (y : Fin q → ι) (c : ℂ) :
    inner ℂ (prodVec us) (plc e ψ (lp.single 2 y c)) =
      (∏ r : Rest e, inner ℂ (us r.1) ψ) *
        inner ℂ (prodVec (fun a => us (e a))) (lp.single 2 y c : Ell2 (Fin q → ι)) := by
  rw [single_eq_smul, plc_smul, inner_smul_right, inner_smul_right, plc_single, inner_prodVec,
    single_eq_prodVec, inner_prodVec, prod_split e]
  have h3 : ∀ a, Function.extend e (fun a => lp.single 2 (y a) (1 : ℂ)) (fun _ => ψ) (e a)
      = lp.single 2 (y a) (1 : ℂ) := fun a => e.injective.extend_apply _ _ a
  have h4 : ∀ r : Rest e, Function.extend e (fun a => lp.single 2 (y a) (1 : ℂ)) (fun _ => ψ) r.1
      = ψ := by
    intro r
    rw [Function.extend_apply']
    rintro ⟨a, ha⟩
    exact r.2 ⟨a, ha⟩
  simp only [h3, h4]
  ring

/-- contraction of a product vector against a placed vector -/
theorem inner_prodVec_plc {q N : ℕ} (e : Fin q ↪ Fin N) (ψ : Ell2 ι) (us : Fin N → Ell2 ι)
    (A : Ell2 (Fin q → ι)) :
    inner ℂ (prodVec us) (plc e ψ A) =
      (∏ r : Rest e, inner ℂ (us r.1) ψ) * inner ℂ (prodVec (fun a => us (e a))) A := by
  have hA := lp.hasSum_single (E := fun _ : Fin q → ι => ℂ) (p := 2) ENNReal.ofNat_ne_top A
  have h1 := ((innerSL ℂ (prodVec us)).comp (plcL e ψ)).hasSum hA
  have h2 := ((innerSL ℂ (prodVec (fun a => us (e a)))).hasSum hA).mul_left
    (∏ r : Rest e, inner ℂ (us r.1) ψ)
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, plcL_apply] at h1 h2
  simp only [inner_prodVec_plc_single] at h1
  exact h1.unique h2

theorem inner_plc_unit {q N : ℕ} (e : Fin q ↪ Fin N) (ψ : Ell2 ι) (hψ : ‖ψ‖ = 1)
    (A B : Ell2 (Fin q → ι)) : inner ℂ (plc e ψ A) (plc e ψ B) = inner ℂ A B := by
  rw [inner_plc]
  have : inner ℂ ψ ψ = 1 := by rw [inner_self_eq_norm_sq_to_K, hψ]; simp
  rw [this, one_pow, mul_one]

/-- the orthogonality step of the projection formula, on a generator of `placeK` -/
theorem plc_orth_gen {q N : ℕ} (e : Fin q ↪ Fin N) (K : ClosedSubmodule ℂ (Ell2 (Fin q → ι)))
    (ψ : Ell2 ι) (B : Ell2 (Fin q → ι)) (hB : B ∈ (K : Submodule ℂ (Ell2 (Fin q → ι)))ᗮ)
    (f : Ell2 (Fin N → ι))
    (hf : ∀ z : Fin N → ι, ∃ g ∈ K, ∀ w : Fin q → ι, g w = f (Function.extend e w z)) :
    inner ℂ (plc e ψ B) f = 0 := by
  have hs := lp.summable_inner (𝕜 := ℂ) (plc e ψ B) f
  rw [lp.inner_eq_tsum, ← (splitEquiv e).symm.tsum_eq, ← (Equiv.prodComm _ _).tsum_eq]
  have hs2 : Summable (fun p : (Rest e → ι) × (Fin q → ι) =>
      inner ℂ ((plc e ψ B : (Fin N → ι) → ℂ) ((splitEquiv e).symm
        ((Equiv.prodComm (Rest e → ι) (Fin q → ι)) p)))
        ((f : (Fin N → ι) → ℂ) ((splitEquiv e).symm ((Equiv.prodComm (Rest e → ι) (Fin q → ι)) p)))) := by
    have h1 := ((splitEquiv e).symm.summable_iff).2 hs
    exact ((Equiv.prodComm _ _).summable_iff).2 h1
  rw [hs2.tsum_prod' (fun b => hs2.prod_factor b)]
  refine (tsum_congr (fun u => ?_)).trans tsum_zero
  by_cases hne : IsEmpty (Fin q → ι)
  · exact tsum_empty
  · obtain ⟨w₀⟩ := not_isEmpty_iff.1 hne
    obtain ⟨g, hgK, hg⟩ := hf ((splitEquiv e).symm (w₀, u))
    have hext : ∀ w, Function.extend e w ((splitEquiv e).symm (w₀, u)) = (splitEquiv e).symm (w, u) := by
      intro w
      rw [Equiv.eq_symm_apply]
      ext1
      · rw [splitEquiv_fst]
        funext a
        exact e.injective.extend_apply _ _ a
      · rw [splitEquiv_snd]
        funext r
        rw [Function.extend_apply']
        · have := congrArg Prod.snd ((splitEquiv e).apply_symm_apply (w₀, u))
          rw [splitEquiv_snd] at this
          exact congrFun this r
        · rintro ⟨a, ha⟩
          exact r.2 ⟨a, ha⟩
    calc (∑' w, inner ℂ (plc e ψ B ((splitEquiv e).symm ((Equiv.prodComm _ _) (u, w))))
          (f ((splitEquiv e).symm ((Equiv.prodComm _ _) (u, w)))))
        = ∑' w, (starRingEnd ℂ) (piVec (Rest e) ψ u) * inner ℂ (B w) (g w) := by
          refine tsum_congr (fun w => ?_)
          rw [hg, hext, Equiv.prodComm_apply, Prod.swap_prod_mk, plc_symm_apply]
          simp only [RCLike.inner_apply', map_mul]
          ring
      _ = (starRingEnd ℂ) (piVec (Rest e) ψ u) * inner ℂ B g := by
          rw [tsum_mul_left, lp.inner_eq_tsum]
      _ = 0 := by
          rw [Submodule.inner_left_of_mem_orthogonal hgK hB, mul_zero]

/-- the placement of `P` applied to `ψ^{⊗N}` -/
theorem proj_placeK_tpow {q N : ℕ} (e : Fin q ↪ Fin N) (K : ClosedSubmodule ℂ (Ell2 (Fin q → ι)))
    (ψ : Ell2 ι) :
    proj (placeK e K) (tpow N ψ) = plc e ψ (proj K (tpow q ψ)) := by
  have hB : tpow q ψ - proj K (tpow q ψ) ∈ (K : Submodule ℂ (Ell2 (Fin q → ι)))ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal _
  unfold proj
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · show plc e ψ ((K : Submodule ℂ (Ell2 (Fin q → ι))).starProjection (tpow q ψ)) ∈ placeK e K
    rw [placeK, Submodule.mem_closure_iff]
    apply Submodule.le_topologicalClosure
    apply Submodule.subset_span
    intro z
    refine ⟨(∏ r : Rest e, ψ (z r.1)) • (K : Submodule ℂ (Ell2 (Fin q → ι))).starProjection (tpow q ψ),
      K.smul_mem _ (Submodule.starProjection_apply_mem _ _), fun w => ?_⟩
    rw [plc_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    congr 1
    · exact congrArg _ (funext fun a => (e.injective.extend_apply _ _ a).symm)
    · refine Finset.prod_congr rfl (fun r _ => ?_)
      rw [Function.extend_apply']
      rintro ⟨a, ha⟩
      exact r.2 ⟨a, ha⟩
  · intro w hw
    rw [tpow_eq_plc e ψ, ← plc_sub]
    have hw' : w ∈ (Submodule.span ℂ {f : Ell2 (Fin N → ι) | ∀ z : Fin N → ι, ∃ g ∈ K,
        ∀ w : Fin q → ι, g w = f (Function.extend e w z)}).topologicalClosure := hw
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hw'
    have hcl : IsClosed {v : Ell2 (Fin N → ι) | inner ℂ (plc e ψ (tpow q ψ - (K : Submodule ℂ
        (Ell2 (Fin q → ι))).starProjection (tpow q ψ))) v = 0} :=
      isClosed_eq (continuous_const.inner continuous_id) continuous_const
    refine closure_minimal ?_ hcl hw'
    intro v hv
    refine Submodule.span_induction (fun f hf => plc_orth_gen e K ψ _ hB f hf) ?_ ?_ ?_ hv
    · simp
    · intro x y _ _ hx hy
      simp only [Set.mem_ofPred_eq] at hx hy ⊢
      rw [inner_add_right, hx, hy, add_zero]
    · intro c x _ hx
      simp only [Set.mem_ofPred_eq] at hx ⊢
      rw [inner_smul_right, hx, mul_zero]

theorem permVec_prodVec {k : ℕ} (σ : Equiv.Perm (Fin k)) (us : Fin k → Ell2 ι) :
    permVec σ (prodVec us) = prodVec (fun j => us (σ j)) := by
  ext x
  rw [permVec_apply, prodVec_apply, prodVec_apply]
  exact Fintype.prod_equiv σ.symm _ _ (fun i => by simp)

theorem permVec_tpow {k : ℕ} (σ : Equiv.Perm (Fin k)) (ψ : Ell2 ι) :
    permVec σ (tpow k ψ) = tpow k ψ := by
  rw [tpow_eq_prodVec, permVec_prodVec]

theorem inner_permVec {k : ℕ} (σ : Equiv.Perm (Fin k)) (f g : Ell2 (Fin k → ι)) :
    inner ℂ (permVec σ f) (permVec σ g) = inner ℂ f g := inner_reindexVec _ f g

theorem permVec_sub {k : ℕ} (σ : Equiv.Perm (Fin k)) (f g : Ell2 (Fin k → ι)) :
    permVec σ (f - g) = permVec σ f - permVec σ g := by
  ext x
  simp only [permVec_apply, lp.coeFn_sub, Pi.sub_apply]

theorem permVec_permVec_symm {k : ℕ} (σ : Equiv.Perm (Fin k)) (f : Ell2 (Fin k → ι)) :
    permVec σ (permVec σ.symm f) = f := by
  ext x
  simp only [permVec_apply, Equiv.symm_symm, Equiv.symm_apply_apply]

theorem proj_permVec {k : ℕ} (K : ClosedSubmodule ℂ (Ell2 (Fin k → ι))) (hK : PermInvariant K)
    (σ : Equiv.Perm (Fin k)) (t : Ell2 (Fin k → ι)) :
    proj K (permVec σ t) = permVec σ (proj K t) := by
  unfold proj
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact hK σ _ (Submodule.starProjection_apply_mem _ _)
  · intro w hw
    rw [← permVec_sub, ← permVec_permVec_symm σ w, inner_permVec]
    exact Submodule.inner_left_of_mem_orthogonal (hK σ.symm w hw)
      (Submodule.sub_starProjection_mem_orthogonal _)

theorem proj_tpow_symm {k : ℕ} (K : ClosedSubmodule ℂ (Ell2 (Fin k → ι))) (hK : PermInvariant K)
    (ψ : Ell2 ι) (σ : Equiv.Perm (Fin k)) :
    permVec σ (proj K (tpow k ψ)) = proj K (tpow k ψ) := by
  rw [← proj_permVec K hK, permVec_tpow]

theorem inner_update_swap {q : ℕ} (A : Ell2 (Fin q → ι))
    (hA : ∀ σ : Equiv.Perm (Fin q), permVec σ A = A) (ψ v : Ell2 ι) (a a' : Fin q) :
    inner ℂ (prodVec (Function.update (fun _ => ψ) a v)) A =
      inner ℂ (prodVec (Function.update (fun _ => ψ) a' v)) A := by
  rw [← inner_permVec (Equiv.swap a a') _ A, hA, permVec_prodVec]
  congr 2
  funext j
  simp only [Function.update_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all

/-- the product `∏_b (update ψ a ξ b)(x b)` -/
theorem prod_update_apply {q : ℕ} (ψ ξ : Ell2 ι) (a : Fin q) (x : Fin q → ι) :
    ∏ b, (Function.update (fun _ => ψ) a ξ b) (x b) =
      (∏ b, if b = a then (1 : ℂ) else ψ (x b)) * ξ (x a) := by
  have : ∀ b, (Function.update (fun _ => ψ) a ξ b) (x b) =
      (if b = a then (1 : ℂ) else ψ (x b)) * (if b = a then ξ (x b) else 1) := by
    intro b
    by_cases hb : b = a
    · subst hb; simp
    · simp [hb]
  rw [Finset.prod_congr rfl (fun b _ => this b), Finset.prod_mul_distrib, Finset.prod_ite_eq']
  simp

/-- cross term of two blocks sharing exactly the copy `e a = e' a'` -/
theorem cross_term {q N : ℕ} (e e' : Fin q ↪ Fin N) (ψ : Ell2 ι) (hψ : ‖ψ‖ = 1) (a a' : Fin q)
    (hc : e a = e' a') (huniq : ∀ b, e b ∈ Set.range e' → b = a) (A : Ell2 (Fin q → ι))
    (ξ : Ell2 ι)
    (hξa : ∀ v, inner ℂ v ξ = inner ℂ (prodVec (Function.update (fun _ => ψ) a v)) A)
    (hξa' : ∀ v, inner ℂ v ξ = inner ℂ (prodVec (Function.update (fun _ => ψ) a' v)) A) :
    inner ℂ (plc e' ψ A) (plc e ψ A) = inner ℂ ξ ξ := by
  have hpp : inner ℂ ψ ψ = 1 := by rw [inner_self_eq_norm_sq_to_K, hψ]; simp
  -- the coefficient
  set cx : (Fin q → ι) → ℂ := fun x => (∏ b, if b = a then (1 : ℂ) else ψ (x b)) * ξ (x a) with hcx
  -- termwise value of the left side
  have hterm : ∀ x : Fin q → ι,
      inner ℂ (plc e' ψ A) (plc e ψ (lp.single 2 x (1 : ℂ))) = (starRingEnd ℂ) (cx x) := by
    intro x
    set us : Fin N → Ell2 ι := Function.extend e (fun b => lp.single 2 (x b) (1 : ℂ)) (fun _ => ψ)
      with hus
    have hus_e : ∀ b, us (e b) = lp.single 2 (x b) (1 : ℂ) := fun b => e.injective.extend_apply _ _ b
    have hus_ne : ∀ c, c ∉ Set.range e → us c = ψ := by
      intro c hc'
      rw [hus, Function.extend_apply']
      rintro ⟨b, hb⟩
      exact hc' ⟨b, hb⟩
    have hA' : (fun b' => us (e' b')) = Function.update (fun _ => ψ) a' (lp.single 2 (x a) (1 : ℂ)) := by
      funext b'
      by_cases hb : b' = a'
      · subst hb
        rw [Function.update_self, ← hc, hus_e]
      · rw [Function.update_of_ne hb]
        apply hus_ne
        rintro ⟨b, hbb⟩
        have h1 : b = a := huniq b ⟨b', hbb.symm⟩
        subst h1
        exact hb (e'.injective (hbb.symm.trans hc))
    have hB : (∏ r : Rest e', inner ℂ (us r.1) ψ) = ∏ b, if b = a then (1 : ℂ) else ψ (x b) := by
      have h1 := prod_split e' (fun c => if c ∈ Set.range e' then (1 : ℂ) else inner ℂ (us c) ψ)
      have h2 := prod_split e (fun c => if c ∈ Set.range e' then (1 : ℂ) else inner ℂ (us c) ψ)
      rw [h1] at h2
      have h3 : (∏ a₁, (if e' a₁ ∈ Set.range e' then (1 : ℂ) else inner ℂ (us (e' a₁)) ψ)) = 1 := by
        apply Finset.prod_eq_one
        intro a₁ _
        rw [if_pos ⟨a₁, rfl⟩]
      have h4 : (∏ r : Rest e', (if r.1 ∈ Set.range e' then (1 : ℂ) else inner ℂ (us r.1) ψ)) =
          ∏ r : Rest e', inner ℂ (us r.1) ψ := by
        refine Finset.prod_congr rfl (fun r _ => ?_)
        rw [if_neg r.2]
      have h5 : (∏ r : Rest e, (if r.1 ∈ Set.range e' then (1 : ℂ) else inner ℂ (us r.1) ψ)) = 1 := by
        apply Finset.prod_eq_one
        intro r _
        split_ifs
        · rfl
        · rw [hus_ne r.1 r.2, hpp]
      have h6 : (∏ b, (if e b ∈ Set.range e' then (1 : ℂ) else inner ℂ (us (e b)) ψ)) =
          ∏ b, if b = a then (1 : ℂ) else ψ (x b) := by
        refine Finset.prod_congr rfl (fun b _ => ?_)
        by_cases hb : b = a
        · subst hb
          rw [if_pos ⟨a', hc.symm⟩, if_pos rfl]
        · rw [if_neg (fun h => hb (huniq b h)), if_neg hb, hus_e, lp.inner_single_left]
          simp
      rw [h3, one_mul, h4, h5, mul_one, h6] at h2
      exact h2
    rw [plc_single, ← inner_conj_symm, inner_prodVec_plc, ← hus, hA', hB, ← hξa',
      lp.inner_single_left]
    simp [hcx]
  -- expansion
  have hA := lp.hasSum_single (E := fun _ : Fin q → ι => ℂ) (p := 2) ENNReal.ofNat_ne_top A
  have h1 := ((innerSL ℂ (plc e' ψ A)).comp (plcL e ψ)).hasSum hA
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, plcL_apply] at h1
  have heq1 : ∀ x : Fin q → ι, inner ℂ (plc e' ψ A) (plc e ψ (lp.single 2 x (A x))) =
      A x * (starRingEnd ℂ) (cx x) := by
    intro x
    rw [single_eq_smul, plc_smul, inner_smul_right, hterm]
  simp only [heq1] at h1
  have h2 := lp.hasSum_inner (𝕜 := ℂ) (prodVec (Function.update (fun _ => ψ) a ξ)) A
  rw [← hξa] at h2
  have heq2 : ∀ x : Fin q → ι, inner ℂ ((prodVec (Function.update (fun _ => ψ) a ξ) :
      (Fin q → ι) → ℂ) x) (A x) = A x * (starRingEnd ℂ) (cx x) := by
    intro x
    rw [prodVec_apply, prod_update_apply, RCLike.inner_apply']
    simp only [hcx]
    ring
  simp only [heq2] at h2
  exact h1.unique h2

/-- spectral step: `T(1-T) ≤ β(1-T)` in expectation. -/
theorem spec_ineq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : E →L[ℂ] E) (hT : IsSelfAdjoint T) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hspec : SpecGap T β) (z : E) :
    0 ≤ (inner ℂ (((((β : ℂ) • (1 : E →L[ℂ] E)) - T) * (1 - T)) z) z).re := by
  have hpos : 0 ≤ cfc (fun t : ℝ => (β - t) * (1 - t)) T := by
    apply cfc_nonneg
    intro x hx
    have hxC : ((x : ℝ) : ℂ) ∈ spectrum ℂ T := by
      have := (spectrum.algebraMap_mem_iff ℂ (r := x) (a := T)).2 hx
      simpa using this
    rcases hspec hxC with h1 | h2
    · have : x = 1 := by exact_mod_cast (Set.mem_singleton_iff.mp h1)
      subst this; simp
    · obtain ⟨y, hy, hyx⟩ := h2
      have : y = x := by exact_mod_cast hyx
      subst this
      have h1 : 0 ≤ β - y := by linarith [hy.2]
      have h2 : 0 ≤ 1 - y := by linarith [hy.2]
      exact mul_nonneg h1 h2
  have heq : cfc (fun t : ℝ => (β - t) * (1 - t)) T = (((β : ℂ) • (1 : E →L[ℂ] E)) - T) * (1 - T) := by
    rw [cfc_mul (fun t : ℝ => β - t) (fun t : ℝ => 1 - t) T]
    rw [cfc_sub (fun _ : ℝ => β) (fun t : ℝ => t) T, cfc_sub (fun _ : ℝ => (1 : ℝ)) (fun t : ℝ => t) T]
    rw [cfc_const β T, cfc_const_one ℝ T, cfc_id' ℝ T]
    congr 1
  rw [heq] at hpos
  have := (ContinuousLinearMap.nonneg_iff_isPositive _).1 hpos
  exact this.re_inner_nonneg_left z


theorem re_inner_self' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x : E) :
    (inner ℂ x x).re = ‖x‖ ^ 2 := by
  have := @inner_self_eq_norm_sq ℂ _ _ _ _ x
  simpa using this

theorem final_alg (μ β p X : ℝ) (hμ : 1 < μ)
    (h : 0 ≤ β * 1 - β * p - p + (μ⁻¹) ^ 2 * (μ * (μ * (X + p ^ 2) + (p - (X + p ^ 2))))) :
    (1 - p) * ((1 - μ / (μ - 1) * β) - (1 - p)) ≤ X := by
  have hμ0 : 0 < μ := by linarith
  have hμ1 : 0 < μ - 1 := by linarith
  have key : X - (1 - p) * ((1 - μ / (μ - 1) * β) - (1 - p)) =
      μ / (μ - 1) * (β * 1 - β * p - p + (μ⁻¹) ^ 2 * (μ * (μ * (X + p ^ 2) + (p - (X + p ^ 2))))) := by
    field_simp
    ring
  have : 0 ≤ μ / (μ - 1) * (β * 1 - β * p - p + (μ⁻¹) ^ 2 *
      (μ * (μ * (X + p ^ 2) + (p - (X + p ^ 2))))) :=
    mul_nonneg (div_nonneg hμ0.le hμ1.le) h
  linarith

theorem inner_self_proj {α : Type*} (K : ClosedSubmodule ℂ (Ell2 α)) (t : Ell2 α) :
    inner ℂ t (proj K t) = inner ℂ (proj K t) (proj K t) := by
  have h : inner ℂ (t - proj K t) (proj K t) = 0 :=
    Submodule.inner_left_of_mem_orthogonal (Submodule.starProjection_apply_mem _ _)
      (Submodule.sub_starProjection_mem_orthogonal _)
  rw [inner_sub_left, sub_eq_zero] at h
  exact h

theorem sum_ite_const {m : ℕ} (i : Fin m) (p Y : ℝ) :
    ∑ j : Fin m, (if i = j then p else Y) = m * Y + (p - Y) := by
  have : ∀ j : Fin m, (if i = j then p else Y) = Y + (if i = j then (p - Y) else 0) := by
    intro j; split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun j _ => this j), Finset.sum_add_distrib, Finset.sum_const,
    Finset.sum_ite_eq]
  simp

/-- the inequality (D.42) -/
theorem main_ineq {q N m : ℕ} (hq : 1 ≤ q) (hm : 2 ≤ m)
    (e : Fin m → (Fin q ↪ Fin N)) (he : IsOverlappingBlocks e)
    (K : ClosedSubmodule ℂ (Ell2 (Fin q → ι))) (hK : PermInvariant K)
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ : β < ((m : ℝ) - 1) / m) (hspec : SpecGap (overlapAvg e K) β)
    (ψ : Ell2 ι) (hψ : ‖ψ‖ = 1) (χ : Ell2 ι) (hχ : IsChi K ψ χ) (hψχ : inner ℂ ψ χ = 0) :
    rejProb K ψ * ((1 - (m : ℝ) / ((m : ℝ) - 1) * β) - rejProb K ψ) ≤ ‖χ‖ ^ 2 := by
  set A := proj K (tpow q ψ) with hAdef
  set p : ℝ := accProb K ψ with hpdef
  have hp : p = ‖A‖ ^ 2 := rfl
  have hAt : (inner ℂ A (tpow q ψ)).re = p := by
    rw [← inner_conj_symm, Complex.conj_re, hAdef, inner_self_proj, re_inner_self', hp]
  have hR : rejProb K ψ = 1 - p := by
    rw [rejProb, inner_self_proj, re_inner_self', hp]
  have hsym : ∀ σ, permVec σ A = A := proj_tpow_symm K hK ψ
  set ξ : Ell2 ι := χ + (p : ℂ) • ψ with hξdef
  have hξ0 : ∀ v, inner ℂ v ξ =
      inner ℂ (prodVec (Function.update (fun _ => ψ) (⟨q - 1, by omega⟩ : Fin q) v)) A := by
    intro v
    rw [hξdef, inner_add_right, inner_smul_right, hχ ⟨q - 1, by omega⟩ (by simp; omega) v]
    ring
  have hξ : ∀ b v, inner ℂ v ξ = inner ℂ (prodVec (Function.update (fun _ => ψ) b v)) A := by
    intro b v
    rw [hξ0, inner_update_swap A hsym ψ v _ b]
  have hξn : (inner ℂ ξ ξ).re = ‖χ‖ ^ 2 + p ^ 2 := by
    rw [re_inner_self', hξdef, norm_add_sq (𝕜 := ℂ), inner_smul_right, norm_smul, hψ]
    have h0 : inner ℂ χ ψ = 0 := by rw [← inner_conj_symm, hψχ, map_zero]
    rw [h0, mul_zero, map_zero, mul_zero, add_zero, mul_one, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  have hG : ∀ i j, (inner ℂ (plc (e i) ψ A) (plc (e j) ψ A)).re =
      if i = j then p else ‖χ‖ ^ 2 + p ^ 2 := by
    intro i j
    split_ifs with hij
    · subst hij
      rw [inner_plc_unit _ ψ hψ, re_inner_self', hp]
    · obtain ⟨c, ⟨hci, hcj⟩, huniqc⟩ := he.2 i j hij
      obtain ⟨a, ha⟩ := hci
      obtain ⟨a', ha'⟩ := hcj
      have huniq' : ∀ b, e j b ∈ Set.range (e i) → b = a' := by
        intro b hb
        have : e j b = c := huniqc (e j b) ⟨hb, ⟨b, rfl⟩⟩
        exact (e j).injective (this.trans ha'.symm)
      rw [cross_term (e j) (e i) ψ hψ a' a (ha'.trans ha.symm) huniq' A ξ (hξ a') (hξ a), hξn]
  -- the vector z and the average T
  set z : Ell2 (Fin N → ι) := tpow N ψ with hzdef
  have hz : ‖z‖ = 1 := norm_tpow N ψ hψ
  set S : Ell2 (Fin N → ι) := ∑ i, plc (e i) ψ A with hSdef
  have hTz : overlapAvg e K z = ((m : ℂ)⁻¹) • S := by
    simp only [overlapAvg, ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply, hSdef]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    exact proj_placeK_tpow (e i) K ψ
  have hSz : (inner ℂ S z).re = m * p := by
    rw [hSdef, sum_inner, Complex.re_sum]
    have : ∀ i, (inner ℂ (plc (e i) ψ A) z).re = p := by
      intro i
      rw [hzdef, tpow_eq_plc (e i) ψ, inner_plc_unit _ ψ hψ, hAt]
    simp [this]
  have hSS : (inner ℂ S S).re = m * (m * (‖χ‖ ^ 2 + p ^ 2) + (p - (‖χ‖ ^ 2 + p ^ 2))) := by
    rw [hSdef, sum_inner, Complex.re_sum]
    simp only [inner_sum, Complex.re_sum, hG, sum_ite_const]
    simp <;> ring
  -- self-adjointness
  have hT : IsSelfAdjoint (overlapAvg e K) := by
    unfold overlapAvg
    refine IsSelfAdjoint.smul ?_ (isSelfAdjoint_sum _ (fun i _ => isSelfAdjoint_starProjection _))
    simp [IsSelfAdjoint]
  have hm1 : (1 : ℝ) < m := by exact_mod_cast hm
  have hβ1 : β < 1 := by
    have : ((m : ℝ) - 1) / m < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have hsp := spec_ineq (overlapAvg e K) hT β hβ0 hβ1 hspec z
  set T := overlapAvg e K with hTdef
  have e1 : ((((β : ℂ) • (1 : Ell2 (Fin N → ι) →L[ℂ] Ell2 (Fin N → ι))) - T) * (1 - T)) z =
      (β : ℂ) • z - (β : ℂ) • T z - T z + T (T z) := by
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, map_sub, smul_sub]
    abel
  have hsymT : inner ℂ (T (T z)) z = inner ℂ (T z) (T z) := hT.isSymmetric (T z) z
  rw [e1, inner_add_left, inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left,
    hsymT] at hsp
  have hcm : (starRingEnd ℂ) (β : ℂ) = (β : ℂ) := Complex.conj_ofReal β
  rw [hcm] at hsp
  simp only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul] at hsp
  rw [re_inner_self', re_inner_self', hz] at hsp
  have hTzz : (inner ℂ (T z) z).re = p := by
    rw [hTz, inner_smul_left]
    have : (starRingEnd ℂ) ((m : ℂ)⁻¹) = (((m : ℝ)⁻¹ : ℝ) : ℂ) := by simp
    rw [this, Complex.re_ofReal_mul, hSz]
    field_simp
  have hTzn : ‖T z‖ ^ 2 = ((m : ℝ)⁻¹) ^ 2 * (m * (m * (‖χ‖ ^ 2 + p ^ 2) + (p - (‖χ‖ ^ 2 + p ^ 2)))) := by
    rw [hTz, norm_smul, mul_pow, ← hSS, re_inner_self']
    simp
  rw [hTzz, hTzn] at hsp
  rw [hR]
  exact final_alg (m : ℝ) β p (‖χ‖ ^ 2) hm1 (by linarith)

theorem sphereGrad_unique {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (f : E → ℝ)
    (ψ w w' : E) (hψ : ‖ψ‖ = 1) (hw : IsSphereGrad f ψ w) (hw' : IsSphereGrad f ψ w') :
    w = w' := by
  by_contra hne
  have hd : w - w' ≠ 0 := sub_ne_zero.2 hne
  have hdn : 0 < ‖w - w'‖ := norm_pos_iff.2 hd
  set u : E := ((‖w - w'‖⁻¹ : ℝ) : ℂ) • (w - w') with hudef
  have hu1 : ‖u‖ = 1 := by
    rw [hudef, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ hdn.ne']
  have hψu : (inner ℂ ψ u).re = 0 := by
    rw [hudef, inner_smul_right, inner_sub_right, Complex.re_ofReal_mul, Complex.sub_re, hw.1,
      hw'.1]
    ring
  set γ : ℝ → E := fun t => ((Real.cos t : ℝ) : ℂ) • ψ + ((Real.sin t : ℝ) : ℂ) • u with hγdef
  have hγ1 : ∀ t, ‖γ t‖ = 1 := by
    intro t
    have h2 : ‖γ t‖ ^ 2 = 1 := by
      rw [hγdef]
      simp only
      rw [norm_add_sq (𝕜 := ℂ), norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        Complex.norm_real, Complex.norm_real, hψ, hu1, Complex.conj_ofReal]
      have hre : RCLike.re (((Real.cos t : ℝ) : ℂ) * (((Real.sin t : ℝ) : ℂ) * inner ℂ ψ u)) = 0 := by
        rw [← mul_assoc, ← Complex.ofReal_mul]
        show ((((Real.cos t * Real.sin t : ℝ)) : ℂ) * inner ℂ ψ u).re = 0
        rw [Complex.re_ofReal_mul, hψu, mul_zero]
      rw [hre, Real.norm_eq_abs, Real.norm_eq_abs]
      have := Real.cos_sq_add_sin_sq t
      nlinarith [sq_abs (Real.cos t), sq_abs (Real.sin t)]
    have h3 : 0 ≤ ‖γ t‖ := norm_nonneg _
    nlinarith
  have hγ0 : γ 0 = ψ := by simp [hγdef]
  have hγd : HasDerivAt γ u 0 := by
    have h1 : HasDerivAt (fun t : ℝ => ((Real.cos t : ℝ) : ℂ)) (((-Real.sin 0 : ℝ) : ℂ)) 0 :=
      (Real.hasDerivAt_cos 0).ofReal_comp
    have h2 : HasDerivAt (fun t : ℝ => ((Real.sin t : ℝ) : ℂ)) (((Real.cos 0 : ℝ) : ℂ)) 0 :=
      (Real.hasDerivAt_sin 0).ofReal_comp
    have h3 := (h1.smul_const ψ).add (h2.smul_const u)
    have h4 : ((-Real.sin 0 : ℝ) : ℂ) • ψ + ((Real.cos 0 : ℝ) : ℂ) • u = u := by simp
    rw [h4] at h3
    exact h3
  have h1 := hw.2 γ u hγ1 hγ0 hγd
  have h2 := hw'.2 γ u hγ1 hγ0 hγd
  have h12 := h1.unique h2
  have hdu : (inner ℂ (w - w') u).re = 0 := by
    rw [inner_sub_left, Complex.sub_re, h12, sub_self]
  rw [hudef, inner_smul_right, Complex.re_ofReal_mul, re_inner_self'] at hdu
  have : ‖w - w'‖⁻¹ * ‖w - w'‖ ^ 2 = ‖w - w'‖ := by field_simp
  rw [this] at hdu
  exact hdn.ne' hdu

end W3D5

open GaussFlowTest
open GaussTesting Asymptotics

theorem solution {ι : Type*} (q N m : ℕ) (hq : 1 ≤ q) (hm : 2 ≤ m)
    (e : Fin m → (Fin q ↪ Fin N)) (he : IsOverlappingBlocks e)
    (K : ClosedSubmodule ℂ (Ell2 (Fin q → ι))) (hK : PermInvariant K)
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ : β < ((m : ℝ) - 1) / m) (hspec : SpecGap (overlapAvg e K) β)
    (ψ : Ell2 ι) (hψ : ‖ψ‖ = 1) :
    ∀ χ : Ell2 ι, IsChi K ψ χ →
      rejProb K ψ * ((1 - (m : ℝ) / ((m : ℝ) - 1) * β) - rejProb K ψ) ≤ ‖χ‖ ^ 2 ∧
        ∀ w : Ell2 ι, IsSphereGrad (rejProb K) ψ w →
          4 * (q : ℝ) ^ 2 * (rejProb K ψ * ((1 - (m : ℝ) / ((m : ℝ) - 1) * β) - rejProb K ψ)) ≤
            ‖w‖ ^ 2 := by
  intro χ hχ
  obtain ⟨-, hD1⟩ := lemma_D_1 q hq K hK ψ hψ
  obtain ⟨hψχ, hgrad⟩ := hD1 χ hχ
  have main := W3D5.main_ineq hq hm e he K hK β hβ0 hβ hspec ψ hψ χ hχ hψχ
  refine ⟨main, fun w hw => ?_⟩
  have hw_eq : w = (-(2 * (q : ℂ))) • χ := W3D5.sphereGrad_unique _ ψ w _ hψ hw hgrad
  have hnorm : ‖w‖ ^ 2 = 4 * (q : ℝ) ^ 2 * ‖χ‖ ^ 2 := by
    rw [hw_eq, norm_smul, mul_pow, norm_neg, norm_mul]
    simp only [Complex.norm_ofNat, Complex.norm_natCast]
    ring
  rw [hnorm]
  exact mul_le_mul_of_nonneg_left main (by positivity)
