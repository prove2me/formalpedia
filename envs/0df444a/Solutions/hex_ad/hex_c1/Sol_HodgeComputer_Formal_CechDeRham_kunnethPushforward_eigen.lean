-- Prove2me | solution 1 for HodgeComputer.Formal.CechDeRham.kunnethPushforward_eigen
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:42:10.857151+00:00
-- url     : https://prove2.me/submissions/f8602e93-ecda-4fd9-a2d5-925f9f3df75b

import Definitions.hex_82.hex_9b.Def_HodgeComputerFormal_CechDeRham_KunnethPushforward1

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace TensorProduct

namespace HodgeComputer.CechDeRham

universe u

section IdHelper

variable {K : Type u} [Field K]

private lemma H_dR_pullback_eq_id_of_eq_id {Z : Scheme.{u}} [Z.IsSeparated]
    {sZ : Z ⟶ Spec (CommRingCat.of K)} {f : Z ⟶ Z} (hf : f = 𝟙 Z) (hfs : f ≫ sZ = sZ)
    (hZ : Nonempty (FinAffineCover Z)) (n : ℤ) :
    H_dR_pullback hfs hZ hZ n = LinearMap.id := by
  subst hf
  exact H_dR_pullback_id sZ hZ n

end IdHelper

section EigenspaceAndDual

variable {K : Type u} [Field K]

/-- Basis coordinate extraction on `V ⊗_K W` over a field `K`: every tensor decomposes as a
finite sum `∑ i ∈ S, b i ⊗ₜ proj_i t` with `proj_i t = 0` outside `S`. -/
private lemma exists_finset_tensor_basis_repr {V W : Type u}
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (t : V ⊗[K] W) :
    let b := Module.Basis.ofVectorSpace K V
    let proj : Module.Basis.ofVectorSpaceIndex K V → (V ⊗[K] W →ₗ[K] W) :=
      fun i => (TensorProduct.lid K W).toLinearMap ∘ₗ (b.coord i).rTensor W
    ∃ S : Finset (Module.Basis.ofVectorSpaceIndex K V),
      (∀ i ∉ S, proj i t = 0) ∧ t = ∑ i ∈ S, b i ⊗ₜ[K] proj i t := by
  classical
  let b := Module.Basis.ofVectorSpace K V
  let proj : Module.Basis.ofVectorSpaceIndex K V → (V ⊗[K] W →ₗ[K] W) :=
    fun i => (TensorProduct.lid K W).toLinearMap ∘ₗ (b.coord i).rTensor W
  induction t using TensorProduct.inductionOn with
  | tmul v w =>
    refine ⟨(b.repr v).support, fun i hi => ?_, ?_⟩
    · simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, Module.Basis.coord_apply,
        LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul]
      rw [Finsupp.notMem_support_iff.mp hi, zero_smul]
    · have hv_eq : ∑ i ∈ (b.repr v).support, b.repr v i • b i = v := by
        simpa [Finsupp.linearCombination_apply, Finsupp.sum] using b.linearCombination_repr v
      calc v ⊗ₜ[K] w
          = (∑ i ∈ (b.repr v).support, b.repr v i • b i) ⊗ₜ[K] w := by rw [hv_eq]
        _ = ∑ i ∈ (b.repr v).support, (b.repr v i • b i) ⊗ₜ[K] w := TensorProduct.sum_tmul _ _ _
        _ = ∑ i ∈ (b.repr v).support, b i ⊗ₜ[K] proj i (v ⊗ₜ[K] w) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [proj, LinearMap.comp_apply, LinearMap.rTensor_tmul, Module.Basis.coord_apply,
            LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul, TensorProduct.smul_tmul]
  | add t₁ t₂ h1 h2 =>
    obtain ⟨S₁, hS₁_out, hS₁_eq⟩ := h1
    obtain ⟨S₂, hS₂_out, hS₂_eq⟩ := h2
    refine ⟨S₁ ∪ S₂, fun i hi => ?_, ?_⟩
    · rw [Finset.mem_union, not_or] at hi
      rw [map_add, hS₁_out i hi.1, hS₂_out i hi.2, add_zero]
    · have e1 : ∑ i ∈ S₁ ∪ S₂, b i ⊗ₜ[K] proj i t₁ = ∑ i ∈ S₁, b i ⊗ₜ[K] proj i t₁ :=
        (Finset.sum_subset Finset.subset_union_left fun i _ hi => by
          rw [hS₁_out i hi, TensorProduct.tmul_zero]).symm
      have e2 : ∑ i ∈ S₁ ∪ S₂, b i ⊗ₜ[K] proj i t₂ = ∑ i ∈ S₂, b i ⊗ₜ[K] proj i t₂ :=
        (Finset.sum_subset Finset.subset_union_right fun i _ hi => by
          rw [hS₂_out i hi, TensorProduct.tmul_zero]).symm
      calc t₁ + t₂
          = (∑ i ∈ S₁ ∪ S₂, b i ⊗ₜ[K] proj i t₁) + (∑ i ∈ S₁ ∪ S₂, b i ⊗ₜ[K] proj i t₂) := by
            rw [e1, e2, ← hS₁_eq, ← hS₂_eq]
        _ = ∑ i ∈ S₁ ∪ S₂, (b i ⊗ₜ[K] proj i t₁ + b i ⊗ₜ[K] proj i t₂) :=
            Finset.sum_add_distrib.symm
        _ = ∑ i ∈ S₁ ∪ S₂, b i ⊗ₜ[K] proj i (t₁ + t₂) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_add, TensorProduct.tmul_add]

private lemma map_id_comp_coord_proj {V W W' : Type u}
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W']
    (ℓ : V →ₗ[K] K) (r : W →ₗ[K] W') (t : V ⊗[K] W) :
    r ((TensorProduct.lid K W) (ℓ.rTensor W t)) =
      (TensorProduct.lid K W') (ℓ.rTensor W' (TensorProduct.map LinearMap.id r t)) := by
  induction t using TensorProduct.inductionOn with
  | tmul v w =>
    simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, TensorProduct.map_tmul,
      LinearMap.id_apply, map_smul]
  | add t₁ t₂ h1 h2 => simp only [map_add, h1, h2]

/-- **Dual Extraction over a Field `K`:**
If `t : V ⊗_K W` is nonzero and `(id ⊗ r) t = 0`, then `r` has a nonzero kernel element! -/
theorem exists_ker_ne_zero_of_tensor_vanish {V W W' : Type u}
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W']
    (r : W →ₗ[K] W') (t : V ⊗[K] W) (ht : t ≠ 0)
    (h0 : TensorProduct.map LinearMap.id r t = 0) :
    ∃ w : W, w ≠ 0 ∧ r w = 0 := by
  let b := Module.Basis.ofVectorSpace K V
  let proj : Module.Basis.ofVectorSpaceIndex K V → (V ⊗[K] W →ₗ[K] W) :=
    fun i => (TensorProduct.lid K W).toLinearMap ∘ₗ (b.coord i).rTensor W
  obtain ⟨S, _, hS_eq⟩ := exists_finset_tensor_basis_repr (K := K) t
  have hex : ∃ i ∈ S, proj i t ≠ 0 := by
    by_contra hall
    push Not at hall
    apply ht
    rw [hS_eq]
    exact Finset.sum_eq_zero fun i hi => by rw [hall i hi, TensorProduct.tmul_zero]
  obtain ⟨i, _, hi_ne⟩ := hex
  refine ⟨proj i t, hi_ne, ?_⟩
  change r ((TensorProduct.lid K W) ((b.coord i).rTensor W t)) = 0
  rw [map_id_comp_coord_proj, h0, map_zero, map_zero]

/-- If every coordinate projection of `t : V ⊗_K W` lies in a submodule `M ≤ W`, then `t` lies in
`range (TensorProduct.map id M.subtype)`. -/
private lemma tensor_mem_range_subtype_of_proj {V W : Type u}
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (M : Submodule K W) (t : V ⊗[K] W)
    (hmem : ∀ ℓ : V →ₗ[K] K, (TensorProduct.lid K W) (ℓ.rTensor W t) ∈ M) :
    t ∈ LinearMap.range (TensorProduct.map (LinearMap.id : V →ₗ[K] V) M.subtype) := by
  let b := Module.Basis.ofVectorSpace K V
  let proj : Module.Basis.ofVectorSpaceIndex K V → (V ⊗[K] W →ₗ[K] W) :=
    fun i => (TensorProduct.lid K W).toLinearMap ∘ₗ (b.coord i).rTensor W
  obtain ⟨S, _, hS_eq⟩ := exists_finset_tensor_basis_repr (K := K) t
  refine ⟨∑ i ∈ S, b i ⊗ₜ[K] (⟨proj i t, hmem (b.coord i)⟩ : M), ?_⟩
  rw [map_sum]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans hS_eq.symm
  rw [TensorProduct.map_tmul, LinearMap.id_apply, Submodule.coe_subtype]

/-- Pure linear-algebraic eigenspace lemma: if `(id ⊗ T) t = lam • t` and `ker(T - lam • id)` is
`Subsingleton`, then `t = 0`. -/
private lemma tensor_eq_zero_of_eigenvalue {V W : Type u}
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (T : W →ₗ[K] W) (lam : K)
    (hsub : Subsingleton (LinearMap.ker (T - lam • LinearMap.id)))
    (t : V ⊗[K] W) (ht : TensorProduct.map LinearMap.id T t = lam • t) :
    t = 0 := by
  by_contra hne
  have hmap : TensorProduct.map (LinearMap.id : V →ₗ[K] V) (T - lam • LinearMap.id) =
      TensorProduct.map LinearMap.id T - lam • LinearMap.id :=
    TensorProduct.ext' fun v w => by
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, TensorProduct.tmul_sub, TensorProduct.tmul_smul]
  have h0 : TensorProduct.map LinearMap.id (T - lam • LinearMap.id) t = 0 := by
    rw [hmap, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, ht, sub_self]
  obtain ⟨w, hw_ne, hw_ker⟩ := exists_ker_ne_zero_of_tensor_vanish (T - lam • LinearMap.id) t hne h0
  have h0' : (⟨w, hw_ker⟩ : LinearMap.ker (T - lam • LinearMap.id)) = 0 :=
    @Subsingleton.elim _ hsub _ _
  exact hw_ne (congrArg Subtype.val h0')

/-- **Künneth Eigenspace Collapse (Single Endomorphism):**
Given `ω : Y ⟶ Y` lifted to `Hω : KProdHom D D` with `Hω.fX = 𝟙 X`, `Hω.fY = ω`, if the
`lam`-eigenspace of `ω^*` on `H^q_dR(Y)` vanishes for all `q ≠ q₀` (`q₀ ≤ n`), then for any
`lam`-eigenvector `z ∈ H^n_dR(P)` of `Hω.fP^*`:
(a) every `(p, q)` Künneth component of `z` with `q ≠ q₀` is `0`, and
(b) the `(n - q₀, q₀)` component lies in `range (id ⊗ ker(ω^* - lam • id).subtype)`. -/
theorem kunneth_eigenspace_collapse {X Y P : Scheme.{u}}
    [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {sP : P ⟶ Spec (CommRingCat.of K)}
    (D : KProdData sX sY sP) (hX : Nonempty (FinAffineCover X))
    (hY : Nonempty (FinAffineCover Y)) (hP : Nonempty (FinAffineCover P))
    {ω : Y ⟶ Y} (hω : ω ≫ sY = sY) (Hω : KProdHom D D)
    (hHωX : Hω.fX = 𝟙 X) (hHωY : Hω.fY = ω)
    (lam : K) (n q₀ : ℕ) (hq₀ : q₀ ≤ n)
    (hvan : ∀ q : ℕ, q ≠ q₀ →
      Subsingleton (LinearMap.ker (H_dR_pullback hω hY hY (Int.ofNat q) - lam • LinearMap.id)))
    (z : H_dR sP hP (Int.ofNat n))
    (hz : H_dR_pullback Hω.hP hP hP (Int.ofNat n) z = lam • z) :
    (∀ (p q : ℕ) (h : p + q = n), q ≠ q₀ →
      HdRTensor.proj sX hX sY hY p q h ((H_dR_kunnethEquiv D hX hY hP n).symm z) = 0) ∧
    HdRTensor.proj sX hX sY hY (n - q₀) q₀ (by omega) ((H_dR_kunnethEquiv D hX hY hP n).symm z) ∈
      LinearMap.range (TensorProduct.map
        (LinearMap.id : H_dR sX hX (Int.ofNat (n - q₀)) →ₗ[K] H_dR sX hX (Int.ofNat (n - q₀)))
        (LinearMap.ker (H_dR_pullback hω hY hY (Int.ofNat q₀) - lam • LinearMap.id)).subtype) := by
  let t := (H_dR_kunnethEquiv D hX hY hP n).symm z
  have hzeq : z = H_dR_kunnethMap D hX hY hP n t :=
    ((H_dR_kunnethEquiv D hX hY hP n).apply_symm_apply z).symm
  have hXid : ∀ p : ℕ, H_dR_pullback Hω.hX hX hX (Int.ofNat p) = LinearMap.id :=
    fun p => H_dR_pullback_eq_id_of_eq_id hHωX Hω.hX hX (Int.ofNat p)
  have hYeq : ∀ q : ℕ, H_dR_pullback Hω.hY hY hY (Int.ofNat q) =
      H_dR_pullback hω hY hY (Int.ofNat q) := fun q => by
    have haux : ∀ (g : Y ⟶ Y) (hg : g = ω) (hgs : g ≫ sY = sY),
        H_dR_pullback hgs hY hY (Int.ofNat q) = H_dR_pullback hω hY hY (Int.ofNat q) := by
      intro g hg hgs; subst hg; rfl
    exact haux Hω.fY hHωY Hω.hY
  have heigen_all : ∀ (p q : ℕ) (h : p + q = n),
      TensorProduct.map LinearMap.id (H_dR_pullback hω hY hY (Int.ofNat q)) (t p q ⟨h⟩) =
        lam • t p q ⟨h⟩ := by
    have hnat := H_dR_kunnethMap_natural_apply Hω hX hY hP hX hY hP n t
    rw [← hzeq, hz, hzeq, ← map_smul] at hnat
    have ht_eq := (H_dR_kunnethMap_bijective D hX hY hP n).1 hnat
    intro p q h
    have hpt := congrFun (congrFun (congrFun ht_eq p) q) ⟨h⟩
    rw [hXid p, hYeq q] at hpt
    exact hpt.symm
  refine ⟨fun p q h hne => tensor_eq_zero_of_eigenvalue _ lam (hvan q hne) _ (heigen_all p q h), ?_⟩
  refine tensor_mem_range_subtype_of_proj _ _ fun ℓ => ?_
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
  change (H_dR_pullback hω hY hY (Int.ofNat q₀))
      ((TensorProduct.lid K _) (ℓ.rTensor _ (t (n - q₀) q₀ ⟨by omega⟩))) =
    lam • (TensorProduct.lid K _) (ℓ.rTensor _ (t (n - q₀) q₀ ⟨by omega⟩))
  rw [map_id_comp_coord_proj, heigen_all (n - q₀) q₀ (by omega), map_smul, map_smul]

/-- **Künneth Eigenspace Collapse (Two Commuting Endomorphisms):**
Given `ω, σ : Y ⟶ Y` lifted to `Hω, Hσ : KProdHom D D` acting as `𝟙 X` on `X`, if the joint
`(lam, mu)`-eigenspace `ker(ω^* - lam) ⊓ ker(σ^* - mu)` on `H^q_dR(Y)` vanishes for all `q ≠ q₀`
(`q₀ ≤ n`), then for any joint `(lam, mu)`-eigenvector `z ∈ H^n_dR(P)`:
(a) every `(p, q)` Künneth component of `z` with `q ≠ q₀` is `0`, and
(b) the `(n - q₀, q₀)` component lies in
    `range (id ⊗ (ker(ω^* - lam) ⊓ ker(σ^* - mu)).subtype)`. -/
theorem kunneth_bi_eigenspace_collapse {X Y P : Scheme.{u}}
    [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {sP : P ⟶ Spec (CommRingCat.of K)}
    (D : KProdData sX sY sP) (hX : Nonempty (FinAffineCover X))
    (hY : Nonempty (FinAffineCover Y)) (hP : Nonempty (FinAffineCover P))
    {ω σ : Y ⟶ Y} (hω : ω ≫ sY = sY) (hσ : σ ≫ sY = sY)
    (Hω Hσ : KProdHom D D)
    (hHωX : Hω.fX = 𝟙 X) (hHωY : Hω.fY = ω)
    (hHσX : Hσ.fX = 𝟙 X) (hHσY : Hσ.fY = σ)
    (lam mu : K) (n q₀ : ℕ) (hq₀ : q₀ ≤ n)
    (hvan : ∀ q : ℕ, q ≠ q₀ →
      Subsingleton
        ↥(LinearMap.ker (H_dR_pullback hω hY hY (Int.ofNat q) - lam • LinearMap.id) ⊓
          LinearMap.ker (H_dR_pullback hσ hY hY (Int.ofNat q) - mu • LinearMap.id)))
    (z : H_dR sP hP (Int.ofNat n))
    (hzω : H_dR_pullback Hω.hP hP hP (Int.ofNat n) z = lam • z)
    (hzσ : H_dR_pullback Hσ.hP hP hP (Int.ofNat n) z = mu • z) :
    (∀ (p q : ℕ) (h : p + q = n), q ≠ q₀ →
      HdRTensor.proj sX hX sY hY p q h ((H_dR_kunnethEquiv D hX hY hP n).symm z) = 0) ∧
    HdRTensor.proj sX hX sY hY (n - q₀) q₀ (by omega) ((H_dR_kunnethEquiv D hX hY hP n).symm z) ∈
      LinearMap.range (TensorProduct.map
        (LinearMap.id : H_dR sX hX (Int.ofNat (n - q₀)) →ₗ[K] H_dR sX hX (Int.ofNat (n - q₀)))
        (LinearMap.ker (H_dR_pullback hω hY hY (Int.ofNat q₀) - lam • LinearMap.id) ⊓
          LinearMap.ker (H_dR_pullback hσ hY hY (Int.ofNat q₀) - mu • LinearMap.id)).subtype) := by
  let t := (H_dR_kunnethEquiv D hX hY hP n).symm z
  have hzeq : z = H_dR_kunnethMap D hX hY hP n t :=
    ((H_dR_kunnethEquiv D hX hY hP n).apply_symm_apply z).symm
  have heigen_of : ∀ {τ : Y ⟶ Y} (hτ : τ ≫ sY = sY) (Hτ : KProdHom D D)
      (_ : Hτ.fX = 𝟙 X) (_ : Hτ.fY = τ) (c : K)
      (_ : H_dR_pullback Hτ.hP hP hP (Int.ofNat n) z = c • z)
      (p q : ℕ) (h : p + q = n),
      TensorProduct.map LinearMap.id (H_dR_pullback hτ hY hY (Int.ofNat q)) (t p q ⟨h⟩) =
        c • t p q ⟨h⟩ := by
    intro τ hτ Hτ hX' hY' c hz' p q h
    have hXid : H_dR_pullback Hτ.hX hX hX (Int.ofNat p) = LinearMap.id :=
      H_dR_pullback_eq_id_of_eq_id hX' Hτ.hX hX (Int.ofNat p)
    have hYeq : H_dR_pullback Hτ.hY hY hY (Int.ofNat q) =
        H_dR_pullback hτ hY hY (Int.ofNat q) := by
      have haux : ∀ (g : Y ⟶ Y) (hg : g = τ) (hgs : g ≫ sY = sY),
          H_dR_pullback hgs hY hY (Int.ofNat q) = H_dR_pullback hτ hY hY (Int.ofNat q) := by
        intro g hg hgs; subst hg; rfl
      exact haux Hτ.fY hY' Hτ.hY
    have hnat := H_dR_kunnethMap_natural_apply Hτ hX hY hP hX hY hP n t
    rw [← hzeq, hz', hzeq, ← map_smul] at hnat
    have ht_eq := (H_dR_kunnethMap_bijective D hX hY hP n).1 hnat
    have hpt := congrFun (congrFun (congrFun ht_eq p) q) ⟨h⟩
    rw [hXid, hYeq] at hpt
    exact hpt.symm
  have hω_all := heigen_of hω Hω hHωX hHωY lam hzω
  have hσ_all := heigen_of hσ Hσ hHσX hHσY mu hzσ
  constructor
  · intro p q h hne
    obtain ⟨S, _, hS_eq⟩ := exists_finset_tensor_basis_repr (K := K) (t p q ⟨h⟩)
    change t p q ⟨h⟩ = 0
    rw [hS_eq]
    refine Finset.sum_eq_zero fun i _ => ?_
    let b := Module.Basis.ofVectorSpace K (H_dR sX hX (Int.ofNat p))
    let w := (TensorProduct.lid K _) ((b.coord i).rTensor _ (t p q ⟨h⟩))
    have hwω : w ∈ LinearMap.ker (H_dR_pullback hω hY hY (Int.ofNat q) - lam • LinearMap.id) := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        sub_eq_zero, map_id_comp_coord_proj, hω_all p q h, map_smul, map_smul]
    have hwσ : w ∈ LinearMap.ker (H_dR_pullback hσ hY hY (Int.ofNat q) - mu • LinearMap.id) := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        sub_eq_zero, map_id_comp_coord_proj, hσ_all p q h, map_smul, map_smul]
    have hw0 : w = 0 := congrArg Subtype.val
      (@Subsingleton.elim _ (hvan q hne) ⟨w, ⟨hwω, hwσ⟩⟩ 0)
    change b i ⊗ₜ[K] w = 0
    rw [hw0, TensorProduct.tmul_zero]
  · refine tensor_mem_range_subtype_of_proj _ _ fun ℓ => ⟨?_, ?_⟩
    · change (TensorProduct.lid K _) (ℓ.rTensor _ (t (n - q₀) q₀ ⟨by omega⟩)) ∈
        LinearMap.ker (H_dR_pullback hω hY hY (Int.ofNat q₀) - lam • LinearMap.id)
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        sub_eq_zero, map_id_comp_coord_proj, hω_all (n - q₀) q₀ (by omega), map_smul, map_smul]
    · change (TensorProduct.lid K _) (ℓ.rTensor _ (t (n - q₀) q₀ ⟨by omega⟩)) ∈
        LinearMap.ker (H_dR_pullback hσ hY hY (Int.ofNat q₀) - mu • LinearMap.id)
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        sub_eq_zero, map_id_comp_coord_proj, hσ_all (n - q₀) q₀ (by omega), map_smul, map_smul]

end EigenspaceAndDual

end HodgeComputer.CechDeRham

end

universe u

theorem solution : HodgeComputer.CechDeRham.KunnethEigenspaceBundle.{u} where
  exists_ker_ne_zero_of_tensor_vanish := @HodgeComputer.CechDeRham.exists_ker_ne_zero_of_tensor_vanish.{u}
  kunneth_eigenspace_collapse := @HodgeComputer.CechDeRham.kunneth_eigenspace_collapse.{u}
  kunneth_bi_eigenspace_collapse := @HodgeComputer.CechDeRham.kunneth_bi_eigenspace_collapse.{u}
