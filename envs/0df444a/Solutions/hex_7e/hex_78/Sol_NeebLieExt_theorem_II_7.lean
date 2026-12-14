-- Prove2me | solution 1 for NeebLieExt.theorem_II_7
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:52:21.886265+00:00
-- url     : https://prove2.me/submissions/d07ded8f-7e22-47f6-8f5d-368b93068246

import Mathlib
import Definitions.hex_76.hex_73.Def_NeebLieExt_IsTopLieAlgebra
import Definitions.hex_7d.hex_9c.Def_NeebLieExt_gaugeS
import Definitions.hex_f7.hex_2a.Def_NeebLieExt_IsFactorSystem
import Definitions.hex_82.hex_d8.Def_NeebLieExt_InZ2Center
import Definitions.hex_20.hex_3d.Def_NeebLieExt_IsTopSplitExt
import Definitions.hex_66.hex_b1.Def_NeebLieExt_ExtEquivModel
import Definitions.hex_c4.hex_f0.Def_NeebLieExt_HasKernel

universe u v w

open NeebLieExt

namespace P2M_7e78b560

section alg

variable {K : Type*} [CommRing K] {n : Type*} [LieRing n] [LieAlgebra K n]
  {g : Type*} [LieRing g] [LieAlgebra K g]

theorem jac_g (x y z : g) : ⁅⁅x, y⁆, z⁆ - ⁅⁅x, z⁆, y⁆ + ⁅⁅y, z⁆, x⁆ = 0 := by
  linear_combination (norm := abel) -leibniz_lie x y z + lie_skew ⁅x, z⁆ y - lie_skew ⁅y, z⁆ x

theorem isLinearMap_add' {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {f f' : M → N} (hf : IsLinearMap K f) (hf' : IsLinearMap K f') :
    IsLinearMap K (fun x => f x + f' x) :=
  ⟨fun a b => by rw [hf.map_add, hf'.map_add]; abel,
    fun c a => by rw [hf.map_smul, hf'.map_smul, smul_add]⟩

theorem isLinearMap_sub' {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {f f' : M → N} (hf : IsLinearMap K f) (hf' : IsLinearMap K f') :
    IsLinearMap K (fun x => f x - f' x) :=
  ⟨fun a b => by rw [hf.map_add, hf'.map_add]; abel,
    fun c a => by rw [hf.map_smul, hf'.map_smul, smul_sub]⟩

theorem dS2_add (S : g →ₗ[K] LieDerivation K n n) (ω β : g → g → n) (x y z : g) :
    dS2 S (ω + β) x y z = dS2 S ω x y z + dS2 S β x y z := by
  simp only [dS2, Pi.add_apply, map_add]
  abel

variable [TopologicalSpace n] [TopologicalSpace g]

theorem jac_γ (γ : g →L[K] n) (x y z : g) :
    γ ⁅⁅x, y⁆, z⁆ - γ ⁅⁅x, z⁆, y⁆ + γ ⁅⁅y, z⁆, x⁆ = 0 := by
  have h : γ (⁅⁅x, y⁆, z⁆ - ⁅⁅x, z⁆, y⁆ + ⁅⁅y, z⁆, x⁆) = 0 := by
    rw [jac_g, map_zero]
  simpa only [map_add, map_sub] using h

theorem gaugeS_apply (S : g →ₗ[K] LieDerivation K n n) (γ : g →L[K] n) (x : g) (m : n) :
    gaugeS S γ x m = S x m + ⁅γ x, m⁆ := by
  simp [gaugeS]

theorem cochain_add [IsTopologicalAddGroup n] {ω β : g → g → n} (hω : IsCochain2 K ω)
    (hβ : IsCochain2 K β) : IsCochain2 K (ω + β) := by
  obtain ⟨h1, h2, h3, h4⟩ := hω
  obtain ⟨k1, k2, k3, k4⟩ := hβ
  refine ⟨fun x => ?_, fun y => ?_, fun x => ?_, ?_⟩
  · exact isLinearMap_add' (h1 x) (k1 x)
  · exact isLinearMap_add' (h2 y) (k2 y)
  · simp [h3 x, k3 x]
  · exact h4.add k4

theorem cochain_sub [IsTopologicalAddGroup n] {ω β : g → g → n} (hω : IsCochain2 K ω)
    (hβ : IsCochain2 K β) : IsCochain2 K (ω - β) := by
  obtain ⟨h1, h2, h3, h4⟩ := hω
  obtain ⟨k1, k2, k3, k4⟩ := hβ
  refine ⟨fun x => ?_, fun y => ?_, fun x => ?_, ?_⟩
  · exact isLinearMap_sub' (h1 x) (k1 x)
  · exact isLinearMap_sub' (h2 y) (k2 y)
  · simp [h3 x, k3 x]
  · exact h4.sub k4

theorem contDer_gauge [IsTopologicalAddGroup n] [IsTopLieAlgebra n]
    {S : g →ₗ[K] LieDerivation K n n} (hS : IsContDerAction S) (γ : g →L[K] n) :
    IsContDerAction (gaugeS S γ) := by
  unfold IsContDerAction at hS ⊢
  simp only [gaugeS_apply]
  exact hS.add ((IsTopLieAlgebra.continuous_bracket (L := n)).comp
    ((γ.continuous.comp continuous_fst).prodMk continuous_snd))

theorem cochain_gauge [IsTopologicalAddGroup n] [IsTopLieAlgebra n] [IsTopLieAlgebra g]
    {S : g →ₗ[K] LieDerivation K n n} {ω : g → g → n}
    (hS : IsContDerAction S) (hω : IsCochain2 K ω) (γ : g →L[K] n) :
    IsCochain2 K (gaugeω S ω γ) := by
  obtain ⟨h1, h2, h3, h4⟩ := hω
  have hAR : ∀ x y y', ω x (y + y') = ω x y + ω x y' := fun x => (h1 x).map_add
  have hAL : ∀ x x' y, ω (x + x') y = ω x y + ω x' y := fun x x' y => (h2 y).map_add x x'
  have hSR : ∀ (c : K) x y, ω x (c • y) = c • ω x y := fun c x y => (h1 x).map_smul c y
  have hSL : ∀ (c : K) x y, ω (c • x) y = c • ω x y := fun c x y => (h2 y).map_smul c x
  refine ⟨fun x => ⟨fun y y' => ?_, fun c y => ?_⟩, fun y => ⟨fun x x' => ?_, fun c x => ?_⟩,
    fun x => ?_, ?_⟩
  · simp only [gaugeω, dS1, hAR, map_add, lie_add, LieDerivation.add_apply]
    abel
  · simp only [gaugeω, dS1, hSR, map_smul, lie_smul, LieDerivation.smul_apply, smul_add, smul_sub]
  · simp only [gaugeω, dS1, hAL, map_add, add_lie, LieDerivation.add_apply]
    abel
  · simp only [gaugeω, dS1, hSL, map_smul, smul_lie, LieDerivation.smul_apply, smul_add, smul_sub]
  · simp [gaugeω, dS1, h3 x]
  · have hγ := γ.continuous
    have hbn := IsTopLieAlgebra.continuous_bracket (L := n)
    have hbg := IsTopLieAlgebra.continuous_bracket (L := g)
    have c1 : Continuous fun p : g × g => S p.1 (γ p.2) :=
      hS.comp (continuous_fst.prodMk (hγ.comp continuous_snd))
    have c2 : Continuous fun p : g × g => S p.2 (γ p.1) :=
      hS.comp (continuous_snd.prodMk (hγ.comp continuous_fst))
    have c3 : Continuous fun p : g × g => γ ⁅p.1, p.2⁆ := hγ.comp hbg
    have c4 : Continuous fun p : g × g => ⁅γ p.1, γ p.2⁆ :=
      hbn.comp ((hγ.comp continuous_fst).prodMk (hγ.comp continuous_snd))
    simp only [gaugeω, dS1]
    exact (h4.add ((c1.sub c2).sub c3)).add c4

theorem curv_gauge (S : g →ₗ[K] LieDerivation K n n) (γ : g →L[K] n) (x y : g) (m : n) :
    curv (gaugeS S γ) x y m = curv S x y m + ⁅dS1 S γ x y + ⁅γ x, γ y⁆, m⁆ := by
  simp only [curv, dS1, gaugeS_apply]
  simp only [map_add, add_lie, sub_lie, lie_add, LieDerivation.apply_lie_eq_sub]
  linear_combination (norm := abel) lie_skew m (S x (γ y)) - lie_skew m (S y (γ x)) +
    leibniz_lie (γ x) (γ y) m

theorem curvEq_gauge {S : g →ₗ[K] LieDerivation K n n} {ω : g → g → n} (hc : CurvEqAd S ω)
    (γ : g →L[K] n) : CurvEqAd (gaugeS S γ) (gaugeω S ω γ) := by
  intro x y m
  simp only [curv_gauge, hc x y m, gaugeω, add_lie]
  abel

theorem gauge_inv {S : g →ₗ[K] LieDerivation K n n} {ω : g → g → n} (hc : CurvEqAd S ω)
    (γ : g →L[K] n) : dS2 (gaugeS S γ) (gaugeω S ω γ) = dS2 S ω := by
  have hc' : ∀ a b v, S a (S b v) - S b (S a v) - S ⁅a, b⁆ v = ⁅ω a b, v⁆ := hc
  funext x y z
  simp only [dS2, gaugeω, dS1, gaugeS_apply]
  simp only [map_add, map_sub, lie_add, lie_sub, LieDerivation.apply_lie_eq_sub]
  linear_combination (norm := abel) hc' x y (γ z) - hc' x z (γ y) + hc' y z (γ x) -
    lie_skew (γ z) (ω x y) + lie_skew (γ y) (ω x z) - lie_skew (γ x) (ω y z) + jac_γ γ x y z +
    lie_skew (γ x) (γ ⁅y, z⁆) - lie_skew (γ y) (γ ⁅x, z⁆) + lie_skew (γ z) (γ ⁅x, y⁆) +
    leibniz_lie (γ x) (γ y) (γ z) - lie_skew (γ z) ⁅γ x, γ y⁆

/-- Clause (B0). -/
theorem factor_gauge [IsTopologicalAddGroup n] [IsTopLieAlgebra n] [IsTopLieAlgebra g]
    {S : g →ₗ[K] LieDerivation K n n} {ω : g → g → n} (h : IsFactorSystem S ω)
    (γ : g →L[K] n) : IsFactorSystem (gaugeS S γ) (gaugeω S ω γ) := by
  obtain ⟨hS, hω, hc, hd⟩ := h
  refine ⟨contDer_gauge hS γ, cochain_gauge hS hω γ, curvEq_gauge hc γ, fun x y z => ?_⟩
  rw [gauge_inv hc γ]
  exact hd x y z

/-- Clause (B), in a form with only the vanishing `ω x 0 = 0` as hypothesis. -/
theorem modelEquiv_iff [IsTopologicalAddGroup n] (S S' : g →ₗ[K] LieDerivation K n n)
    (ω ω' : g → g → n) (hω : ∀ x, ω x 0 = 0) (hω' : ∀ x, ω' x 0 = 0) :
    ModelEquiv S ω S' ω' ↔ ∃ γ : g →L[K] n, S = gaugeS S' γ ∧ ω = gaugeω S' ω' γ := by
  constructor
  · rintro ⟨φ, h0, h2, hbr⟩
    let γ : g →L[K] n :=
      (ContinuousLinearMap.fst K n g).comp (φ.comp (ContinuousLinearMap.inr K n g))
    have hγ : ∀ x, γ x = (φ (0, x)).1 := fun x => rfl
    have hφ : ∀ a x, φ (a, x) = (a + γ x, x) := by
      intro a x
      have e : ((a, x) : n × g) = (a, 0) + (0, x) := by simp
      rw [e, map_add, h0]
      ext
      · simp [hγ]
      · simp [h2]
    refine ⟨γ, ?_, ?_⟩
    · ext x m
      have := congrArg Prod.fst (hbr (0, x) (m, 0))
      simp only [twistedBracket, hφ] at this
      simp [hω, hω'] at this
      rw [gaugeS_apply, this, add_comm]
    · funext x y
      have := congrArg Prod.fst (hbr (0, x) (0, y))
      simp only [twistedBracket, hφ] at this
      simp at this
      simp only [gaugeω, dS1]
      rw [eq_sub_of_add_eq this]
      abel
  · rintro ⟨γ, rfl, rfl⟩
    let φ : (n × g) →L[K] (n × g) :=
      { toFun := fun p => (p.1 + γ p.2, p.2)
        map_add' := fun p p' => by
          ext
          · simp only [Prod.fst_add, Prod.snd_add, map_add]
            abel
          · simp
        map_smul' := fun c p => by
          ext
          · simp [smul_add]
          · simp
        cont := (continuous_fst.add (γ.continuous.comp continuous_snd)).prodMk continuous_snd }
    have hφ : ∀ p, φ p = (p.1 + γ p.2, p.2) := fun p => rfl
    refine ⟨φ, fun a => ?_, fun p => ?_, fun p p' => ?_⟩
    · rw [hφ]
      simp
    · rw [hφ]
    · obtain ⟨a, x⟩ := p
      obtain ⟨b, y⟩ := p'
      simp only [hφ, twistedBracket]
      ext
      · simp only [gaugeω, dS1, gaugeS_apply, map_add, lie_add, add_lie]
        rw [← lie_skew (γ y) a]
        abel
      · rfl

end alg

section ext

/-- A continuous linear left inverse of `ι`, from the topological splitting. -/
theorem exists_proj {K : Type*} [CommRing K] {n g E : Type*}
    [LieRing n] [LieAlgebra K n] [TopologicalSpace n]
    [LieRing g] [LieAlgebra K g] [TopologicalSpace g]
    [LieRing E] [LieAlgebra K E] [TopologicalSpace E]
    (ι : n →ₗ⁅K⁆ E) (q : E →ₗ⁅K⁆ g) (hext : IsTopSplitExt ι q) :
    ∃ πL : E →ₗ[K] n, Continuous πL ∧ ∀ a, πL (ι a) = a := by
  obtain ⟨-, -, -, -, σ, -, hH⟩ := hext
  let H := IsHomeomorph.homeomorph _ hH
  have hHap : ∀ p, H p = ι p.1 + σ p.2 := fun p => rfl
  have hsym : ∀ e, ι (H.symm e).1 + σ (H.symm e).2 = e := fun e =>
    (hHap (H.symm e)).symm.trans (H.apply_symm_apply e)
  have hsym2 : ∀ p, H.symm (ι p.1 + σ p.2) = p := fun p =>
    (congrArg H.symm (hHap p).symm).trans (H.symm_apply_apply p)
  have hadd : ∀ e e', H.symm (e + e') = H.symm e + H.symm e' := by
    intro e e'
    apply H.injective
    rw [H.apply_symm_apply, hHap]
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    linear_combination (norm := abel) -hsym e - hsym e'
  have hsmul : ∀ (c : K) e, H.symm (c • e) = c • H.symm e := by
    intro c e
    apply H.injective
    rw [H.apply_symm_apply, hHap]
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul]
    rw [← smul_add, hsym]
  let πL : E →ₗ[K] n :=
    { toFun := fun e => (H.symm e).1
      map_add' := fun e e' => by simp only [hadd, Prod.fst_add]
      map_smul' := fun c e => by simp only [hsmul, Prod.smul_fst, RingHom.id_apply] }
  have hπap : ∀ e, πL e = (H.symm e).1 := fun e => rfl
  have hπc : Continuous πL := continuous_fst.comp H.symm.continuous
  have hπι : ∀ a, πL (ι a) = a := by
    intro a
    have h := hsym2 (a, 0)
    simp only [map_zero, add_zero] at h
    rw [hπap, h]
  exact ⟨πL, hπc, hπι⟩

variable {K : Type*} [CommRing K] {n : Type*} [LieRing n] [LieAlgebra K n]
  {g : Type*} [LieRing g] [LieAlgebra K g] {E : Type*} [LieRing E] [LieAlgebra K E]
  [TopologicalSpace g] [TopologicalSpace E]

/-- The derivation `m ↦ π ⁅σ x, ι m⁆` of `n`. -/
def derOf (ι : n →ₗ⁅K⁆ E) (σ : g →L[K] E) (π : E →ₗ[K] n) (hinj : Function.Injective ι)
    (hS : ∀ x m, ι (π ⁅σ x, ι m⁆) = ⁅σ x, ι m⁆) (x : g) : LieDerivation K n n where
  toFun m := π ⁅σ x, ι m⁆
  map_add' a b := by simp only [map_add, lie_add]
  map_smul' c a := by simp only [map_smul, lie_smul, RingHom.id_apply]
  leibniz' a b := by
    show π ⁅σ x, ι ⁅a, b⁆⁆ = ⁅a, π ⁅σ x, ι b⁆⁆ - ⁅b, π ⁅σ x, ι a⁆⁆
    apply hinj
    rw [hS x ⁅a, b⁆]
    simp only [map_sub, LieHom.map_lie]
    rw [hS x b, hS x a]
    linear_combination (norm := abel) leibniz_lie (σ x) (ι a) (ι b) - lie_skew ⁅σ x, ι a⁆ (ι b)

theorem derOf_apply (ι : n →ₗ⁅K⁆ E) (σ : g →L[K] E) (π : E →ₗ[K] n)
    (hinj : Function.Injective ι) (hS : ∀ x m, ι (π ⁅σ x, ι m⁆) = ⁅σ x, ι m⁆) (x : g) (m : n) :
    derOf ι σ π hinj hS x m = π ⁅σ x, ι m⁆ := rfl

/-- The linear map `x ↦ (m ↦ π ⁅σ x, ι m⁆)`. -/
def SOf (ι : n →ₗ⁅K⁆ E) (σ : g →L[K] E) (π : E →ₗ[K] n) (hinj : Function.Injective ι)
    (hS : ∀ x m, ι (π ⁅σ x, ι m⁆) = ⁅σ x, ι m⁆) : g →ₗ[K] LieDerivation K n n where
  toFun x := derOf ι σ π hinj hS x
  map_add' x y := by
    ext m
    simp only [derOf_apply, LieDerivation.add_apply, map_add, add_lie]
  map_smul' c x := by
    ext m
    simp only [derOf_apply, LieDerivation.smul_apply, map_smul, smul_lie, RingHom.id_apply]

/-- The cocycle `(x, y) ↦ π (⁅σ x, σ y⁆ - σ ⁅x, y⁆)`. -/
def omegaOf (σ : g →L[K] E) (π : E →ₗ[K] n) (x y : g) : n := π (⁅σ x, σ y⁆ - σ ⁅x, y⁆)

end ext

/-- The factor system of a section `σ` whose outer action is `S`. -/
theorem partGen {K : Type*} [CommRing K] {n g E : Type*}
    [LieRing n] [LieAlgebra K n] [TopologicalSpace n]
    [LieRing g] [LieAlgebra K g] [TopologicalSpace g] [IsTopLieAlgebra g]
    [LieRing E] [LieAlgebra K E] [TopologicalSpace E] [IsTopologicalAddGroup E] [IsTopLieAlgebra E]
    (ι : n →ₗ⁅K⁆ E) (q : E →ₗ⁅K⁆ g) (hιc : Continuous ι) (hinj : Function.Injective ι)
    (hker : ∀ e, q e = 0 ↔ e ∈ Set.range ι)
    (σ : g →L[K] E) (hσ : ∀ x, q (σ x) = x) (πL : E →ₗ[K] n) (hπc : Continuous πL)
    (hπι : ∀ a, πL (ι a) = a)
    (S : g →ₗ[K] LieDerivation K n n) (hιS : ∀ x m, ι (S x m) = ⁅σ x, ι m⁆) :
    InZ2S S (omegaOf σ πL) ∧ ExtEquivModel ι q S (omegaOf σ πL) := by
  have hqι : ∀ a, q (ι a) = 0 := fun a => (hker (ι a)).mpr ⟨a, rfl⟩
  have hιπ : ∀ e, q e = 0 → ι (πL e) = e := by
    intro e he
    obtain ⟨a, rfl⟩ := (hker e).mp he
    rw [hπι]
  have hιω : ∀ x y, ι (omegaOf σ πL x y) = ⁅σ x, σ y⁆ - σ ⁅x, y⁆ := fun x y =>
    hιπ (⁅σ x, σ y⁆ - σ ⁅x, y⁆) (by simp only [map_sub, LieHom.map_lie, hσ, sub_self])
  have jacσ : ∀ x y z : g, σ ⁅⁅x, y⁆, z⁆ - σ ⁅⁅x, z⁆, y⁆ + σ ⁅⁅y, z⁆, x⁆ = 0 := by
    intro x y z
    have h : σ (⁅⁅x, y⁆, z⁆ - ⁅⁅x, z⁆, y⁆ + ⁅⁅y, z⁆, x⁆) = 0 := by rw [jac_g, map_zero]
    simpa only [map_add, map_sub] using h
  have hbE := IsTopLieAlgebra.continuous_bracket (L := E)
  have hbg := IsTopLieAlgebra.continuous_bracket (L := g)
  refine ⟨⟨⟨fun x => ⟨fun y y' => ?_, fun c y => ?_⟩,
    fun y => ⟨fun x x' => ?_, fun c x => ?_⟩, fun x => ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · simp only [omegaOf, map_add, map_sub, lie_add]
    abel
  · simp only [omegaOf, map_smul, map_sub, lie_smul, smul_sub]
  · simp only [omegaOf, map_add, map_sub, add_lie]
    abel
  · simp only [omegaOf, map_smul, map_sub, smul_lie, smul_sub]
  · simp [omegaOf]
  · show Continuous fun p : g × g => πL (⁅σ p.1, σ p.2⁆ - σ ⁅p.1, p.2⁆)
    exact hπc.comp ((hbE.comp ((σ.continuous.comp continuous_fst).prodMk
      (σ.continuous.comp continuous_snd))).sub (σ.continuous.comp hbg))
  · intro x y m
    apply hinj
    simp only [curv, map_sub, hιS, LieHom.map_lie, hιω, sub_lie]
    linear_combination (norm := abel) leibniz_lie (σ x) (σ y) (ι m)
  · intro x y z
    apply hinj
    simp only [dS2, map_add, map_sub, map_zero, hιS, hιω, lie_sub]
    linear_combination (norm := abel) leibniz_lie (σ x) (σ y) (σ z) - lie_skew (σ z) ⁅σ x, σ y⁆ +
      lie_skew (σ x) (σ ⁅y, z⁆) - lie_skew (σ y) (σ ⁅x, z⁆) + lie_skew (σ z) (σ ⁅x, y⁆) +
      jacσ x y z
  · let Φ : (n × g) →L[K] E :=
      { toFun := fun p => ι p.1 + σ p.2
        map_add' := fun p p' => by
          simp only [Prod.fst_add, Prod.snd_add, map_add]
          abel
        map_smul' := fun c p => by
          simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add, RingHom.id_apply]
        cont := (hιc.comp continuous_fst).add (σ.continuous.comp continuous_snd) }
    have hΦ : ∀ p, Φ p = ι p.1 + σ p.2 := fun p => rfl
    refine ⟨Φ, fun a => ?_, fun p => ?_, fun p p' => ?_⟩
    · rw [hΦ]
      simp
    · rw [hΦ, map_add, hqι, hσ, zero_add]
    · obtain ⟨a, x⟩ := p
      obtain ⟨b, y⟩ := p'
      simp only [hΦ]
      simp only [twistedBracket, map_add, map_sub, LieHom.map_lie, hιS, hιω, add_lie, lie_add]
      linear_combination (norm := abel) lie_skew (ι a) (σ y)

/-- Clause (A). -/
theorem partA {K : Type*} [CommRing K] {n g E : Type*}
    [LieRing n] [LieAlgebra K n] [TopologicalSpace n]
    [LieRing g] [LieAlgebra K g] [TopologicalSpace g] [IsTopLieAlgebra g]
    [LieRing E] [LieAlgebra K E] [TopologicalSpace E] [IsTopologicalAddGroup E] [IsTopLieAlgebra E]
    (ι : n →ₗ⁅K⁆ E) (q : E →ₗ⁅K⁆ g) (hext : IsTopSplitExt ι q) :
    ∃ (S : g →ₗ[K] LieDerivation K n n) (ω : g → g → n),
      IsFactorSystem S ω ∧ ExtEquivModel ι q S ω := by
  obtain ⟨πL, hπc, hπι⟩ := exists_proj ι q hext
  obtain ⟨hιc, -, hinj, hker, σ, hσ, -⟩ := hext
  have hqι : ∀ a, q (ι a) = 0 := fun a => (hker (ι a)).mpr ⟨a, rfl⟩
  have hιπ : ∀ e, q e = 0 → ι (πL e) = e := by
    intro e he
    obtain ⟨a, rfl⟩ := (hker e).mp he
    rw [hπι]
  have hSι : ∀ x m, ι (πL ⁅σ x, ι m⁆) = ⁅σ x, ι m⁆ := fun x m =>
    hιπ _ (by rw [LieHom.map_lie, hqι, lie_zero])
  have hbE := IsTopLieAlgebra.continuous_bracket (L := E)
  obtain ⟨h1, h2⟩ := partGen ι q hιc hinj hker σ hσ πL hπc hπι (SOf ι σ πL hinj hSι)
    (fun x m => hSι x m)
  refine ⟨SOf ι σ πL hinj hSι, omegaOf σ πL, ⟨?_, h1⟩, h2⟩
  show Continuous fun p : g × n => SOf ι σ πL hinj hSι p.1 p.2
  exact hπc.comp (hbE.comp ((σ.continuous.comp continuous_fst).prodMk
    (hιc.comp continuous_snd)))

/-- Clause (C1). -/
theorem partC1 {K : Type*} [CommRing K] {n g E : Type*}
    [LieRing n] [LieAlgebra K n] [TopologicalSpace n]
    [LieRing g] [LieAlgebra K g] [TopologicalSpace g] [IsTopLieAlgebra g]
    [LieRing E] [LieAlgebra K E] [TopologicalSpace E] [IsTopologicalAddGroup E] [IsTopLieAlgebra E]
    (ι : n →ₗ⁅K⁆ E) (q : E →ₗ⁅K⁆ g) (S : g →ₗ[K] LieDerivation K n n)
    (hext : IsTopSplitExt ι q) (hk : HasKernel ι q S) :
    ∃ ω : g → g → n, InZ2S S ω ∧ ExtEquivModel ι q S ω := by
  obtain ⟨πL, hπc, hπι⟩ := exists_proj ι q hext
  obtain ⟨hιc, -, hinj, hker, -, -, -⟩ := hext
  obtain ⟨σ, hσ, γ, hγ⟩ := hk
  have hqι : ∀ a, q (ι a) = 0 := fun a => (hker (ι a)).mpr ⟨a, rfl⟩
  let σ' : g →L[K] E :=
    { toFun := fun x => σ x - ι (γ x)
      map_add' := fun x y => by
        simp only [map_add]
        abel
      map_smul' := fun c x => by simp only [map_smul, smul_sub, RingHom.id_apply]
      cont := σ.continuous.sub (hιc.comp γ.continuous) }
  have hσ'ap : ∀ x, σ' x = σ x - ι (γ x) := fun x => rfl
  have hσ' : ∀ x, q (σ' x) = x := by
    intro x
    rw [hσ'ap, map_sub, hσ, hqι, sub_zero]
  have hιS : ∀ x m, ι (S x m) = ⁅σ' x, ι m⁆ := by
    intro x m
    rw [hσ'ap, sub_lie, ← hγ x m, map_add, LieHom.map_lie]
    abel
  exact ⟨omegaOf σ' πL, partGen ι q hιc hinj hker σ' hσ' πL hπc hπι S hιS⟩

section C

variable {K : Type*} [CommRing K] {n : Type*} [LieRing n] [LieAlgebra K n]
  {g : Type*} [LieRing g] [LieAlgebra K g] [TopologicalSpace n] [TopologicalSpace g]

/-- Clause (C3). -/
theorem partC3 [IsTopologicalAddGroup n] (S : g →ₗ[K] LieDerivation K n n) (ω β : g → g → n)
    (hω : InZ2S S ω) : InZ2S S (ω + β) ↔ InZ2Center S β := by
  obtain ⟨hω1, hω2, hω3⟩ := hω
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, fun x y m => ?_, fun x y z => ?_⟩
    · have := cochain_sub h1 hω1
      rwa [add_sub_cancel_left] at this
    · have e1 := h2 x y m
      rw [hω2 x y m, Pi.add_apply, Pi.add_apply, add_lie] at e1
      exact (add_eq_left.mp e1.symm)
    · have e := h3 x y z
      rw [dS2_add, hω3 x y z, zero_add] at e
      exact e
  · rintro ⟨h1, h2, h3⟩
    refine ⟨cochain_add hω1 h1, fun x y m => ?_, fun x y z => ?_⟩
    · rw [hω2 x y m, Pi.add_apply, Pi.add_apply, add_lie, h2 x y m, add_zero]
    · rw [dS2_add, hω3 x y z, h3 x y z, add_zero]

theorem cochain_zero_right {ω : g → g → n} (h : IsCochain2 K ω) (x : g) : ω x 0 = 0 :=
  (h.1 x).map_zero

/-- Clause (C2). -/
theorem partC2 [IsTopologicalAddGroup n] (S : g →ₗ[K] LieDerivation K n n) (ω ω' : g → g → n)
    (hω : InZ2S S ω) (hω' : InZ2S S ω') :
    ModelEquiv S ω S ω' ↔ InB2Center S (ω - ω') := by
  rw [modelEquiv_iff S S ω ω' (cochain_zero_right hω.1) (cochain_zero_right hω'.1)]
  constructor
  · rintro ⟨γ, hS, hωe⟩
    have hcen : ∀ x, IsCentral (γ x) := by
      intro x m
      have e := congrArg (fun T : g →ₗ[K] LieDerivation K n n => T x m) hS
      simp only [gaugeS_apply] at e
      exact (add_eq_left.mp e.symm)
    refine ⟨γ, hcen, fun x y => ?_⟩
    rw [hωe]
    simp only [Pi.sub_apply, gaugeω, hcen x (γ y), add_zero]
    abel
  · rintro ⟨α, hcen, hβ⟩
    refine ⟨α, ?_, ?_⟩
    · ext x m
      rw [gaugeS_apply, hcen x m, add_zero]
    · funext x y
      have e := hβ x y
      simp only [Pi.sub_apply] at e
      simp only [gaugeω, hcen x (α y), add_zero, ← e]
      abel

end C

end P2M_7e78b560

open P2M_7e78b560 in
theorem solution {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalDivisionRing K] [CharZero K] {n : Type u} [LieRing n] [LieAlgebra K n] [TopologicalSpace n] [IsTopologicalAddGroup n] [ContinuousSMul K n] [T2Space n] [IsTopLieAlgebra n] {g : Type v} [LieRing g] [LieAlgebra K g] [TopologicalSpace g] [IsTopologicalAddGroup g] [ContinuousSMul K g] [T2Space g] [IsTopLieAlgebra g] :
    (∀ (E : Type w) [LieRing E] [LieAlgebra K E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul K E] [IsTopLieAlgebra E] (ι : n →ₗ⁅K⁆ E) (q : E →ₗ⁅K⁆ g),
      IsTopSplitExt ι q → ∃ (S : g →ₗ[K] LieDerivation K n n) (ω : g → g → n), IsFactorSystem S ω ∧ ExtEquivModel ι q S ω) ∧
    (∀ (S : g →ₗ[K] LieDerivation K n n) (ω : g → g → n) (γ : g →L[K] n),
      IsFactorSystem S ω → IsFactorSystem (gaugeS S γ) (gaugeω S ω γ)) ∧
    (∀ (S : g →ₗ[K] LieDerivation K n n) (ω : g → g → n) (S' : g →ₗ[K] LieDerivation K n n) (ω' : g → g → n),
      IsFactorSystem S ω → IsFactorSystem S' ω' →
        (ModelEquiv S ω S' ω' ↔ ∃ γ : g →L[K] n, S = gaugeS S' γ ∧ ω = gaugeω S' ω' γ)) ∧
    (∀ S : g →ₗ[K] LieDerivation K n n, IsContOuterAction S →
      (∀ (E : Type w) [LieRing E] [LieAlgebra K E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul K E] [IsTopLieAlgebra E] (ι : n →ₗ⁅K⁆ E) (q : E →ₗ⁅K⁆ g),
        IsTopSplitExt ι q → HasKernel ι q S → ∃ ω : g → g → n, InZ2S S ω ∧ ExtEquivModel ι q S ω) ∧
      (∀ ω ω' : g → g → n, InZ2S S ω → InZ2S S ω' →
        (ModelEquiv S ω S ω' ↔ InB2Center S (ω - ω'))) ∧
      (∀ ω β : g → g → n, InZ2S S ω → (InZ2S S (ω + β) ↔ InZ2Center S β)) ∧
      (∀ ω₀ : g → g → n, InZ2S S ω₀ →
        (∀ (E : Type w) [LieRing E] [LieAlgebra K E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul K E] [IsTopLieAlgebra E] (ι : n →ₗ⁅K⁆ E) (q : E →ₗ⁅K⁆ g),
          IsTopSplitExt ι q → HasKernel ι q S → ∃ β : g → g → n, InZ2Center S β ∧ ExtEquivModel ι q S (ω₀ + β)) ∧
        (∀ β β' : g → g → n, InZ2Center S β → InZ2Center S β' →
          (ModelEquiv S (ω₀ + β) S (ω₀ + β') ↔ InB2Center S (β - β'))))) := by
  refine ⟨?_, fun S ω γ h => factor_gauge h γ, fun S ω S' ω' h h' =>
    modelEquiv_iff S S' ω ω' (cochain_zero_right h.2.1) (cochain_zero_right h'.2.1), ?_⟩
  · intro E _ _ _ _ _ _ ι q hext
    exact partA ι q hext
  · intro S _
    refine ⟨?_, fun ω ω' hω hω' => partC2 S ω ω' hω hω', fun ω β hω => partC3 S ω β hω, ?_⟩
    · intro E _ _ _ _ _ _ ι q hext hk
      exact partC1 ι q S hext hk
    · intro ω₀ hω₀
      refine ⟨?_, fun β β' hβ hβ' => ?_⟩
      · intro E _ _ _ _ _ _ ι q hext hk
        obtain ⟨ω, hω, hE⟩ := partC1 ι q S hext hk
        refine ⟨ω - ω₀, ?_, ?_⟩
        · rw [← partC3 S ω₀ (ω - ω₀) hω₀, add_sub_cancel]
          exact hω
        · rw [add_sub_cancel]
          exact hE
      · have h1 := (partC3 S ω₀ β hω₀).mpr hβ
        have h2 := (partC3 S ω₀ β' hω₀).mpr hβ'
        rw [partC2 S _ _ h1 h2, add_sub_add_left_eq_sub]
