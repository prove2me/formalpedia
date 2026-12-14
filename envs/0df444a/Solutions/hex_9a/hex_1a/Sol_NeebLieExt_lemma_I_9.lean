-- Prove2me | solution 1 for NeebLieExt.lemma_I_9
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:18:35.721765+00:00
-- url     : https://prove2.me/submissions/80dd77df-ac34-442f-b816-318e5319f564

import Mathlib
import Definitions.hex_76.hex_73.Def_NeebLieExt_IsTopLieAlgebra
import Definitions.hex_eb.hex_ca.Def_NeebLieExt_IsCochain2
import Definitions.hex_cf.hex_5b.Def_NeebLieExt_IsContDerAction
import Definitions.hex_24.hex_7b.Def_NeebLieExt_curv
import Definitions.hex_ff.hex_36.Def_NeebLieExt_dS1
import Definitions.hex_7d.hex_9c.Def_NeebLieExt_gaugeS
import Definitions.hex_82.hex_d8.Def_NeebLieExt_InZ2Center

universe u v

open NeebLieExt

namespace P2M_9a1a55ca

section alg

variable {K : Type*} [CommRing K] {n : Type*} [LieRing n] [LieAlgebra K n]
  {g : Type*} [LieRing g] [LieAlgebra K g]

theorem jac_g (x y z : g) : ⁅⁅x, y⁆, z⁆ - ⁅⁅x, z⁆, y⁆ + ⁅⁅y, z⁆, x⁆ = 0 := by
  linear_combination (norm := abel) -leibniz_lie x y z + lie_skew ⁅x, z⁆ y - lie_skew ⁅y, z⁆ x

theorem jac_S (S : g →ₗ[K] LieDerivation K n n) (x y z : g) (m : n) :
    S ⁅⁅x, y⁆, z⁆ m - S ⁅⁅x, z⁆, y⁆ m + S ⁅⁅y, z⁆, x⁆ m = 0 := by
  have h : S (⁅⁅x, y⁆, z⁆ - ⁅⁅x, z⁆, y⁆ + ⁅⁅y, z⁆, x⁆) m = 0 := by
    rw [jac_g, map_zero, LieDerivation.zero_apply]
  simpa only [map_add, map_sub, LieDerivation.add_apply, LieDerivation.sub_apply] using h

theorem anti_of {ω : g → g → n} (h1 : ∀ x, IsLinearMap K (ω x))
    (h2 : ∀ y, IsLinearMap K (fun x => ω x y)) (h3 : ∀ x, ω x x = 0) (a b : g) :
    ω b a = -ω a b := by
  have hAR : ∀ x y y', ω x (y + y') = ω x y + ω x y' := fun x => (h1 x).map_add
  have hAL : ∀ x x' y, ω (x + x') y = ω x y + ω x' y := fun x x' y => (h2 y).map_add x x'
  have e := h3 (a + b)
  simp only [hAR, hAL, h3, zero_add, add_zero] at e
  linear_combination (norm := abel) e

variable [TopologicalSpace n] [TopologicalSpace g]

theorem jac_γ (γ : g →L[K] n) (x y z : g) :
    γ ⁅⁅x, y⁆, z⁆ - γ ⁅⁅x, z⁆, y⁆ + γ ⁅⁅y, z⁆, x⁆ = 0 := by
  have h : γ (⁅⁅x, y⁆, z⁆ - ⁅⁅x, z⁆, y⁆ + ⁅⁅y, z⁆, x⁆) = 0 := by
    rw [jac_g, map_zero]
  simpa only [map_add, map_sub] using h

theorem gaugeS_apply (S : g →ₗ[K] LieDerivation K n n) (γ : g →L[K] n) (x : g) (m : n) :
    gaugeS S γ x m = S x m + ⁅γ x, m⁆ := by
  simp [gaugeS]

theorem part1 (S : g →ₗ[K] LieDerivation K n n) (ω : g → g → n) :
    gaugeS S 0 = S ∧ gaugeω S ω 0 = ω := by
  constructor
  · ext x m
    simp [gaugeS_apply]
  · funext x y
    simp [gaugeω, dS1]

theorem part2 [IsTopologicalAddGroup n] (S : g →ₗ[K] LieDerivation K n n) (ω : g → g → n) (γ₁ γ₂ : g →L[K] n) :
    gaugeS (gaugeS S γ₂) γ₁ = gaugeS S (γ₁ + γ₂) ∧
      gaugeω (gaugeS S γ₂) (gaugeω S ω γ₂) γ₁ = gaugeω S ω (γ₁ + γ₂) := by
  constructor
  · ext x m
    simp only [gaugeS_apply, add_apply, add_lie]
    abel
  · funext x y
    simp only [gaugeω, dS1, gaugeS_apply, add_apply, map_add, add_lie, lie_add]
    linear_combination (norm := abel) lie_skew (γ₁ x) (γ₂ y)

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

theorem cochain3 [IsTopologicalAddGroup n] [IsTopLieAlgebra g]
    {S : g →ₗ[K] LieDerivation K n n} {ω : g → g → n}
    (hS : IsContDerAction S) (hω : IsCochain2 K ω) : IsCochain3 K (dS2 S ω) := by
  obtain ⟨h1, h2, h3, h4⟩ := hω
  have hanti : ∀ a b, ω b a = -ω a b := anti_of h1 h2 h3
  have hAR : ∀ x y y', ω x (y + y') = ω x y + ω x y' := fun x => (h1 x).map_add
  have hAL : ∀ x x' y, ω (x + x') y = ω x y + ω x' y := fun x x' y => (h2 y).map_add x x'
  have hSR : ∀ (c : K) x y, ω x (c • y) = c • ω x y := fun c x y => (h1 x).map_smul c y
  have hSL : ∀ (c : K) x y, ω (c • x) y = c • ω x y := fun c x y => (h2 y).map_smul c x
  have hZL : ∀ y, ω 0 y = 0 := fun y => (h2 y).map_zero
  have hNL : ∀ x y, ω (-x) y = -ω x y := fun x y => (h2 y).map_neg x
  refine ⟨fun x y => ⟨fun z z' => ?_, fun c z => ?_⟩, fun x z => ⟨fun y y' => ?_, fun c y => ?_⟩,
    fun y z => ⟨fun x x' => ?_, fun c x => ?_⟩, fun x z => ?_, fun x y => ?_, fun x y => ?_, ?_⟩
  · simp only [dS2, hAR, hAL, map_add, lie_add, add_lie, LieDerivation.add_apply]
    abel
  · simp only [dS2, hSR, hSL, map_smul, lie_smul, smul_lie, LieDerivation.smul_apply, smul_add,
      smul_sub]
  · simp only [dS2, hAR, hAL, map_add, lie_add, add_lie, LieDerivation.add_apply]
    abel
  · simp only [dS2, hSR, hSL, map_smul, lie_smul, smul_lie, LieDerivation.smul_apply, smul_add,
      smul_sub]
  · simp only [dS2, hAR, hAL, map_add, lie_add, add_lie, LieDerivation.add_apply]
    abel
  · simp only [dS2, hSR, hSL, map_smul, lie_smul, smul_lie, LieDerivation.smul_apply, smul_add,
      smul_sub]
  · simp only [dS2, h3, hZL, lie_self, map_zero]
    abel
  · simp only [dS2, h3, hZL, lie_self, map_zero]
    abel
  · simp only [dS2, h3, hZL, lie_self, map_zero, hanti x y, ← lie_skew y x, hNL, map_neg]
    abel
  · have hbg := IsTopLieAlgebra.continuous_bracket (L := g)
    have cx : Continuous fun p : g × g × g => p.1 := continuous_fst
    have cy : Continuous fun p : g × g × g => p.2.1 := continuous_snd.fst
    have cz : Continuous fun p : g × g × g => p.2.2 := continuous_snd.snd
    have hω2 : ∀ {f₁ f₂ : g × g × g → g}, Continuous f₁ → Continuous f₂ →
        Continuous fun p => ω (f₁ p) (f₂ p) := fun hf₁ hf₂ => h4.comp (hf₁.prodMk hf₂)
    have hS2 : ∀ {f₁ : g × g × g → g} {f₂ : g × g × g → n}, Continuous f₁ → Continuous f₂ →
        Continuous fun p => S (f₁ p) (f₂ p) := fun hf₁ hf₂ => hS.comp (hf₁.prodMk hf₂)
    have hb : ∀ {f₁ f₂ : g × g × g → g}, Continuous f₁ → Continuous f₂ →
        Continuous fun p => ⁅f₁ p, f₂ p⁆ := fun hf₁ hf₂ => hbg.comp (hf₁.prodMk hf₂)
    simp only [dS2]
    exact (((((hS2 cx (hω2 cy cz)).sub (hS2 cy (hω2 cx cz))).add (hS2 cz (hω2 cx cy))).sub
      (hω2 (hb cx cy) cz)).add (hω2 (hb cx cz) cy)).sub (hω2 (hb cy cz) cx)

theorem central {S : g →ₗ[K] LieDerivation K n n} {ω : g → g → n} (hc : CurvEqAd S ω)
    (x y z : g) : IsCentral (dS2 S ω x y z) := by
  intro m
  have hc' : ∀ a b v, ⁅ω a b, v⁆ = S a (S b v) - S b (S a v) - S ⁅a, b⁆ v :=
    fun a b v => (hc a b v).symm
  have hder : ∀ (D : LieDerivation K n n) (u v : n), ⁅D u, v⁆ = D ⁅u, v⁆ - ⁅u, D v⁆ := by
    intro D u v
    rw [LieDerivation.apply_lie_eq_sub, ← lie_skew (D u) v]
    abel
  simp only [dS2, add_lie, sub_lie, hder, hc', map_sub]
  linear_combination (norm := abel) jac_S S x y z m

theorem dd_zero {S : g →ₗ[K] LieDerivation K n n} {ω : g → g → n} (hω : IsCochain2 K ω)
    (hc : CurvEqAd S ω) (x₀ x₁ x₂ x₃ : g) : dS3 S (dS2 S ω) x₀ x₁ x₂ x₃ = 0 := by
  obtain ⟨h1, h2, h3, -⟩ := hω
  have hanti : ∀ a b, ω b a = -ω a b := anti_of h1 h2 h3
  have hAL : ∀ x x' y, ω (x + x') y = ω x y + ω x' y := fun x x' y => (h2 y).map_add x x'
  have hSubL : ∀ x x' y, ω (x - x') y = ω x y - ω x' y := fun x x' y => (h2 y).map_sub x x'
  have hZL : ∀ y, ω 0 y = 0 := fun y => (h2 y).map_zero
  have hJω : ∀ a b c w, ω ⁅⁅a, b⁆, c⁆ w - ω ⁅⁅a, c⁆, b⁆ w + ω ⁅⁅b, c⁆, a⁆ w = 0 := by
    intro a b c w
    rw [← hSubL, ← hAL, jac_g, hZL]
  have hc' : ∀ a b v, S a (S b v) - S b (S a v) - S ⁅a, b⁆ v = ⁅ω a b, v⁆ := hc
  simp only [dS3, dS2, map_add, map_sub]
  linear_combination (norm := abel) hc' x₀ x₁ (ω x₂ x₃) - hc' x₀ x₂ (ω x₁ x₃) +
    hc' x₀ x₃ (ω x₁ x₂) + hc' x₁ x₂ (ω x₀ x₃) - hc' x₁ x₃ (ω x₀ x₂) + hc' x₂ x₃ (ω x₀ x₁) -
    lie_skew (ω x₀ x₁) (ω x₂ x₃) + lie_skew (ω x₀ x₂) (ω x₁ x₃) - lie_skew (ω x₀ x₃) (ω x₁ x₂) +
    hanti ⁅x₀, x₁⁆ ⁅x₂, x₃⁆ - hanti ⁅x₀, x₂⁆ ⁅x₁, x₃⁆ + hanti ⁅x₀, x₃⁆ ⁅x₁, x₂⁆ +
    hJω x₀ x₁ x₂ x₃ - hJω x₀ x₁ x₃ x₂ + hJω x₀ x₂ x₃ x₁ - hJω x₁ x₂ x₃ x₀

theorem part6 [IsTopologicalAddGroup n] [IsTopLieAlgebra g]
    {S : g →ₗ[K] LieDerivation K n n} {ω : g → g → n}
    (hS : IsContDerAction S) (hω : IsCochain2 K ω) (hc : CurvEqAd S ω) :
    InZ3Center S (dS2 S ω) :=
  ⟨cochain3 hS hω, fun x y z => central hc x y z, fun x₀ x₁ x₂ x₃ => dd_zero hω hc x₀ x₁ x₂ x₃⟩

theorem gauge_inv {S : g →ₗ[K] LieDerivation K n n} {ω : g → g → n} (hc : CurvEqAd S ω)
    (γ : g →L[K] n) : dS2 (gaugeS S γ) (gaugeω S ω γ) = dS2 S ω := by
  have hc' : ∀ a b v, S a (S b v) - S b (S a v) - S ⁅a, b⁆ v = ⁅ω a b, v⁆ := hc
  funext x y z
  simp only [dS2, gaugeω, dS1, gaugeS_apply]
  simp only [map_add, map_sub, lie_add, lie_sub, add_lie, sub_lie, LieDerivation.apply_lie_eq_sub]
  linear_combination (norm := abel) hc' x y (γ z) - hc' x z (γ y) + hc' y z (γ x) -
    lie_skew (γ z) (ω x y) + lie_skew (γ y) (ω x z) - lie_skew (γ x) (ω y z) + jac_γ γ x y z +
    lie_skew (γ x) (γ ⁅y, z⁆) - lie_skew (γ y) (γ ⁅x, z⁆) + lie_skew (γ z) (γ ⁅x, y⁆) +
    leibniz_lie (γ x) (γ y) (γ z) - lie_skew (γ z) ⁅γ x, γ y⁆

end alg

end P2M_9a1a55ca

open P2M_9a1a55ca in
theorem solution {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalDivisionRing K] [CharZero K] {n : Type u} [LieRing n] [LieAlgebra K n] [TopologicalSpace n] [IsTopologicalAddGroup n] [ContinuousSMul K n] [T2Space n] [IsTopLieAlgebra n] {g : Type v} [LieRing g] [LieAlgebra K g] [TopologicalSpace g] [IsTopologicalAddGroup g] [ContinuousSMul K g] [T2Space g] [IsTopLieAlgebra g] :
    (∀ (S : g →ₗ[K] LieDerivation K n n) (ω : g → g → n),
        gaugeS S 0 = S ∧ gaugeω S ω 0 = ω) ∧
    (∀ (S : g →ₗ[K] LieDerivation K n n) (ω : g → g → n) (γ₁ γ₂ : g →L[K] n),
        gaugeS (gaugeS S γ₂) γ₁ = gaugeS S (γ₁ + γ₂) ∧
          gaugeω (gaugeS S γ₂) (gaugeω S ω γ₂) γ₁ = gaugeω S ω (γ₁ + γ₂)) ∧
    (∀ (S : g →ₗ[K] LieDerivation K n n) (ω : g → g → n) (γ : g →L[K] n),
        IsContDerAction S → IsCochain2 K ω →
          IsContDerAction (gaugeS S γ) ∧ IsCochain2 K (gaugeω S ω γ)) ∧
    (∀ (S : g →ₗ[K] LieDerivation K n n) (γ : g →L[K] n) (x y : g) (m : n),
        curv (gaugeS S γ) x y m = curv S x y m + ⁅dS1 S γ x y + ⁅γ x, γ y⁆, m⁆) ∧
    (∀ (S : g →ₗ[K] LieDerivation K n n) (ω : g → g → n) (γ : g →L[K] n),
        IsContDerAction S ∧ IsCochain2 K ω ∧ CurvEqAd S ω →
          IsContDerAction (gaugeS S γ) ∧ IsCochain2 K (gaugeω S ω γ) ∧
            CurvEqAd (gaugeS S γ) (gaugeω S ω γ)) ∧
    (∀ (S : g →ₗ[K] LieDerivation K n n) (ω : g → g → n),
        IsContDerAction S → IsCochain2 K ω → CurvEqAd S ω → InZ3Center S (dS2 S ω)) ∧
    (∀ (S : g →ₗ[K] LieDerivation K n n) (ω : g → g → n) (γ : g →L[K] n),
        IsContDerAction S → IsCochain2 K ω → CurvEqAd S ω →
          dS2 (gaugeS S γ) (gaugeω S ω γ) = dS2 S ω) := by
  refine ⟨fun S ω => part1 S ω, fun S ω γ₁ γ₂ => part2 S ω γ₁ γ₂,
    fun S ω γ hS hω => ⟨contDer_gauge hS γ, cochain_gauge hS hω γ⟩,
    fun S γ x y m => curv_gauge S γ x y m,
    fun S ω γ h => ⟨contDer_gauge h.1 γ, cochain_gauge h.1 h.2.1 γ, curvEq_gauge h.2.2 γ⟩,
    fun S ω hS hω hc => part6 hS hω hc,
    fun S ω γ _ _ hc => gauge_inv hc γ⟩
