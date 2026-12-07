-- Prove2me | solution 1 for EdgeTransBiCayley.TwoArc.proposition_2_2_a
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T09:22:57.642103+00:00
-- url     : https://prove2.me/submissions/82a059bf-bb6c-4720-8a80-aab52d1bc00f

import Mathlib
import Definitions.hex_93.hex_70.Def_EdgeTransBiCayley_TwoArc_Setting

set_option autoImplicit false

open Pointwise

namespace EdgeTransBiCayley.TwoArc

section

variable {H : Type*} [Group H] [DecidableEq H] (D : BiCayData H)

lemma adj_ll (a b : H) : D.graph.Adj (.inl a) (.inl b) ↔ b * a⁻¹ ∈ D.R := Iff.rfl
lemma adj_rr (a b : H) : D.graph.Adj (.inr a) (.inr b) ↔ b * a⁻¹ ∈ D.L := Iff.rfl
lemma adj_lr (a b : H) : D.graph.Adj (.inl a) (.inr b) ↔ b * a⁻¹ ∈ D.S := Iff.rfl
lemma adj_rl (a b : H) : D.graph.Adj (.inr a) (.inl b) ↔ a * b⁻¹ ∈ D.S := Iff.rfl

lemma rm_inl (g h : H) : rightMul D g (.inl h) = .inl (h * g) := rfl
lemma rm_inr (g h : H) : rightMul D g (.inr h) = .inr (h * g) := rfl

lemma sg_inl (α : MulAut H) (g h : H) : sigmaPerm α g (.inl h) = .inl (α h) := rfl
lemma sg_inr (α : MulAut H) (g h : H) : sigmaPerm α g (.inr h) = .inr (g * α h) := rfl
lemma dl_inl (α : MulAut H) (x y h : H) : deltaPerm α x y (.inl h) = .inr (x * α h) := rfl
lemma dl_inr (α : MulAut H) (x y h : H) : deltaPerm α x y (.inr h) = .inl (y * α h) := rfl

lemma rightMul_mul (a b : H) : rightMul D a * rightMul D b = rightMul D (b * a) := by
  refine RelIso.ext fun v => ?_
  cases v <;> simp [RelIso.mul_apply, rm_inl, rm_inr, mul_assoc]

lemma rightMul_one : rightMul D 1 = 1 := by
  refine RelIso.ext fun v => ?_
  cases v with
  | inl h => rw [rm_inl, mul_one]; rfl
  | inr h => rw [rm_inr, mul_one]; rfl

lemma rightMul_inv (a : H) : (rightMul D a)⁻¹ = rightMul D a⁻¹ := by
  apply inv_eq_of_mul_eq_one_left
  rw [rightMul_mul, mul_inv_cancel, rightMul_one]

lemma rightMul_injective : Function.Injective (rightMul D) := by
  intro a b hab
  have := congrArg (fun φ : D.graph ≃g D.graph => φ (.inl 1)) hab
  simpa [rm_inl] using this

lemma mem_RH_iff (φ : D.graph ≃g D.graph) : φ ∈ RH D ↔ ∃ h, rightMul D h = φ := by
  constructor
  · intro hφ
    induction hφ using Subgroup.closure_induction with
    | mem x hx => exact hx
    | one => exact ⟨1, rightMul_one D⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨b * a, (rightMul_mul D a b).symm⟩
    | inv x _ hx =>
      obtain ⟨a, rfl⟩ := hx
      exact ⟨a⁻¹, (rightMul_inv D a).symm⟩
  · rintro ⟨h, rfl⟩
    exact Subgroup.subset_closure ⟨h, rfl⟩

/-- An automorphism intertwining `R(h)` with `R(α h)` normalises `R(H)`. -/
lemma mem_normRH_of (Φ : D.graph ≃g D.graph) (α : MulAut H)
    (hc : ∀ h v, Φ (rightMul D h v) = rightMul D (α h) (Φ v)) : Φ ∈ normRH D := by
  have e1 : ∀ h, Φ * rightMul D h * Φ⁻¹ = rightMul D (α h) := by
    intro h
    refine RelIso.ext fun v => ?_
    have := hc h (Φ⁻¹ v)
    rw [RelIso.apply_inv_self] at this
    simpa [RelIso.mul_apply] using this
  unfold normRH
  rw [Subgroup.mem_normalizer_iff]
  intro n
  rw [mem_RH_iff, mem_RH_iff]
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨α h, (e1 h).symm⟩
  · rintro ⟨k, hk⟩
    refine ⟨α.symm k, ?_⟩
    have h2 := e1 (α.symm k)
    rw [MulEquiv.apply_symm_apply, hk] at h2
    rw [mul_assoc, mul_assoc] at h2
    exact mul_right_cancel (mul_left_cancel h2)

lemma image_eq_iff (α : MulAut H) (A B : Finset H) :
    A.image α = B ↔ ∀ u, α u ∈ B ↔ u ∈ A := by
  constructor
  · rintro rfl u
    rw [Finset.mem_image]
    exact ⟨fun ⟨v, hv, e⟩ => α.injective e ▸ hv, fun h => ⟨u, h, rfl⟩⟩
  · intro h
    ext z
    rw [Finset.mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact (h u).2 hu
    · intro hz
      refine ⟨α.symm z, (h _).1 (by simpa using hz), by simp⟩

lemma mem_conj (A : Finset H) (g z : H) : z ∈ (g⁻¹ • A) * ({g} : Finset H) ↔ g * z * g⁻¹ ∈ A := by
  rw [Finset.mem_mul]
  simp only [Finset.mem_singleton, Finset.mem_smul_finset, smul_eq_mul]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, _, rfl, rfl⟩
    simpa [mul_assoc] using hy
  · intro h
    exact ⟨_, ⟨_, h, rfl⟩, g, rfl, by group⟩

lemma mem_lsmul (A : Finset H) (g z : H) : z ∈ g⁻¹ • A ↔ g * z ∈ A := by
  rw [Finset.mem_inv_smul_finset_iff, smul_eq_mul]

lemma mem_IsI_S (A : Finset H) (x y z : H) :
    z ∈ (y⁻¹ • A⁻¹) * ({x} : Finset H) ↔ x * z⁻¹ * y⁻¹ ∈ A := by
  rw [Finset.mem_mul]
  simp only [Finset.mem_singleton, Finset.mem_smul_finset, smul_eq_mul, Finset.mem_inv']
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, x', hx', rfl⟩
    rw [hx']
    have : x * (y⁻¹ * w * x)⁻¹ * y⁻¹ = w⁻¹ := by group
    rw [this]; exact hw
  · intro h
    refine ⟨_, ⟨y * z * x⁻¹, ?_, rfl⟩, x, rfl, by group⟩
    have : (y * z * x⁻¹)⁻¹ = x * z⁻¹ * y⁻¹ := by group
    rw [this]; exact h

/-- Adjacency preservation by `σ_{α,g}` is exactly membership in `F`. -/
lemma sigma_pres_iff (α : MulAut H) (g : H) :
    (∀ v w, D.graph.Adj (sigmaPerm α g v) (sigmaPerm α g w) ↔ D.graph.Adj v w) ↔ IsF D α g := by
  have hT : IsF D α g ↔ (∀ u, α u ∈ D.R ↔ u ∈ D.R) ∧ (∀ u, g * α u * g⁻¹ ∈ D.L ↔ u ∈ D.L) ∧
      (∀ u, g * α u ∈ D.S ↔ u ∈ D.S) := by
    unfold IsF
    rw [image_eq_iff, image_eq_iff, image_eq_iff]
    simp only [mem_conj, mem_lsmul]
  rw [hT]
  constructor
  · intro hp
    refine ⟨fun u => ?_, fun u => ?_, fun u => ?_⟩
    · have := hp (.inl 1) (.inl u)
      simpa [sg_inl, adj_ll] using this
    · have := hp (.inr 1) (.inr u)
      simpa [sg_inr, adj_rr, mul_assoc] using this
    · have := hp (.inl 1) (.inr u)
      simpa [sg_inl, sg_inr, adj_lr] using this
  · rintro ⟨h1, h2, h3⟩ v w
    cases v with
    | inl h =>
      cases w with
      | inl h' =>
        rw [sg_inl, sg_inl, adj_ll, adj_ll]
        rw [show α h' * (α h)⁻¹ = α (h' * h⁻¹) by rw [map_mul, map_inv]]
        exact h1 _
      | inr h' =>
        rw [sg_inl, sg_inr, adj_lr, adj_lr]
        rw [show g * α h' * (α h)⁻¹ = g * α (h' * h⁻¹) by rw [map_mul, map_inv, mul_assoc]]
        exact h3 _
    | inr h =>
      cases w with
      | inl h' =>
        rw [sg_inl, sg_inr, adj_rl, adj_rl]
        rw [show g * α h * (α h')⁻¹ = g * α (h * h'⁻¹) by rw [map_mul, map_inv, mul_assoc]]
        exact h3 _
      | inr h' =>
        rw [sg_inr, sg_inr, adj_rr, adj_rr]
        rw [show g * α h' * (g * α h)⁻¹ = g * α (h' * h⁻¹) * g⁻¹ by
          rw [map_mul, map_inv]; group]
        exact h2 _

/-- Adjacency preservation by `δ_{α,x,y}` is exactly membership in `I`. -/
lemma delta_pres_iff (α : MulAut H) (x y : H) :
    (∀ v w, D.graph.Adj (deltaPerm α x y v) (deltaPerm α x y w) ↔ D.graph.Adj v w) ↔
      IsI D α x y := by
  have hT : IsI D α x y ↔ (∀ u, x * α u * x⁻¹ ∈ D.L ↔ u ∈ D.R) ∧
      (∀ u, y * α u * y⁻¹ ∈ D.R ↔ u ∈ D.L) ∧ (∀ u, x * (α u)⁻¹ * y⁻¹ ∈ D.S ↔ u ∈ D.S) := by
    unfold IsI
    rw [image_eq_iff, image_eq_iff, image_eq_iff]
    simp only [mem_conj, mem_IsI_S]
  rw [hT]
  constructor
  · intro hp
    refine ⟨fun u => ?_, fun u => ?_, fun u => ?_⟩
    · have := hp (.inl 1) (.inl u)
      simpa [dl_inl, adj_ll, adj_rr, mul_assoc] using this
    · have := hp (.inr 1) (.inr u)
      simpa [dl_inr, adj_ll, adj_rr, mul_assoc] using this
    · have := hp (.inl 1) (.inr u)
      simpa [dl_inl, dl_inr, adj_lr, adj_rl, mul_assoc] using this
  · rintro ⟨h1, h2, h3⟩ v w
    cases v with
    | inl h =>
      cases w with
      | inl h' =>
        rw [dl_inl, dl_inl, adj_rr, adj_ll]
        rw [show x * α h' * (x * α h)⁻¹ = x * α (h' * h⁻¹) * x⁻¹ by
          rw [map_mul, map_inv]; group]
        exact h1 _
      | inr h' =>
        rw [dl_inl, dl_inr, adj_rl, adj_lr]
        rw [show x * α h * (y * α h')⁻¹ = x * (α (h' * h⁻¹))⁻¹ * y⁻¹ by
          rw [map_mul, map_inv]; group]
        exact h3 _
    | inr h =>
      cases w with
      | inl h' =>
        rw [dl_inr, dl_inl, adj_lr, adj_rl]
        rw [show x * α h' * (y * α h)⁻¹ = x * (α (h * h'⁻¹))⁻¹ * y⁻¹ by
          rw [map_mul, map_inv]; group]
        exact h3 _
      | inr h' =>
        rw [dl_inr, dl_inr, adj_ll, adj_rr]
        rw [show y * α h' * (y * α h)⁻¹ = y * α (h' * h⁻¹) * y⁻¹ by
          rw [map_mul, map_inv]; group]
        exact h2 _

/-- An automorphism agreeing with a permutation `e` makes `e` adjacency-preserving. -/
lemma pres_of_agree (ψ : D.graph ≃g D.graph) (e : Equiv.Perm (H ⊕ H)) (he : ∀ v, ψ v = e v) :
    ∀ v w, D.graph.Adj (e v) (e w) ↔ D.graph.Adj v w := by
  intro v w
  rw [← he, ← he]
  exact ψ.map_rel_iff

end

end EdgeTransBiCayley.TwoArc

open Pointwise in
open EdgeTransBiCayley.TwoArc in
theorem solution {H : Type*} [Group H] [Fintype H] [DecidableEq H]
    (D : BiCayData H) (hconn : D.graph.Connected)
    (α : MulAut H) (x y : H) (hI : IsI D α x y) :
    ∃ δ : D.graph ≃g D.graph,
      (∀ v, δ v = deltaPerm α x y v) ∧
      IsVertexTransitiveOn D.graph
        (Subgroup.closure (insert δ (Set.range (rightMul D)))) := by
  let δ : D.graph ≃g D.graph :=
    ⟨deltaPerm α x y, fun {a b} => (delta_pres_iff D α x y).2 hI a b⟩
  refine ⟨δ, fun v => rfl, ?_⟩
  have hδ : δ ∈ Subgroup.closure (insert δ (Set.range (rightMul D))) :=
    Subgroup.subset_closure (Set.mem_insert _ _)
  have hR : ∀ h, rightMul D h ∈ Subgroup.closure (insert δ (Set.range (rightMul D))) :=
    fun h => Subgroup.subset_closure (Set.mem_insert_of_mem _ ⟨h, rfl⟩)
  intro u v
  cases u with
  | inl a =>
    cases v with
    | inl b => exact ⟨rightMul D (a⁻¹ * b), hR _, by rw [rm_inl]; group⟩
    | inr b =>
      refine ⟨rightMul D ((x * α a)⁻¹ * b) * δ, Subgroup.mul_mem _ (hR _) hδ, ?_⟩
      rw [RelIso.mul_apply]
      show rightMul D _ (deltaPerm α x y (.inl a)) = _
      rw [dl_inl, rm_inr]; group
  | inr a =>
    cases v with
    | inl b =>
      refine ⟨rightMul D ((y * α a)⁻¹ * b) * δ, Subgroup.mul_mem _ (hR _) hδ, ?_⟩
      rw [RelIso.mul_apply]
      show rightMul D _ (deltaPerm α x y (.inr a)) = _
      rw [dl_inr, rm_inl]; group
    | inr b => exact ⟨rightMul D (a⁻¹ * b), hR _, by rw [rm_inr]; group⟩

#print axioms solution
