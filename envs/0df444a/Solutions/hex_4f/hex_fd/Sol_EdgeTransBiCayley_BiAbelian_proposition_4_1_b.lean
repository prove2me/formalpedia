-- Prove2me | solution 1 for EdgeTransBiCayley.BiAbelian.proposition_4_1_b
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T09:24:37.128769+00:00
-- url     : https://prove2.me/submissions/9ec2aad0-15ba-44e6-a492-ae1460bf5823

import Mathlib
import Definitions.hex_af.hex_4e.Def_EdgeTransBiCayley_BiAbelian_Setting

set_option autoImplicit false

open Pointwise

namespace EdgeTransBiCayley.BiAbelian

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


lemma ba_S_nonempty {H : Type*} [Group H] [DecidableEq H] (D : BiCayData H) :
    ∀ {u v : H ⊕ H} (p : D.graph.Walk u v), (∃ a, u = .inl a) → (∃ b, v = .inr b) →
      D.S.Nonempty := by
  intro u v p
  induction p with
  | nil =>
    rintro ⟨a, rfl⟩ ⟨b, hb⟩
    exact absurd hb Sum.inl_ne_inr
  | @cons x y z h r ih =>
    rintro ⟨a, rfl⟩ hz
    cases y with
    | inl c => exact ih ⟨c, rfl⟩ hz
    | inr c => exact ⟨c * a⁻¹, h⟩

end EdgeTransBiCayley.BiAbelian

open Pointwise in
open EdgeTransBiCayley.BiAbelian in
theorem solution {H : Type*} [CommGroup H] [Fintype H] [DecidableEq H]
    (D : BiCayData H) (hconn : D.graph.Connected)
    (hedge : IsEdgeTransitive D.graph) :
    IsVertexTransitive D.graph := by
  obtain ⟨p⟩ := hconn.preconnected (.inl 1) (.inr 1)
  obtain ⟨s, hs⟩ := ba_S_nonempty D p ⟨1, rfl⟩ ⟨1, rfl⟩
  have hSedge : s(Sum.inl (1 : H), Sum.inr s) ∈ D.graph.edgeSet := by
    show s * 1⁻¹ ∈ D.S
    simpa using hs
  -- some automorphism moves a vertex of the first copy into the second
  have key : ∃ (φ : D.graph ≃g D.graph) (a c : H), φ (.inl a) = .inr c := by
    by_cases hRL : D.R = ∅ ∧ D.L = ∅
    · obtain ⟨hR, hL⟩ := hRL
      have hI : IsI D (MulEquiv.inv H) 1 1 := by
        refine ⟨?_, ?_, ?_⟩
        · rw [hR, hL]; simp
        · rw [hR, hL]; simp
        · ext z
          rw [Finset.mem_image, mem_IsI_S]
          constructor
          · rintro ⟨a, ha, rfl⟩
            simpa using ha
          · intro h
            exact ⟨z⁻¹, by simpa using h, by simp⟩
      let δ : D.graph ≃g D.graph :=
        ⟨deltaPerm (MulEquiv.inv H) 1 1, fun {a b} => (delta_pres_iff D _ 1 1).2 hI a b⟩
      exact ⟨δ, 1, 1 * (MulEquiv.inv H) 1, dl_inl (MulEquiv.inv H) 1 1 1⟩
    · rw [not_and_or] at hRL
      rcases hRL with hR | hL
      · obtain ⟨r, hr⟩ := Finset.nonempty_iff_ne_empty.2 hR
        have hRedge : s(Sum.inl (1 : H), Sum.inl r) ∈ D.graph.edgeSet := by
          show r * 1⁻¹ ∈ D.R
          simpa using hr
        obtain ⟨φ, -, hφ⟩ := hedge _ hSedge _ hRedge
        rw [Sym2.map_mk, Sym2.eq_iff] at hφ
        rcases hφ with ⟨-, h2⟩ | ⟨-, h1'⟩
        · exact ⟨φ⁻¹, r, s, by rw [← h2, RelIso.inv_apply_self]⟩
        · exact ⟨φ⁻¹, 1, s, by rw [← h1', RelIso.inv_apply_self]⟩
      · obtain ⟨l, hl⟩ := Finset.nonempty_iff_ne_empty.2 hL
        have hLedge : s(Sum.inr (1 : H), Sum.inr l) ∈ D.graph.edgeSet := by
          show l * 1⁻¹ ∈ D.L
          simpa using hl
        obtain ⟨φ, -, hφ⟩ := hedge _ hSedge _ hLedge
        rw [Sym2.map_mk, Sym2.eq_iff] at hφ
        rcases hφ with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact ⟨φ, 1, 1, h1⟩
        · exact ⟨φ, 1, l, h1⟩
  obtain ⟨φ, a, c, hφ⟩ := key
  have cross : ∀ x y : H, ∃ ψ : D.graph ≃g D.graph, ψ (.inl x) = .inr y := by
    intro x y
    refine ⟨rightMul D (c⁻¹ * y) * φ * rightMul D (x⁻¹ * a), ?_⟩
    rw [RelIso.mul_apply, RelIso.mul_apply, rm_inl, mul_inv_cancel_left, hφ, rm_inr,
      mul_inv_cancel_left]
  intro u v
  cases u with
  | inl x =>
    cases v with
    | inl y => exact ⟨rightMul D (x⁻¹ * y), Subgroup.mem_top _, by rw [rm_inl, mul_inv_cancel_left]⟩
    | inr y =>
      obtain ⟨ψ, hψ⟩ := cross x y
      exact ⟨ψ, Subgroup.mem_top _, hψ⟩
  | inr x =>
    cases v with
    | inl y =>
      obtain ⟨ψ, hψ⟩ := cross y x
      exact ⟨ψ⁻¹, Subgroup.mem_top _, by rw [← hψ, RelIso.inv_apply_self]⟩
    | inr y => exact ⟨rightMul D (x⁻¹ * y), Subgroup.mem_top _, by rw [rm_inr, mul_inv_cancel_left]⟩

#print axioms solution
