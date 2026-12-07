-- Prove2me | solution 1 for EdgeTransBiCayley.TwoArc.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T09:31:08.186953+00:00
-- url     : https://prove2.me/submissions/43839701-f895-4053-a463-5638293f24b1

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
theorem prop22 {H : Type*} [Group H] [Fintype H] [DecidableEq H]
    (D : BiCayData H) (hconn : D.graph.Connected) :
    (∀ (α : MulAut H) (g : H), IsF D α g →
      ∃ φ ∈ normRH D, ∀ v, φ v = sigmaPerm α g v) ∧
    (∀ (α : MulAut H) (x y : H), IsI D α x y →
      ∃ φ ∈ normRH D, ∀ v, φ v = deltaPerm α x y v) ∧
    (∀ φ ∈ normRH D,
      (∃ (α : MulAut H) (g h : H), IsF D α g ∧
          ∀ v, φ v = sigmaPerm α g (rightMul D h v)) ∨
      (∃ (α : MulAut H) (x y h : H), IsI D α x y ∧
          ∀ v, φ v = deltaPerm α x y (rightMul D h v))) := by
  refine ⟨fun α g hF => ?_, fun α x y hI => ?_, fun φ hφ => ?_⟩
  · -- σ_{α,g} is a normalising automorphism
    let Φ : D.graph ≃g D.graph := ⟨sigmaPerm α g, fun {a b} => (sigma_pres_iff D α g).2 hF a b⟩
    refine ⟨Φ, mem_normRH_of D Φ α ?_, fun v => rfl⟩
    intro h v
    cases v <;> simp [Φ, sg_inl, sg_inr, rm_inl, rm_inr, mul_assoc]
  · let Φ : D.graph ≃g D.graph :=
      ⟨deltaPerm α x y, fun {a b} => (delta_pres_iff D α x y).2 hI a b⟩
    refine ⟨Φ, mem_normRH_of D Φ α ?_, fun v => rfl⟩
    intro h v
    cases v <;> simp [Φ, dl_inl, dl_inr, rm_inl, rm_inr, mul_assoc]
  · -- the conjugation action of φ on R(H) gives an automorphism β of H
    have hc : ∀ h, ∃ k, rightMul D k = φ * rightMul D h * φ⁻¹ := by
      intro h
      have hmem : rightMul D h ∈ (RH D : Set (D.graph ≃g D.graph)) := (mem_RH_iff D _).2 ⟨h, rfl⟩
      have := ((Subgroup.mem_normalizer_iff.1 hφ) (rightMul D h)).1 hmem
      exact (mem_RH_iff D _).1 this
    choose β hβ using hc
    have hrel : ∀ h v, φ (rightMul D h v) = rightMul D (β h) (φ v) := by
      intro h v
      rw [hβ]
      simp [RelIso.mul_apply]
    have hβmul : ∀ a b, β (a * b) = β a * β b := by
      intro a b
      apply rightMul_injective D
      rw [← rightMul_mul D (β b) (β a), hβ, hβ, hβ, ← rightMul_mul D b a]
      group
    have hβinj : Function.Injective β := by
      intro a b hab
      apply rightMul_injective D
      have := congrArg (rightMul D) hab
      rw [hβ, hβ] at this
      exact mul_right_cancel (mul_left_cancel this)
    have hbij : Function.Bijective β := hβinj.bijective_of_finite
    let α0 : MulAut H := MulEquiv.ofBijective (MonoidHom.mk' β hβmul) hbij
    have hα0 : ∀ k, α0 k = β k := fun k => rfl
    have hinl : ∀ k, φ (.inl k) = rightMul D (β k) (φ (.inl 1)) := by
      intro k
      have := hrel k (.inl 1)
      simpa [rm_inl] using this
    have hinr : ∀ k, φ (.inr k) = rightMul D (β k) (φ (.inr 1)) := by
      intro k
      have := hrel k (.inr 1)
      simpa [rm_inr] using this
    rcases hφ1 : φ (.inl 1) with a | a
    · -- φ preserves the two orbits
      obtain ⟨b, hb⟩ : ∃ b, φ (.inr 1) = .inr b := by
        rcases hφ2 : φ (.inr 1) with c | c
        · exfalso
          obtain ⟨k, hk⟩ := hbij.2 (a⁻¹ * c)
          have h1 := hinl k
          rw [hφ1, rm_inl, hk, mul_inv_cancel_left, ← hφ2] at h1
          exact Sum.inl_ne_inr (φ.injective h1)
        · exact ⟨c, rfl⟩
      obtain ⟨h, hh⟩ := hbij.2 a
      let α : MulAut H := MulAut.conj a * α0
      have hαk : ∀ k, α k = a * β k * a⁻¹ := fun k => by
        simp [α, MulAut.mul_apply, MulAut.conj_apply, hα0]
      have hform : ∀ v, φ v = sigmaPerm α (b * a⁻¹) (rightMul D h v) := by
        intro v
        cases v with
        | inl k =>
          rw [hinl, hφ1, rm_inl, rm_inl, sg_inl, hαk, hβmul, hh]
          group
        | inr k =>
          rw [hinr, hb, rm_inr, rm_inr, sg_inr, hαk, hβmul, hh]
          group
      refine Or.inl ⟨α, b * a⁻¹, h, ?_, hform⟩
      refine (sigma_pres_iff D α (b * a⁻¹)).1
        (pres_of_agree D (φ * (rightMul D h)⁻¹) _ fun v => ?_)
      rw [RelIso.mul_apply, hform, RelIso.apply_inv_self]
    · obtain ⟨b, hb⟩ : ∃ b, φ (.inr 1) = .inl b := by
        rcases hφ2 : φ (.inr 1) with c | c
        · exact ⟨c, rfl⟩
        · exfalso
          obtain ⟨k, hk⟩ := hbij.2 (a⁻¹ * c)
          have h1 := hinl k
          rw [hφ1, rm_inr, hk, mul_inv_cancel_left, ← hφ2] at h1
          exact Sum.inl_ne_inr (φ.injective h1)
      obtain ⟨h, hh⟩ := hbij.2 a
      let α : MulAut H := MulAut.conj a * α0
      have hαk : ∀ k, α k = a * β k * a⁻¹ := fun k => by
        simp [α, MulAut.mul_apply, MulAut.conj_apply, hα0]
      have hform : ∀ v, φ v = deltaPerm α 1 (b * a⁻¹) (rightMul D h v) := by
        intro v
        cases v with
        | inl k =>
          rw [hinl, hφ1, rm_inr, rm_inl, dl_inl, hαk, hβmul, hh]
          group
        | inr k =>
          rw [hinr, hb, rm_inl, rm_inr, dl_inr, hαk, hβmul, hh]
          group
      refine Or.inr ⟨α, 1, b * a⁻¹, h, ?_, hform⟩
      refine (delta_pres_iff D α 1 (b * a⁻¹)).1
        (pres_of_agree D (φ * (rightMul D h)⁻¹) _ fun v => ?_)
      rw [RelIso.mul_apply, hform, RelIso.apply_inv_self]


open Pointwise in
open EdgeTransBiCayley.TwoArc in
theorem solution {H : Type*} [Group H] [Fintype H] [DecidableEq H]
    (D : BiCayData H) (hR : D.R = ∅) (hL : D.L = ∅) (hconn : D.graph.Connected)
    (h1 : (1 : H) ∈ D.S) :
    (∀ φ : D.graph ≃g D.graph,
      (φ ∈ normRH D ∧ φ (.inl 1) = .inl 1 ∧ φ (.inr 1) = .inr 1) ↔
        ∃ α ∈ autStab (D.S.erase 1), ∀ v, φ v = sigmaPerm α 1 v) ∧
    (3 ≤ D.S.card → ¬ IsSArcTransitiveOn D.graph (normRH D) 3) := by
  obtain ⟨P1, -, P3⟩ := prop22 D hconn
  have part1 : ∀ φ : D.graph ≃g D.graph,
      (φ ∈ normRH D ∧ φ (.inl 1) = .inl 1 ∧ φ (.inr 1) = .inr 1) ↔
        ∃ α ∈ autStab (D.S.erase 1), ∀ v, φ v = sigmaPerm α 1 v := by
    intro φ
    constructor
    · rintro ⟨hφ, hl, hr⟩
      rcases P3 φ hφ with ⟨α, g, h, hF, hform⟩ | ⟨α, x, y, h, -, hform⟩
      · have e1 := hform (.inl 1)
        rw [hl, rm_inl, sg_inl, one_mul] at e1
        have hh : α h = 1 := (Sum.inl_injective e1).symm
        have hh1 : h = 1 := by
          have := congrArg α.symm hh
          simpa using this
        have e2 := hform (.inr 1)
        rw [hr, rm_inr, sg_inr, one_mul, hh, mul_one] at e2
        have hg : g = 1 := (Sum.inr_injective e2).symm
        subst hh1 hg
        refine ⟨α, ?_, fun v => ?_⟩
        · show (D.S.erase 1).image α = D.S.erase 1
          have hS : D.S.image α = D.S := by
            have := hF.2.2
            rwa [inv_one, one_smul] at this
          rw [Finset.image_erase α.injective, hS, map_one]
        · rw [hform v, rightMul_one]
          rfl
      · exfalso
        have e1 := hform (.inl 1)
        rw [hl, rm_inl, dl_inl] at e1
        exact Sum.inl_ne_inr e1
    · rintro ⟨α, hα, hform⟩
      have hF : IsF D α 1 := by
        refine ⟨by rw [hR]; simp, by rw [hL]; simp, ?_⟩
        rw [inv_one, one_smul]
        have hα' : (D.S.erase 1).image α = D.S.erase 1 := hα
        rw [← Finset.insert_erase h1, Finset.image_insert, hα', map_one]
      obtain ⟨φ', hφ', hφ'v⟩ := P1 α 1 hF
      have heq : φ = φ' := RelIso.ext fun v => by rw [hform, hφ'v]
      refine ⟨heq ▸ hφ', ?_, ?_⟩
      · rw [hform, sg_inl, map_one]
      · rw [hform, sg_inr, map_one, mul_one]
  refine ⟨part1, fun h3 htrans => ?_⟩
  have h2 : 1 < (D.S.erase 1).card := by
    rw [Finset.card_erase_of_mem h1]; omega
  obtain ⟨s, hs, t, ht, hst⟩ := Finset.one_lt_card.1 h2
  have hs1 := Finset.ne_of_mem_erase hs
  have ht1 := Finset.ne_of_mem_erase ht
  have hsS := Finset.mem_of_mem_erase hs
  have htS := Finset.mem_of_mem_erase ht
  have mkArc : ∀ w : H, w ∈ D.S → w ≠ 1 → ∃ a : SArc D.graph 3,
      a.toFun = ![Sum.inr s, Sum.inl 1, Sum.inr 1, Sum.inl w⁻¹] := by
    intro w hw hw1
    refine ⟨⟨![Sum.inr s, Sum.inl 1, Sum.inr 1, Sum.inl w⁻¹], ?_, ?_⟩, rfl⟩
    · intro i
      fin_cases i
      · show s * 1⁻¹ ∈ D.S
        simpa using hsS
      · show 1 * 1⁻¹ ∈ D.S
        simpa using h1
      · show 1 * (w⁻¹)⁻¹ ∈ D.S
        simpa using hw
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
      · exact hs1
      · exact fun h => hw1 (by first | exact h | exact h.symm | simpa using h | simpa using h.symm)
  obtain ⟨a, ha⟩ := mkArc s hsS hs1
  obtain ⟨b, hb⟩ := mkArc t htS ht1
  obtain ⟨φ, hφ, hφab⟩ := htrans a b
  have e0 := hφab 0
  have e1 := hφab 1
  have e2 := hφab 2
  have e3 := hφab 3
  rw [ha, hb] at e0 e1 e2 e3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at e0 e1 e2 e3
  obtain ⟨α, -, hform⟩ := (part1 φ).1 ⟨hφ, e1, e2⟩
  rw [hform, sg_inr, one_mul] at e0
  rw [hform, sg_inl, map_inv] at e3
  have hαs : α s = s := Sum.inr_injective e0
  rw [hαs] at e3
  exact hst (inv_injective (Sum.inl_injective e3))

#print axioms solution
