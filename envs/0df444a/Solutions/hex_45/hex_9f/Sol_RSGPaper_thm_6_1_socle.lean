-- Prove2me | solution 1 for RSGPaper.thm_6_1_socle
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-29T02:17:46.476148+00:00
-- url     : https://prove2.me/submissions/c62f91f5-4dcb-4554-aa3f-7daeec8d2cdc

import Definitions.hex_c8.hex_d3.Def_rsg_paper_primitive
import Theorems.hex_f4.hex_37.Thm_RSGPaper_thm_3_2_supporting_subgroup_criterion
import Mathlib.GroupTheory.GroupAction.Blocks
import Mathlib.Tactic.Group

open RSGRecognition

set_option autoImplicit false

namespace RSGPaper.Thm61S

open RSGPaper

variable {V : Type} [Finite V] {G : SimpleGraph V} {σ : Index G → GraphAut G}

lemma witness_le_aut (σ : Index G → GraphAut G) :
    witnessGroup G IndexKind.full σ ≤ GraphAut G :=
  (Subgroup.closure_le _).mpr (by rintro _ ⟨a, rfl⟩; exact (σ a).property)

/-- Equivariance of vertex labels under the witness group. -/
lemma label_conj (hσ : IsSystem G IndexKind.full σ) {h : Equiv.Perm V}
    (hh : h ∈ witnessGroup G IndexKind.full σ) (x : V) :
    vertexLabel σ (h x) = h * vertexLabel σ x * h⁻¹ := by
  have hS := ((thm_3_2_supporting_subgroup_criterion G IndexKind.full).2.1 σ hσ).2
    ⟨h, witness_le_aut σ hh⟩ hh (.inl x)
  exact congrArg Subtype.val hS

lemma label_mem (x : V) : vertexLabel σ x ∈ witnessGroup G IndexKind.full σ :=
  Subgroup.subset_closure ⟨.inl x, rfl⟩

lemma label_sq (hσ : IsSystem G IndexKind.full σ) (x : V) :
    vertexLabel σ x * vertexLabel σ x = 1 := by
  have := (hσ.1 (.inl x)).1
  exact congrArg Subtype.val this

/-- A nontrivial normal subgroup of a primitive witness group is transitive. -/
lemma transitive_of_normal (hσ : IsPrimitiveSystem G σ) {K : Subgroup (Equiv.Perm V)}
    (hKW : K ≤ witnessGroup G IndexKind.full σ) (hK1 : K ≠ ⊥)
    (hKn : ∀ h ∈ witnessGroup G IndexKind.full σ, ∀ k ∈ K, h * k * h⁻¹ ∈ K) :
    ∀ x y : V, ∃ k ∈ K, k x = y := by
  classical
  set W := witnessGroup G IndexKind.full σ
  haveI : MulAction.IsPreprimitive W V := hσ.2
  let K' : Subgroup W := K.subgroupOf W
  haveI : K'.Normal := ⟨fun n hn g => by
    show (g * n * g⁻¹ : W).val ∈ K
    exact hKn g.val g.property n.val hn⟩
  obtain ⟨k, hk⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hK1
  have hk₀ : k.val ∈ K := k.property
  have hk₀1 : k.val ≠ 1 := fun h => hk (Subtype.ext h)
  set k₀ := k.val
  obtain ⟨a, ha⟩ : ∃ a, k₀ a ≠ a := by
    by_contra h
    push Not at h
    exact hk₀1 (Equiv.ext h)
  have hblock := MulAction.IsBlock.orbit_of_normal (G := W) (N := K') a
  have htriv := MulAction.IsPreprimitive.isTrivialBlock_of_isBlock hblock
  have hk₀' : (⟨⟨k₀, hKW hk₀⟩, hk₀⟩ : K') • a ∈ MulAction.orbit K' a := MulAction.mem_orbit _ _
  have huniv : MulAction.orbit K' a = Set.univ := by
    rcases htriv with hsub | huniv
    · exfalso
      exact ha (hsub hk₀' (MulAction.mem_orbit_self a))
    · exact huniv
  have hall : ∀ y, ∃ k ∈ K, k a = y := by
    intro y
    have : y ∈ MulAction.orbit K' a := by rw [huniv]; trivial
    obtain ⟨k, rfl⟩ := this
    exact ⟨k.val.val, k.property, rfl⟩
  intro x y
  obtain ⟨k₁, hk₁, rfl⟩ := hall x
  obtain ⟨k₂, hk₂, rfl⟩ := hall y
  exact ⟨k₂ * k₁⁻¹, K.mul_mem hk₂ (K.inv_mem hk₁), by simp⟩

/-- A normal transitive subgroup contains the displacement group. -/
lemma displacement_le (hσ : IsSystem G IndexKind.full σ) {K : Subgroup (Equiv.Perm V)}
    (hKW : K ≤ witnessGroup G IndexKind.full σ)
    (hKn : ∀ h ∈ witnessGroup G IndexKind.full σ, ∀ k ∈ K, h * k * h⁻¹ ∈ K) (o : V)
    (htr : ∀ x : V, ∃ k ∈ K, k o = x) :
    displacementGroup (vertexLabel σ) ≤ K := by
  rw [displacementGroup, Subgroup.closure_le]
  rintro _ ⟨⟨x, y⟩, rfl⟩
  obtain ⟨kx, hkx, rfl⟩ := htr x
  obtain ⟨ky, hky, rfl⟩ := htr y
  simp only
  rw [label_conj hσ (hKW hkx), label_conj hσ (hKW hky)]
  set s := vertexLabel σ o
  have hs : s⁻¹ = s := inv_eq_of_mul_eq_one_right (label_sq hσ o)
  have hmid : s * (kx⁻¹ * ky) * s⁻¹ ∈ K :=
    hKn s (label_mem o) _ (K.mul_mem (K.inv_mem hkx) hky)
  have : kx * s * kx⁻¹ * (ky * s * ky⁻¹) = kx * (s * (kx⁻¹ * ky) * s⁻¹) * ky⁻¹ := by
    rw [hs]; group
  rw [this]
  exact K.mul_mem (K.mul_mem hkx hmid) (K.inv_mem hky)

lemma displacement_le_W :
    displacementGroup (vertexLabel σ) ≤ witnessGroup G IndexKind.full σ := by
  rw [displacementGroup, Subgroup.closure_le]
  rintro _ ⟨⟨x, y⟩, rfl⟩
  exact Subgroup.mul_mem _ (label_mem x) (label_mem y)

lemma displacement_normal (hσ : IsSystem G IndexKind.full σ) :
    ∀ h ∈ witnessGroup G IndexKind.full σ, ∀ m ∈ displacementGroup (vertexLabel σ),
      h * m * h⁻¹ ∈ displacementGroup (vertexLabel σ) := by
  intro h hh m hm
  induction hm using Subgroup.closure_induction with
  | mem z hz =>
    obtain ⟨⟨x, y⟩, rfl⟩ := hz
    have : h * (vertexLabel σ x * vertexLabel σ y) * h⁻¹ =
        vertexLabel σ (h x) * vertexLabel σ (h y) := by
      rw [label_conj hσ hh, label_conj hσ hh]; group
    rw [this]
    exact Subgroup.subset_closure ⟨(h x, h y), rfl⟩
  | one => simp
  | mul a b _ _ ha hb =>
    have : h * (a * b) * h⁻¹ = (h * a * h⁻¹) * (h * b * h⁻¹) := by group
    rw [this]; exact Subgroup.mul_mem _ ha hb
  | inv a _ ha =>
    have : h * a⁻¹ * h⁻¹ = (h * a * h⁻¹)⁻¹ := by group
    rw [this]; exact Subgroup.inv_mem _ ha

lemma displacement_ne_bot (hσ : IsSystem G IndexKind.full σ) (hedge : G.edgeSet.Nonempty) :
    displacementGroup (vertexLabel σ) ≠ ⊥ := by
  intro hbot
  obtain ⟨e, he⟩ := hedge
  induction e using Sym2.ind with
  | h u v =>
    have huv : G.Adj u v := he
    have hmem : vertexLabel σ u * vertexLabel σ v ∈ displacementGroup (vertexLabel σ) :=
      Subgroup.subset_closure ⟨(u, v), rfl⟩
    rw [hbot, Subgroup.mem_bot] at hmem
    have hsv := label_sq hσ v
    have heq : vertexLabel σ u = vertexLabel σ v := by
      calc vertexLabel σ u = vertexLabel σ u * vertexLabel σ v * vertexLabel σ v := by
            rw [mul_assoc, hsv, mul_one]
        _ = vertexLabel σ v := by rw [hmem, one_mul]
    obtain ⟨-, -, -, hmove⟩ := hσ.1 (.inl u)
    obtain ⟨-, -, hfix, -⟩ := hσ.1 (.inl v)
    apply hmove v huv
    change vertexLabel σ u v = v
    rw [heq]
    exact hfix

end RSGPaper.Thm61S

open RSGPaper RSGPaper.Thm61S in
theorem solution {V : Type} [Finite V] (G : SimpleGraph V) (hconn : G.Connected)
    (hedge : G.edgeSet.Nonempty) (σ : Index G → GraphAut G) (hσ : IsPrimitiveSystem G σ) :
    IsMinimalNormalIn (displacementGroup (vertexLabel σ)) (witnessGroup G IndexKind.full σ) ∧
      ∀ M : Subgroup (Equiv.Perm V), IsMinimalNormalIn M (witnessGroup G IndexKind.full σ) →
        M = displacementGroup (vertexLabel σ) := by
  obtain ⟨o⟩ := hconn.nonempty
  have hN1 := displacement_ne_bot hσ.1 hedge
  have hNn := displacement_normal hσ.1
  -- every normal transitive subgroup contains `N`
  have key : ∀ K : Subgroup (Equiv.Perm V), K ≤ witnessGroup G IndexKind.full σ → K ≠ ⊥ →
      (∀ h ∈ witnessGroup G IndexKind.full σ, ∀ k ∈ K, h * k * h⁻¹ ∈ K) →
      displacementGroup (vertexLabel σ) ≤ K := by
    intro K hKW hK1 hKn
    have htr := transitive_of_normal hσ hKW hK1 hKn
    exact displacement_le hσ.1 hKW hKn o (fun x => htr o x)
  refine ⟨⟨displacement_le_W, hN1, hNn, ?_⟩, ?_⟩
  · intro K hKN hK1 hKn
    exact le_antisymm hKN (key K (hKN.trans displacement_le_W) hK1 hKn)
  · rintro M ⟨hMW, hM1, hMn, hMmin⟩
    exact (hMmin _ (key M hMW hM1 hMn) hN1 hNn).symm
