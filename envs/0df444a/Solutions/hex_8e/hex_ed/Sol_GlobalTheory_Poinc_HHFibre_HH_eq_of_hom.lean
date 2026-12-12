-- Prove2me | solution 1 for GlobalTheory.Poinc.HHFibre.HH_eq_of_hom
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T12:02:29.896115+00:00
-- url     : https://prove2.me/submissions/7a59c372-8d6c-45df-af8a-daa957ef00b8

import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase

set_option autoImplicit false
set_option maxHeartbeats 4000000

open AlgebraicGeometry CategoryTheory IsLocalRing
open GlobalTheory.ZH GlobalTheory.ZH.RatModel

private theorem stalkHom_pullback {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
    {M Y : RatModel o Ω} {q : Y.Z ⟶ M.Z} (hq : Y.pt ≫ q = M.pt) (w : Y.Z) :
    M.stalkHom (q w) = (Y.stalkHom w).comp (q.stalkMap w).hom := by
  let c : (Spec (CommRingCat.of Ω) : Scheme) := closedPoint Ω
  have naturality (p : Spec (CommRingCat.of Ω) ⟶ M.Z) (hp : p c ⤳ q w) (h : Y.pt ≫ q = p) :
      M.Z.presheaf.stalkSpecializes hp ≫ Scheme.stalkClosedPointTo p =
        q.stalkMap w ≫ Y.Z.presheaf.stalkSpecializes (Y.pt_specializes c w) ≫
          Scheme.stalkClosedPointTo Y.pt := by
    subst p
    rw [Scheme.stalkClosedPointTo_comp]
    exact q.stalkSpecializes_stalkMap_assoc (Y.pt c) w (Y.pt_specializes c w) _
  exact congrArg CommRingCat.Hom.hom (naturality M.pt (M.pt_specializes c (q w)) hq)

private theorem localRing_pullback {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
    {M Y : RatModel o Ω} {q : Y.Z ⟶ M.Z} (hq : Y.pt ≫ q = M.pt) (w : Y.Z) :
    ∃ f : M.O (q w) →+* Y.O w, (∀ a, (f a : Ω) = (a : Ω)) ∧ IsLocalHom f := by
  let f := (Y.stalkEquiv w).toRingHom.comp
    ((q.stalkMap w).hom.comp (M.stalkEquiv (q w)).symm.toRingHom)
  refine ⟨f, ?_, ?_⟩
  · intro a
    change ((Y.stalkEquiv w (q.stalkMap w ((M.stalkEquiv (q w)).symm a))) : Ω) = (a : Ω)
    rw [coe_stalkEquiv, ← RingHom.comp_apply, ← stalkHom_pullback hq w, ← coe_stalkEquiv,
      RingEquiv.apply_symm_apply]
  · refine ⟨fun a ha => ?_⟩
    exact (isUnit_map_iff (M.stalkEquiv (q w)).symm a).1
      ((isUnit_map_iff (q.stalkMap w).hom _).1 ((isUnit_map_iff (Y.stalkEquiv w) _).1 ha))

theorem solution : ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] (S : ThetaSys o Ω)
    (M Y : RatModel o Ω) (q : Y.Z ⟶ M.Z), Y.pt ≫ q = M.pt → M.HasDiv S.th →
      ∀ w : Y.Z, S.HH Y w = S.HH M (q w) := by
  intro o Ω _ _ _ S M Y q hq hdiv w
  obtain ⟨f, hf, hfLocal⟩ := localRing_pullback hq w
  have hle : M.O (q w) ≤ Y.O w := by
    intro a ha
    have hfa := (f ⟨a, ha⟩).property
    rw [hf] at hfa
    exact hfa
  obtain ⟨x₀, h₀⟩ := hdiv (q w)
  have hsupp : S.supI Y w = S.supI M (q w) := by
    ext x
    change Y.Div S.th x w ↔ M.Div S.th x (q w)
    constructor
    · intro hx
      let a : M.O (q w) := ⟨S.th x / S.th x₀, h₀.2 x⟩
      have hfu : IsUnit (f a) := by
        apply (isUnit_O_iff _).2
        rw [hf a]
        change S.th x / S.th x₀ ≠ 0 ∧ (S.th x / S.th x₀)⁻¹ ∈ Y.O w
        rw [inv_div]
        exact ⟨div_ne_zero hx.1 h₀.1, hx.2 x₀⟩
      have hinv := ((isUnit_O_iff a).1 ((isUnit_map_iff f a).1 hfu)).2
      refine ⟨hx.1, fun j => ?_⟩
      have hratio : S.th j / S.th x = S.th j / S.th x₀ * (S.th x / S.th x₀)⁻¹ := by
        rw [inv_div, div_mul_div_comm, mul_comm (S.th x₀) (S.th x),
          mul_div_mul_right _ _ h₀.1]
      rw [hratio]
      exact mul_mem (h₀.2 j) hinv
    · intro hx
      exact ⟨hx.1, fun j => hle (hx.2 j)⟩
  exact congrArg AddSubgroup.closure hsupp
