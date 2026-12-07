-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Twist.twistedField_fg
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T15:11:52.905488+00:00
-- url     : https://prove2.me/submissions/2ba8f7fb-ac01-4499-b7e2-f6bea8f60f58

import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Basic
import Definitions.hex_cd.hex_fb.Def_WeilConjectures_CurveTrace_TwistRootDescent
import Theorems.hex_b8.hex_eb.Thm_AlgebraicCurve_exists_isCurveOver_adjoin_range_eq_top_apply_algEquiv_eq_pow_of_pow_eq_one
import Theorems.hex_9a.hex_04.Thm_AlgebraicCurve_exists_transcendental_isSeparable_of_finrank_kaehlerDifferential_eq_one
import Theorems.hex_ce.hex_10.Thm_AlgebraicCurve_isCurveOver_of_transcendental_of_isSeparable
import Theorems.hex_b8.hex_32.Thm_WeilConjectures_CurveTrace_Twist_fg_of_finiteDimensional
set_option autoImplicit false

section

noncomputable section

set_option autoImplicit false

open IntermediateField AlgebraicCurve

namespace WeilConjectures.CurveTrace.Twist

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

universe u

section Cyclic

variable {k : Type} {F₀ : Type u} [Field k] [Fintype k] [Field F₀] [Algebra k F₀]
  (p : ℕ) [Fact p.Prime] [CharP F₀ p] (m o : ℕ) (ho : 0 < o)
  (hcard : Fintype.card k = (p ^ m) ^ o) (hm : 0 < m)
  (γ : RingAut F₀) (hγo : γ ^ o = 1)
  (hγk : ∀ a : k, (γ (algebraMap k F₀ a)) ^ (p ^ m) = algebraMap k F₀ a)

include ho hγo in
theorem _root_.WeilConjectures.CurveTrace.Twist.finite_zpowers_gamma : Finite (Subgroup.zpowers γ) :=
  (isOfFinOrder_iff_pow_eq_one.2 ⟨o, ho, hγo⟩).finite_zpowers

variable [CharP k p]

section Card

open Polynomial

variable (k)

end Card

include hcard ho hm hγo hγk in
theorem _root_.solution (hfg : ∃ s : Finset F₀, adjoin k (s : Set F₀) = ⊤) :
    letI := WeilConjectures.CurveTrace.Twist.twistedAlgebra p m γ hγk
    ∃ s : Finset (WeilConjectures.CurveTrace.Twist.twistedField γ),
      adjoin (WeilConjectures.CurveTrace.Twist.smallConstants p m (k := k)) (s : Set (WeilConjectures.CurveTrace.Twist.twistedField γ)) = ⊤ := by
  classical
  letI := WeilConjectures.CurveTrace.Twist.twistedAlgebra p m γ hγk
  haveI := WeilConjectures.CurveTrace.Twist.finite_zpowers_gamma o ho γ hγo
  haveI : IsScalarTower (WeilConjectures.CurveTrace.Twist.smallConstants p m (k := k)) (WeilConjectures.CurveTrace.Twist.twistedField γ) F₀ :=
    IsScalarTower.of_algebraMap_eq (fun x => by
      rw [IsScalarTower.algebraMap_apply (WeilConjectures.CurveTrace.Twist.smallConstants p m (k := k)) k F₀ x]
      rfl)
  let M : IntermediateField (WeilConjectures.CurveTrace.Twist.smallConstants p m (k := k)) F₀ :=
    Subfield.toIntermediateField (WeilConjectures.CurveTrace.Twist.twistedField γ) (fun a => by
      rw [IsScalarTower.algebraMap_apply (WeilConjectures.CurveTrace.Twist.smallConstants p m (k := k)) (WeilConjectures.CurveTrace.Twist.twistedField γ) F₀]
      exact Subtype.mem _)
  haveI : FiniteDimensional M F₀ := inferInstanceAs (FiniteDimensional (WeilConjectures.CurveTrace.Twist.twistedField γ) F₀)
  have htop : (⊤ : IntermediateField (WeilConjectures.CurveTrace.Twist.smallConstants p m (k := k)) F₀).FG := by
    obtain ⟨s, hs⟩ := hfg
    refine fg_def.2 ⟨Set.range (algebraMap k F₀) ∪ s, (Set.finite_range _).union s.finite_toSet, ?_⟩
    set A := adjoin (WeilConjectures.CurveTrace.Twist.smallConstants p m (k := k)) (Set.range (algebraMap k F₀) ∪ (s : Set F₀))
    let A' : IntermediateField k F₀ := Subfield.toIntermediateField A.toSubfield
      (fun a => show algebraMap k F₀ a ∈ A from
        subset_adjoin (WeilConjectures.CurveTrace.Twist.smallConstants p m (k := k)) _ (Set.mem_union_left _ ⟨a, rfl⟩))
    have hle : adjoin k (s : Set F₀) ≤ A' :=
      adjoin_le_iff.2 (fun x hx => show x ∈ A from
        subset_adjoin (WeilConjectures.CurveTrace.Twist.smallConstants p m (k := k)) _ (Set.mem_union_right _ hx))
    rw [hs] at hle
    exact eq_top_iff.2 (fun x _ => hle (Set.mem_univ x))
  obtain ⟨u, hu⟩ := WeilConjectures.CurveTrace.Twist.fg_of_finiteDimensional M htop
  have huT : ∀ x ∈ u, x ∈ WeilConjectures.CurveTrace.Twist.twistedField γ := fun x hx => by
    have : x ∈ M := hu ▸ subset_adjoin _ _ hx
    exact this
  refine ⟨u.subtype (· ∈ WeilConjectures.CurveTrace.Twist.twistedField γ), ?_⟩
  let f := IsScalarTower.toAlgHom (WeilConjectures.CurveTrace.Twist.smallConstants p m (k := k)) (WeilConjectures.CurveTrace.Twist.twistedField γ) F₀
  apply map_injective f
  rw [adjoin_map]
  have himg : (f '' ((u.subtype (· ∈ WeilConjectures.CurveTrace.Twist.twistedField γ) : Finset (WeilConjectures.CurveTrace.Twist.twistedField γ)) : Set _)) = u := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (Finset.mem_subtype.1 hy)
    · intro hx
      exact ⟨⟨x, huT x hx⟩, Finset.mem_subtype.2 hx, rfl⟩
  rw [himg, hu]
  ext x
  simp only [mem_map, mem_top, true_and]
  constructor
  · intro hx; exact ⟨⟨x, hx⟩, rfl⟩
  · rintro ⟨y, rfl⟩; exact y.2

end Cyclic

section Root

end Root

end WeilConjectures.CurveTrace.Twist

end

end
