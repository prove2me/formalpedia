-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.AcycLocal.idemDiesLocally_of_milnor
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:35:17.443081+00:00
-- url     : https://prove2.me/submissions/94a15dfb-4423-46f3-a074-889aaffc83d7

import Mathlib
import Definitions.hex_6d.hex_25.Def_WeilConjectures_PoincareDuality_AcycLocal

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.AcycLocal.idemDiesLocally_of_milnor`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.PoincareDuality.AcycLocal

open WeilConjectures.Etale

attribute [instance] EtNbhd.etale

section Local

variable {A : Type}
  [CommRing A]
  {K : Type}
  [Field K]
  (t : Spec (.of K) ⟶ Spec (.of A))
  {X : Scheme.{0}}
  (f : X ⟶ Spec (.of A))
  {Ω : Type}
  [Field Ω]
  (a : Spec (.of Ω) ⟶ X)

end Local

section Milnor

variable {A : Type} [CommRing A] {K : Type} [Field K] (t : Spec (.of K) ⟶ Spec (.of A))

variable {Y : Scheme.{0}} (f : Y ⟶ Spec (.of A)) {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (a : Spec (.of Ω) ⟶ Y)

lemma milnor_idem_stage (h : MilnorConnected t f a) (V : (Nbhd a)ᵒᵖ)
    (x : (milnorDiagram t f a).obj V) (hx : IsIdempotentElem x) :
    ∃ (k : (Nbhd a)ᵒᵖ) (φ : V ⟶ k),
      (milnorDiagram t f a).map φ x = 0 ∨ (milnorDiagram t f a).map φ x = 1 := by
  have hidem : IsIdempotentElem ((colimit.ι (milnorDiagram t f a) V).hom x) :=
    hx.map (colimit.ι (milnorDiagram t f a) V).hom
  rcases h _ hidem with h0 | h1
  · have e0 : (colimit.ι (milnorDiagram t f a) V).hom x =
        (colimit.ι (milnorDiagram t f a) V).hom 0 := by rw [h0, map_zero]
    obtain ⟨k, φ, ψ, hk⟩ := (Concrete.colimit_rep_eq_iff_exists (milnorDiagram t f a) x 0).1 e0
    refine ⟨k, φ, Or.inl ?_⟩
    rw [hk]; exact map_zero _
  · have e1 : (colimit.ι (milnorDiagram t f a) V).hom x =
        (colimit.ι (milnorDiagram t f a) V).hom 1 := by rw [h1, map_one]
    obtain ⟨k, φ, ψ, hk⟩ := (Concrete.colimit_rep_eq_iff_exists (milnorDiagram t f a) x 1).1 e1
    refine ⟨k, φ, Or.inr ?_⟩
    rw [hk]; exact map_one _

/-- Idempotents die locally if the Milnor ring is connected -/
theorem _root_.solution (h : MilnorConnected t f a) : IdemDiesLocally t f a := by
  classical
  intro N _ n e he
  let V₀ : Nbhd a := ⟨Scheme.Etale.mk N.u, Over.homMk N.l N.fac⟩
  let D := milnorDiagram t f a
  have key : ∀ i, ∃ (k : (Nbhd a)ᵒᵖ) (φ : Opposite.op V₀ ⟶ k),
      D.map φ (e i) = 0 ∨ D.map φ (e i) = 1 := fun i ↦
    milnor_idem_stage t f a h (Opposite.op V₀) (e i) (he i)
  choose k φ hk using key
  let O : Finset (Nbhd a)ᵒᵖ := insert (Opposite.op V₀) (Finset.univ.image k)
  have hV₀ : Opposite.op V₀ ∈ O := Finset.mem_insert_self _ _
  have hk' : ∀ i, k i ∈ O := fun i ↦
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  let H : Finset (Σ' (X Y : (Nbhd a)ᵒᵖ) (_ : X ∈ O) (_ : Y ∈ O), X ⟶ Y) :=
    Finset.univ.image fun i ↦ ⟨Opposite.op V₀, k i, hV₀, hk' i, φ i⟩
  let τ := IsFiltered.toSup O H hV₀
  have hτ : ∀ i, D.map τ (e i) = 0 ∨ D.map τ (e i) = 1 := by
    intro i
    have hc : φ i ≫ IsFiltered.toSup O H (hk' i) = τ :=
      IsFiltered.toSup_commutes O H hV₀ (hk' i)
        (Finset.mem_image_of_mem (fun i ↦ (⟨Opposite.op V₀, k i, hV₀, hk' i, φ i⟩ :
          Σ' (X Y : (Nbhd a)ᵒᵖ) (_ : X ∈ O) (_ : Y ∈ O), X ⟶ Y)) (Finset.mem_univ i))
    have hm : D.map τ (e i) = D.map (IsFiltered.toSup O H (hk' i)) (D.map (φ i) (e i)) := by
      rw [← hc, D.map_comp]; rfl
    rw [hm]
    rcases hk i with h0 | h1
    · left; rw [h0]; exact map_zero _
    · right; rw [h1]; exact map_one _
  let T : Nbhd a := (IsFiltered.sup O H).unop
  let w : T.1.left ⟶ N.U := τ.unop.1.left
  have hl : T.2.left ≫ w = N.l := congrArg (fun x ↦ Over.Hom.left x) τ.unop.2
  refine ⟨T.1.left, w, (inferInstance : AlgebraicGeometry.Etale τ.unop.1.left), T.2.left, hl, fun i ↦ ?_⟩
  have gen : ∀ (g'' : T.1.left ⟶ Spec (.of A)) (hg : g'' = w ≫ N.u ≫ f),
      ((fibMap' t (N.u ≫ f) g'' w hg).appTop (e i) = 0 ∨
        (fibMap' t (N.u ≫ f) g'' w hg).appTop (e i) = 1) →
      ((fibMap t (N.u ≫ f) w).appTop (e i) = 0 ∨ (fibMap t (N.u ≫ f) w).appTop (e i) = 1) := by
    rintro g'' rfl hP
    exact hP
  exact gen (T.1.hom ≫ f) (nbhd_wf f a τ.unop) (hτ i)

end Milnor

section Kummer

variable {A : Type} [CommRing A] {K : Type} [Field K] (t : Spec (.of K) ⟶ Spec (.of A))
  {X : Scheme.{0}} (f : X ⟶ Spec (.of A)) {Ω : Type} [Field Ω] (a : Spec (.of Ω) ⟶ X)

end Kummer

end WeilConjectures.PoincareDuality.AcycLocal
end

end
