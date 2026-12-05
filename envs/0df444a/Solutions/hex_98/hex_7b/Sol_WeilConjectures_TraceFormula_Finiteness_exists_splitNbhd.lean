-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.exists_splitNbhd
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:42:17.598888+00:00
-- url     : https://prove2.me/submissions/5c53d24f-422f-4e21-bb3d-dce6bcc578e1

import Mathlib
import Definitions.hex_3a.hex_c5.Def_WeilConjectures_TraceFormula_FinitenessTraceLocal
import Theorems.hex_95.hex_1f.Thm_WeilConjectures_Etale_exists_splitCover_nbhd

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.exists_splitNbhd`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

variable {X Y : Scheme.{u}} (π : Y ⟶ X) [AlgebraicGeometry.Etale π]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in

/-- Finite étale covers split étale-locally -/
theorem _root_.solution [IsFinite π] (W : X.Etale) (w : W.left) :
    ∃ D : SplitNbhd π W, w ∈ Set.range D.k.left := by
  have : AlgebraicGeometry.Etale W.hom := W.prop
  obtain ⟨V, g, hg, hw, ⟨S⟩⟩ := exists_splitCover_nbhd (pullback.fst W.hom π) w
  let V' : X.Etale := MorphismProperty.Over.mk ⊤ (g ≫ W.hom) inferInstance
  let k : V' ⟶ W := MorphismProperty.Over.homMk g rfl trivial
  let e : pullback (pullback.fst W.hom π) g ≅ pullback (g ≫ W.hom) π :=
    pullbackSymmetry _ _ ≪≫ pullbackRightPullbackFstIso W.hom π g
  have he : e.hom ≫ pullback.fst (g ≫ W.hom) π = pullback.snd (pullback.fst W.hom π) g := by
    simp [e]
  have hσ' : ∀ i, (S.σ i ≫ e.hom) ≫ pullback.fst (g ≫ W.hom) π = 𝟙 V := by
    intro i
    rw [Category.assoc, he, S.σ_π]
  let τ : Fin S.n → (V' ⟶ bcE π V') := fun i ↦ MorphismProperty.Over.homMk (S.σ i ≫ e.hom) (by
    change (S.σ i ≫ e.hom) ≫ pullback.snd (g ≫ W.hom) π ≫ π = g ≫ W.hom
    rw [← pullback.condition, ← Category.assoc, hσ', Category.id_comp]) trivial
  refine ⟨⟨V', k, S.n, τ, hσ', fun i ↦ ?_, fun y ↦ ?_, fun i j hij ↦ ?_⟩, hw⟩
  · change IsOpenImmersion (S.σ i ≫ e.hom)
    infer_instance
  · obtain ⟨i, z, hz⟩ := S.cover (e.inv y)
    refine ⟨i, z, ?_⟩
    change (S.σ i ≫ e.hom) z = y
    rw [Scheme.Hom.comp_apply, hz, ← Scheme.Hom.comp_apply, e.inv_hom_id]
    rfl
  · change Disjoint (Set.range (S.σ i ≫ e.hom)) (Set.range (S.σ j ≫ e.hom))
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Hom.comp_base,
      TopCat.coe_comp, Set.range_comp]
    exact (Set.disjoint_image_iff e.hom.homeomorph.injective).2 (S.disjoint i j hij)

namespace SplitNbhd

variable {π} {W : X.Etale} (D : SplitNbhd π W)

section Fib

variable {Ω : Type u}
  [Field Ω]

variable [IsSepClosed Ω]

end Fib

end SplitNbhd

end WeilConjectures.TraceFormula.Finiteness
end

end
