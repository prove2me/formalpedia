-- Prove2me | solution 1 for WeilConjectures.Etale.exists_finite_locallyProjective_model
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T00:37:27.670155+00:00
-- url     : https://prove2.me/submissions/f6d223a5-73f9-49d3-a1d2-7d5ebc162123

import Mathlib
import Definitions.hex_3a.hex_20.Def_WeilConjectures_PoincareDuality_FundSuccProjective
import Definitions.hex_4b.hex_d8.Def_WeilConjectures_PoincareDuality_TraceFKQfTrace
import Theorems.hex_cd.hex_e7.Thm_AlgebraicGeometry_toNormalization_isOpenImmersion
import Theorems.hex_6b.hex_02.Thm_WeilConjectures_PoincareDuality_FundSucc_isFinite_fromNormalization_prime

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_finite_locallyProjective_model`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality.TraceFK (Model)

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

private theorem a66m_locallyProjective (K : Type) [Field K] {M W : Scheme.{0}}
    (s : W ⟶ Spec (.of K)) [LocallyOfFiniteType s] (p : M ⟶ W) [IsFinite p] :
    LocallyProjective K p := by
  intro x
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    W.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ

  have h1 : (s.appLE ⊤ V le_top).hom.FiniteType :=
    HasRingHomProperty.appLE (P := @LocallyOfFiniteType) s inferInstance
      ⟨⊤, isAffineOpen_top _⟩ ⟨V, hV⟩ _
  have h2 : (Scheme.ΓSpecIso (.of K)).inv.hom.FiniteType :=
    RingHom.FiniteType.of_surjective _
      (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.symm.surjective
  let φ0 : K →+* Γ(W, V) := (s.appLE ⊤ V le_top).hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom
  have hφ0 : φ0.FiniteType := h1.comp h2
  let _ : Algebra K Γ(W, V) := φ0.toAlgebra
  have hA : Algebra.FiniteType K Γ(W, V) := hφ0
  have : IsNoetherianRing Γ(W, V) := Algebra.FiniteType.isNoetherianRing K Γ(W, V)
  let u : Spec (.of Γ(W, V)) ⟶ W := hV.fromSpec
  have : IsIso (WeilConjectures.TraceFormula.Additivity.PN.toSpec Γ(W, V) 0) := by
    rw [WeilConjectures.TraceFormula.Additivity.PN.toSpec_eq_π]; infer_instance
  have : IsProper (pullback.fst u p ≫ 𝟙 (Spec (.of Γ(W, V)))) := by
    rw [Category.comp_id]; exact MorphismProperty.pullback_fst _ _ inferInstance
  obtain ⟨N, ιZ, hZ, hZπ⟩ := WeilConjectures.PoincareDuality.FundSucc.exists_closedImmersion_PN_of_finite
    (𝟙 (Spec (.of Γ(W, V)))) (pullback.fst u p) 0
    (inv (WeilConjectures.TraceFormula.Additivity.PN.toSpec Γ(W, V) 0)) (IsIso.inv_hom_id _)
  refine ⟨Γ(W, V), inferInstance, inferInstance, hA, u, inferInstance, N, ιZ, hZ, ?_, ?_⟩
  · rw [IsAffineOpen.range_fromSpec]; exact hxV
  · rw [hZπ, Category.comp_id]

/-- A quasi-finite separated morphism of finite type has a finite locally projective model -/
theorem _root_.solution (K : Type) [Field K] {U' W : Scheme.{0}}
    (s : W ⟶ Spec (.of K)) [LocallyOfFiniteType s] (g : U' ⟶ W) [LocallyQuasiFinite g]
    [LocallyOfFiniteType g] [IsSeparated g] [QuasiCompact g] [IsReduced U'] :
    ∃ m : Model g, IsFinite m.p ∧ LocallyProjective K m.p := by
  have : IsOpenImmersion g.toNormalization := toNormalization_isOpenImmersion g
  have hfin : IsFinite g.fromNormalization :=
    WeilConjectures.PoincareDuality.FundSucc.isFinite_fromNormalization_prime K K s g
  let m : Model g :=
    { P := g.normalization
      j := g.toNormalization
      p := g.fromNormalization
      fac := g.toNormalization_fromNormalization }
  exact ⟨m, hfin, a66m_locallyProjective K s g.fromNormalization⟩

end WeilConjectures.Etale
end

end
