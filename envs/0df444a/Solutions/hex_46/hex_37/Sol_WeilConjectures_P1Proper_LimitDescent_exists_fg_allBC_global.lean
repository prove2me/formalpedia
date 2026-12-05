-- Prove2me | solution 1 for WeilConjectures.P1Proper.LimitDescent.exists_fg_allBC_global
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T19:38:25.278224+00:00
-- url     : https://prove2.me/submissions/db2213fd-d8dc-40af-a3d8-1c53b60643ac

import Mathlib
import Definitions.hex_00.hex_53.Def_WeilConjectures_P1Proper_LimitDescentScheme
import Definitions.hex_c0.hex_30.Def_WeilConjectures_P1Proper_LimitDescentGlobalHeavy
import Theorems.hex_99.hex_9c.Thm_WeilConjectures_P1Proper_LimitDescent_exists_fg_allBC_of_affine

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.P1Proper.LimitDescent.exists_fg_allBC_global`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

namespace WeilConjectures.P1Proper.LimitDescent

set_option backward.isDefEq.respectTransparency.types false

universe u

variable {R₀ : Type u} [CommRing R₀] {B : Type u} [CommRing B] [Algebra R₀ B]

/-- Finite étaleness descends to a finitely generated subalgebra (global form) -/
theorem _root_.solution [IsNoetherianRing R₀] {Y Z Z_B : Scheme.{u}} (g : Y ⟶ Z)
    (fZ : Z ⟶ Spec (CommRingCat.of R₀)) [QuasiCompact fZ] [QuasiSeparated fZ]
    [LocallyOfFiniteType fZ] [QuasiCompact g] [QuasiSeparated g] [LocallyOfFiniteType g]
    {iB : Z_B ⟶ Z} {sB : Z_B ⟶ Spec (CommRingCat.of B)}
    (hsqB : IsPullback iB sB fZ (Spec.map (CommRingCat.ofHom (algebraMap R₀ B))))
    (hB : AllBC FinEt g iB) :
    ∃ T : Subalgebra R₀ B, T.FG ∧ ∀ T' : Subalgebra R₀ B, T ≤ T' →
      ∀ {Z' : Scheme.{u}} (i : Z' ⟶ Z) (s : Z' ⟶ Spec (CommRingCat.of T')),
        IsPullback i s fZ (Spec.map (CommRingCat.ofHom (algebraMap R₀ T'))) → AllBC FinEt g i := by
  classical
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace fZ
  let 𝒰 := Z.affineCover.finiteSubcover
  let j : ∀ k, Spec Γ(𝒰.X k, ⊤) ⟶ Z := fun k ↦ (𝒰.X k).isoSpec.inv ≫ 𝒰.f k
  have hloc := fun k ↦ exists_fg_chart g fZ hsqB hB _ (j k)
  choose T hT H using hloc
  refine ⟨Finset.univ.sup T, ?_, fun T' hT' Z' i s sq ↦ ?_⟩
  · exact Finset.sup_induction (p := fun T : Subalgebra R₀ B ↦ T.FG) Subalgebra.fg_bot
      (fun _ h₁ _ h₂ ↦ h₁.sup h₂) fun k _ ↦ hT k
  intro Y' a g' sqg
  have hk : ∀ k : 𝒰.I₀, FinEt (Scheme.Cover.pullbackHom (𝒰.pullback₁ i) g' k) := by
    intro k
    let m := pullback.fst i (𝒰.f k)
    let w := pullback.snd i (𝒰.f k) ≫ (𝒰.X k).isoSpec.hom
    have hmw : m ≫ i = w ≫ j k := by simp [m, w, j, pullback.condition]
    have Hg : AllBC FinEt g (m ≫ i) := by
      rw [hmw]
      refine H k T' ((Finset.le_sup (Finset.mem_univ k)).trans hT') w (m ≫ s) ?_
      rw [← Category.assoc, ← hmw, Category.assoc, Category.assoc, sq.w]
    exact Hg _ _ ((IsPullback.of_hasPullback g' m).paste_horiz sqg)
  refine ⟨?_, ?_⟩
  · rw [IsZariskiLocalAtTarget.iff_of_openCover (P := @IsFinite) (𝒰.pullback₁ i)]
    exact fun k ↦ (hk k).1
  · rw [IsZariskiLocalAtTarget.iff_of_openCover (P := @Etale) (𝒰.pullback₁ i)]
    exact fun k ↦ (hk k).2

end WeilConjectures.P1Proper.LimitDescent
end

end
