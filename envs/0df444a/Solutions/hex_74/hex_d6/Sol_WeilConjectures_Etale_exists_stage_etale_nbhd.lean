-- Prove2me | solution 1 for WeilConjectures.Etale.exists_stage_etale_nbhd
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:49:03.528802+00:00
-- url     : https://prove2.me/submissions/6ed9a59c-1078-420b-9134-5906c6e74819

import Mathlib
import Definitions.hex_04.hex_30.Def_WeilConjectures_Etale_PullbackLimit
import Theorems.hex_58.hex_5d.Thm_WeilConjectures_Etale_ProLim_exists_desc_local

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_stage_etale_nbhd`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry WeilConjectures.Etale WeilConjectures.Etale.ProLim

namespace WeilConjectures.Etale

/-- An étale neighbourhood over a limit descends to a stage -/
theorem _root_.solution {I : Type} [SmallCategory I] [IsCofiltered I] {T X : Scheme.{0}}
    [IsAffine T] [IsAffine X] (Dg : I ⥤ Scheme.{0}) [∀ i, IsAffine (Dg.obj i)]
    (t : ∀ i, Dg.obj i ⟶ T) (ht : ∀ {i j : I} (a : i ⟶ j), Dg.map a ≫ t j = t i) {c : Cone Dg}
    (hc : IsLimit c) (tc : c.pt ⟶ T) (htc : ∀ i, c.π.app i ≫ t i = tc) (f : X ⟶ T)
    {U₂ : Scheme.{0}} (j₂ : U₂ ⟶ pullback f tc) [AlgebraicGeometry.Etale j₂] (u₂ : U₂) :
    ∃ (l : I) (V : Scheme.{0}) (_ : IsAffine V) (g : V ⟶ pullback f (t l))
      (_ : AlgebraicGeometry.Etale g)
      (h : pullback g (pullback.lift (pullback.fst f tc) (pullback.snd f tc ≫ c.π.app l)
        (by rw [Category.assoc, htc, pullback.condition])) ⟶ U₂),
      h ≫ j₂ = pullback.snd _ _ ∧ u₂ ∈ Set.range h := by
  have : IsConnected I := IsCofiltered.isConnected I
  have hL := isLimitPbCone (htw := ht) f tc htc hc
  have : ∀ i, IsAffine ((pbDiagram f Dg t ht).obj i) := fun i ↦
    inferInstanceAs (IsAffine (pullback f (t i)))
  have hj : AlgebraicGeometry.Etale (show U₂ ⟶ (pbCone f Dg t ht tc htc).pt from j₂) :=
    ‹AlgebraicGeometry.Etale j₂›
  obtain ⟨l, V, hV, g, hg, h, hh, hu⟩ := exists_desc_local hL
    (show U₂ ⟶ (pbCone f Dg t ht tc htc).pt from j₂) u₂
  exact ⟨l, V, hV, g, hg, h, hh, hu⟩

end WeilConjectures.Etale
end

end
