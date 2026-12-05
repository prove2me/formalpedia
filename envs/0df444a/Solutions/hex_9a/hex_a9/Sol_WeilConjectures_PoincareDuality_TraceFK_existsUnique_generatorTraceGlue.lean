-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.existsUnique_generatorTraceGlue
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:16:21.976161+00:00
-- url     : https://prove2.me/submissions/768cc658-5cda-4481-9fab-a1a4776de498

import Mathlib
import Definitions.hex_23.hex_a8.Def_WeilConjectures_PoincareDuality_TraceFKCompactCoproductHeavy
import Theorems.hex_5c.hex_40.Thm_WeilConjectures_PoincareDuality_TraceFK_compactH_coequalizer_bounded

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.existsUnique_generatorTraceGlue`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.PoincareDuality.TraceFK

/-- Gluing traces on a presentation -/
theorem _root_.solution
    (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
    (p : P ⟶ Spec (.of K)) [IsProper p]
    (hproj : TraceFormula.Additivity.LocallyProjective K p)
    (d : ℕ) [SmoothOfRelativeDimension d (j ≫ p)]
    {I J : Type} {G : I → SmallEtaleAbelianSheaf U}
    {F : J → SmallEtaleAbelianSheaf U} [HasCoproduct G] [HasCoproduct F]
    {V : SmallEtaleAbelianSheaf U}
    (s t : J → I) (l : ∀ k, F k ⟶ G (s k)) (r : ∀ k, F k ⟶ G (t k))
    (v : ∀ i, G i ⟶ V)
    (h : Sigma.desc (fun k ↦ l k ≫ Sigma.ι G (s k)) ≫ Sigma.desc v =
      Sigma.desc (fun k ↦ r k ≫ Sigma.ι G (t k)) ≫ Sigma.desc v)
    (hc : IsColimit (Cofork.ofπ (Sigma.desc v) h))
    (N : ℕ) (hF : ℓ ^ N • 𝟙 (∐ F) = 0) (hG : ℓ ^ N • 𝟙 (∐ G) = 0)
    {A : Ab.{1}} (u : ∀ i, (compactH j (2 * d)).obj (G i) ⟶ A)
    (hu : ∀ k, (compactH j (2 * d)).map (l k) ≫ u (s k) =
      (compactH j (2 * d)).map (r k) ≫ u (t k)) :
    ∃! τ : (compactH j (2 * d)).obj V ⟶ A,
      ∀ i, (compactH j (2 * d)).map (v i) ≫ τ = u i := by
  haveI : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace p
  haveI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian (f := p)
  let H := compactH j (2 * d)
  let L := Sigma.desc (fun k ↦ l k ≫ Sigma.ι G (s k))
  let R := Sigma.desc (fun k ↦ r k ≫ Sigma.ι G (t k))
  let q := Sigma.desc v
  let hGsum := compactHCoproduct j (2 * d) G
  let hFsum := compactHCoproduct j (2 * d) F
  let b : H.obj (∐ G) ⟶ A := Cofan.IsColimit.desc hGsum u
  have hι (i : I) : H.map (Sigma.ι G i) ≫ b = u i :=
    Cofan.IsColimit.fac hGsum u i
  have hface : H.map L ≫ b = H.map R ≫ b := by
    apply Cofan.IsColimit.hom_ext hFsum
    intro k
    change H.map (Sigma.ι F k) ≫ (H.map L ≫ b) =
      H.map (Sigma.ι F k) ≫ (H.map R ≫ b)
    rw [← Category.assoc, ← Category.assoc, ← H.map_comp, ← H.map_comp]
    simp only [L, R, Sigma.ι_desc, H.map_comp, Category.assoc, hι]
    exact hu k
  obtain ⟨hm⟩ := compactH_coequalizer_bounded ℓ hℓ j p hproj d
    (Cofork.ofπ q h) hc N hF hG
  let τ := Cofork.IsColimit.desc hm b hface
  have hτ : H.map q ≫ τ = b := Cofork.IsColimit.π_desc' hm b hface
  have hq (i : I) : H.map (Sigma.ι G i) ≫ H.map q = H.map (v i) := by
    rw [← H.map_comp]
    change H.map (Sigma.ι G i ≫ Sigma.desc v) = H.map (v i)
    rw [Sigma.ι_desc]
  refine ⟨τ, fun i ↦ ?_, fun τ' hτ' ↦ ?_⟩
  · change H.map (v i) ≫ τ = u i
    rw [← hq, Category.assoc, hτ, hι]
  · apply Cofork.IsColimit.hom_ext hm
    change H.map q ≫ τ' = H.map q ≫ τ
    rw [hτ]
    apply Cofan.IsColimit.hom_ext hGsum
    intro i
    change H.map (Sigma.ι G i) ≫ (H.map q ≫ τ') = H.map (Sigma.ι G i) ≫ b
    rw [← Category.assoc, hq, hτ', hι]

end WeilConjectures.PoincareDuality.TraceFK
end

end
