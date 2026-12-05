-- Prove2me | solution 1 for WeilConjectures.Etale.higher_openCounit_jointly_epi
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:04:56.360101+00:00
-- url     : https://prove2.me/submissions/2c05a779-7d42-462e-8b40-7436515bc7f4

import Mathlib
import Theorems.hex_1a.hex_c8.Thm_WeilConjectures_Etale_higher_map_epi_of_epi_bounded
import Theorems.hex_0b.hex_7e.Thm_WeilConjectures_Etale_openCounitLevels_sum_epi

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.higher_openCounit_jointly_epi`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false in

/-- Top-degree compactly supported images of open counits along a finite open cover are jointly epimorphic -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {X P S : Scheme.{0}} {m : ℕ}
    (W : Fin m → Scheme.{0}) (ι : ∀ i, W i ⟶ X) [∀ i, IsOpenImmersion (ι i)]
    (hcov : ∀ x : X, ∃ i, x ∈ Set.range (ι i))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsLocallyNoetherian S] [IsProper p]
    (K : Type) [Field K] [PerfectField K] (hp : WeilConjectures.TraceFormula.Additivity.LocallyProjective K p) (d : ℕ)
    (hd : ∀ s : S, topologicalKrullDim ↥((j ≫ p).base ⁻¹' {s}) ≤ d) (hℓ : IsUnit (ℓ : Γ(S, ⊤))) (ν : ℕ)
    {T : SmallEtaleAbelianSheaf S}
    (α β : (RfShriek.higher j p (2 * d)).obj ((CurveTr.Dsh ℓ X).obj ν) ⟶ T)
    (h : ∀ i, (RfShriek.higher j p (2 * d)).map ((openCounitLevels ℓ (ι i)).app ν) ≫ α =
      (RfShriek.higher j p (2 * d)).map ((openCounitLevels ℓ (ι i)).app ν) ≫ β) :
    α = β := by
  let H := RfShriek.higher j p (2 * d)
  let G : Fin m → SmallEtaleAbelianSheaf X := fun i => (CurveTr.Dsh ℓ (W i) ⋙ RfShriek.higher (ι i) (𝟙 X) 0).obj ν
  let φ : (⨁ G) ⟶ (CurveTr.Dsh ℓ X).obj ν := biproduct.desc (fun i => (openCounitLevels ℓ (ι i)).app ν)
  have : Epi φ := openCounitLevels_sum_epi ℓ W ι hcov ν

  have hG : ∀ i, (ℓ ^ (ν + 1)) • 𝟙 (G i) = 0 := by
    intro i
    have hL : (ℓ ^ (ν + 1)) • 𝟙 ((CurveTr.Lseq ℓ).obj ν) = 0 := by
      ext x
      change ((ℓ ^ (ν + 1)) • x : ULift.{1} (ZMod (ℓ ^ (ν + 1)))) = 0
      apply ULift.ext
      change (ℓ ^ (ν + 1)) • x.down = 0
      rw [nsmul_eq_mul]
      simp
    have h0 : (ℓ ^ (ν + 1)) • 𝟙 ((CurveTr.Dsh ℓ (W i)).obj ν) = 0 := by
      change (ℓ ^ (ν + 1)) • 𝟙 ((constantSheaf (smallEtaleSiteTopology (W i)) Ab.{1}).obj ((CurveTr.Lseq ℓ).obj ν)) = 0
      rw [← (constantSheaf (smallEtaleSiteTopology (W i)) Ab.{1}).map_id, ← Functor.map_nsmul, hL, Functor.map_zero]
    change (ℓ ^ (ν + 1)) • 𝟙 ((RfShriek.higher (ι i) (𝟙 X) 0).obj ((CurveTr.Dsh ℓ (W i)).obj ν)) = 0
    rw [← (RfShriek.higher (ι i) (𝟙 X) 0).map_id, ← Functor.map_nsmul, h0, Functor.map_zero]
  have hN : (ℓ ^ (ν + 1)) • 𝟙 (⨁ G) = 0 := by
    apply biproduct.hom_ext'
    intro i
    rw [Preadditive.comp_nsmul, Category.comp_id, comp_zero, ← Category.id_comp (biproduct.ι G i),
      ← Preadditive.nsmul_comp, hG i, zero_comp]
  have hE : Epi (H.map φ) := higher_map_epi_of_epi_bounded j p K hp d hd ℓ hℓ φ (ν + 1) hN

  have hext : ∀ (g g' : H.obj (⨁ G) ⟶ T), (∀ i, H.map (biproduct.ι G i) ≫ g = H.map (biproduct.ι G i) ≫ g') →
      g = g' := by
    intro g g' hg
    rw [← Category.id_comp g, ← Category.id_comp g', ← H.map_id, ← biproduct.total, H.map_sum,
      Preadditive.sum_comp, Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun i _ => by rw [H.map_comp, Category.assoc, Category.assoc, hg i]
  refine (cancel_epi (H.map φ)).1 (hext _ _ fun i => ?_)
  rw [← Category.assoc, ← H.map_comp, biproduct.ι_desc, ← Category.assoc, ← H.map_comp, biproduct.ι_desc]
  exact h i

end WeilConjectures.Etale
end

end
