-- Prove2me | solution 1 for WeilConjectures.Etale.EmbedGlobal.exists_point_embedding_global
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T14:50:04.242873+00:00
-- url     : https://prove2.me/submissions/08d792b9-0da9-47b7-bd36-e5dd54945f62

import Mathlib
import Definitions.hex_55.hex_f3.Def_WeilConjectures_Etale_FiniteApproximationEmbeddingHeavy3
import Theorems.hex_e4.hex_b1.Thm_WeilConjectures_Etale_Embed_exists_locData
import Theorems.hex_16.hex_f4.Thm_WeilConjectures_Etale_EmbedGlobal_isFinite_fromFin

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.EmbedGlobal.exists_point_embedding_global`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale.TorsionColim

namespace WeilConjectures.Etale.EmbedGlobal

open HenselPair (lcRestrFlat)
open WeilConjectures.Etale.Embed (InjOver)

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

section Iota

variable {X X' : Scheme.{u}} (g : X' ⟶ X) [QuasiCompact g] [QuasiSeparated g] (T : Set Γ(X', ⊤))
  (E : Ab.{u + 1})

end Iota

attribute [instance] GDatum.isFinite

/-- A constructible torsion sheaf maps to a finite pushforward injectively at a given point -/
theorem _root_.solution {X : Scheme.{u}} [IsLocallyNoetherian X]
    {G : SmallEtaleAbelianSheaf X} (hG : IsConstructibleTorsion G) (S : Finset (Gen G))
    (hS : ∀ a ∈ S, IsSmallEt a.V) [Epi (genTot S)] (x : X) :
    ∃ (d : GDatum X) (χ : G ⟶ d.sheaf), Finite (ToType d.M) ∧ InjOver χ x := by

  obtain ⟨O, -, hxO, hdata⟩ := Embed.exists_locData hG x
  obtain ⟨W, q, -, w, E, e, hE, -, -, -, hlift⟩ := hdata x hxO (specializes_refl x)
  let K : Type u := W.residueField w
  let g₀ : Spec (.of K) ⟶ W := W.fromSpecResidueField w
  let g : Spec (.of K) ⟶ X := g₀ ≫ q
  let β : (smallEtalePullback g).obj G ≅ LocConstU.LC (X := Spec (.of K)) E :=
    (smallEtalePullbackComp g₀ q).app G ≪≫ (smallEtalePullback g₀).mapIso e ≪≫
      asIso (lcRestrFlat g₀ E)
  have hψ := Embed.injOver_unit_comp g G β x (fun Ω _ _ s hs ↦ by
    obtain ⟨l, hl, hlw⟩ := hlift Ω s hs
    obtain ⟨⟨w', a⟩, rfl⟩ := (Scheme.SpecToEquivOfField Ω W).symm.surjective l
    have hw' : w' = w := by
      rw [← hlw]
      exact (Scheme.fromSpecResidueField_apply w' _).symm
    subst hw'
    refine ⟨Spec.map a, ?_⟩
    rw [← hl]
    rfl)

  have := quasiCompact_specField g
  obtain ⟨T, χ, hχ⟩ := exists_factor_iotaT g E (fun W _ ↦ isAffineOpen_preimage_specField g W)
    (surjective_resTop_specField g) S hS
    ((smallEtalePullbackPushforwardAdjunction g).unit.app G ≫
      (smallEtalePushforward g).map β.hom)
  have hfin : IsFinite (fromFin g ↑T) := isFinite_fromFin g ↑T (Finset.finite_toSet T)
  refine ⟨⟨finScheme g ↑T, fromFin g ↑T, E⟩,
    χ ≫ (smallEtalePushforward (fromFin g ↑T)).map (LocConstU.constIsoLC E).inv, hE, ?_⟩
  apply Embed.injOver_comp_of_isIso
  apply Embed.injOver_of_comp (ψ := iotaT g ↑T E)
  rw [hχ]
  exact hψ

end WeilConjectures.Etale.EmbedGlobal
end

end
