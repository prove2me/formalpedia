-- Prove2me | solution 1 for WeilConjectures.Etale.RSStrict.chartCoeff_comp_aug
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:38:57.416189+00:00
-- url     : https://prove2.me/submissions/2430f21e-70cd-4f71-91d1-72fbbda54bba

import Mathlib
import Definitions.hex_94.hex_38.Def_WeilConjectures_CurveTrace_Nonreduced_HigherFibreClass
import Definitions.hex_1b.hex_ed.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorConstRestriction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.RSStrict.chartCoeff_comp_aug`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

theorem etaleAug_mate_readback {U X : Scheme.{0}} (j : U ⟶ X) [Etale j]
    (M : Ab.{1}) :
    (shriekAdj j).homEquiv _ _ (etaleAug j M) = (restrConstIso j M).inv := by
  apply (Equiv.apply_eq_iff_eq_symm_apply _).2
  rw [Adjunction.homEquiv_counit]
  rfl

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
open WeilConjectures.CurveTrace.Nonreduced

namespace WeilConjectures.Etale.RSStrict

/-- Chart coefficients followed by the augmentation -/
theorem _root_.solution {X Q V Y : Scheme.{0}} (u : X ⟶ V)
    (ι : V ⟶ Y) [IsOpenImmersion ι] (j : X ⟶ Q) (p : Q ⟶ Y)
    (h : j ≫ p = u ≫ ι) (M : Ab.{1}) :
    chartCoeff u ι j p h M ≫ (smallEtalePullback (j ≫ p)).map (etaleAug ι M) =
      (constIso (j ≫ p) M).inv := by
  let B := const V M
  let G := const Y M
  let F := (shriek ι).obj B
  let e := etaleAug ι M
  let R := restrIsoPullback ι
  have hm := etaleAug_mate_readback ι M
  rw [Adjunction.homEquiv_unit] at hm
  have hunit : ((shriekAdj ι).unit.app B ≫ R.hom.app F) ≫
      (smallEtalePullback ι).map e = (constIso ι M).inv := by
    rw [Category.assoc, ← R.hom.naturality e, ← Category.assoc]
    change ((shriekAdj ι).unit.app B ≫ (restr ι).map (etaleAug ι M)) ≫
      R.hom.app G = _
    rw [hm]
    change ((constIso ι M).inv ≫ (R.app G).inv) ≫ (R.app G).hom = _
    rw [Category.assoc, (R.app G).inv_hom_id, Category.comp_id]
  suffices w : ∀ (f : X ⟶ Y) (hf : f = u ≫ ι),
      ((constIso u M).inv ≫
        (smallEtalePullback u).map ((shriekAdj ι).unit.app B ≫ R.hom.app F) ≫
        (smallEtalePullbackComp u ι).inv.app F ≫
        eqToHom (congrArg (fun f ↦ (smallEtalePullback f).obj F) hf.symm)) ≫
        (smallEtalePullback f).map e = (constIso f M).inv by
    exact w (j ≫ p) h
  intro f hf
  subst f
  simp only [eqToHom_refl, Category.comp_id, Category.assoc]
  rw [← (smallEtalePullbackComp u ι).inv.naturality e, ← Category.assoc
    ((smallEtalePullback u).map _) _ _]
  simp only [CategoryTheory.Functor.comp_map]
  rw [← CategoryTheory.Functor.map_comp, hunit]
  apply (cancel_mono ((smallEtalePullbackComp u ι).hom.app (const Y M))).mp
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  exact (constIso_comp_inv ι u M).symm

end WeilConjectures.Etale.RSStrict
end

end
