-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.locallyProjective_geomToSpec
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T13:06:12.137044+00:00
-- url     : https://prove2.me/submissions/2f1b5e71-4008-40fd-b542-208d1bcdc5b9

import Mathlib
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_4a.hex_44.Def_WeilConjectures_TraceFormula_AdditivityCompactLocal
import Definitions.hex_2e.hex_c8.Def_WeilConjectures_TraceFormula_ProjPNSetup
import Definitions.hex_57.hex_46.Def_WeilConjectures_TraceFormula_CorollaryModEllMain
import Theorems.hex_d3.hex_de.Thm_WeilConjectures_TraceFormula_ModEll_PNHc_locallyProjective_of_closed

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.locallyProjective_geomToSpec`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the
auxiliary lemmas are inlined.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.Etale WeilConjectures.TraceFormula.Proj

namespace WeilConjectures.TraceFormula.ModEll

variable {k : Type} [Field k] {X : Scheme.{0}} (f : X ⟶ Spec (.of k))

/-- Replacing two equal arrows in a pullback square. -/
lemma isPullback_congr' {C : Type*} [Category* C] {P X Y Z : C} {fst : P ⟶ X} {snd snd' : P ⟶ Y}
    {f f' : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback fst snd f g) (h₁ : snd = snd') (h₂ : f = f') :
    IsPullback fst snd' f' g := by
  subst h₁ h₂
  exact h

/-- `projectiveSpace.toSpec = ProjSpace.π`. -/
lemma projectiveSpace_toSpec_eq_π (N : ℕ) :
    WeilConjectures.projectiveSpace.toSpec k N = ProjSpace.π k N := by
  unfold WeilConjectures.projectiveSpace.toSpec ProjSpace.π
  congr 3

variable {N : ℕ} (i : X ⟶ PS k N) (hi : i ≫ ProjSpace.π k N = f)

include hi in
lemma isPullback_geomEmb :
    IsPullback (pullback.fst f (toBase k)) (geomEmb f i hi) i
      (ProjSpace.map k (AlgebraicClosure k) N) :=
  IsPullback.of_bot' (isPullback_congr' (IsPullback.of_hasPullback f (toBase k)) rfl hi.symm)
    (ProjSpace.isPullback_map k (AlgebraicClosure k) N)

include hi in
lemma geomEmb_π : geomEmb f i hi ≫ ProjSpace.π (AlgebraicClosure k) N = geomToSpec f :=
  IsPullback.lift_snd _ _ _ _

include hi in
lemma isClosedImmersion_geomEmb [IsClosedImmersion i] : IsClosedImmersion (geomEmb f i hi) :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion) (isPullback_geomEmb f i hi)
    inferInstance

end WeilConjectures.TraceFormula.ModEll

/-- A projective `X` over `k` gives `X_k̄` locally projective over `k̄`: `X_k̄ ⟶ ℙ^N_k̄` is a closed immersion (base
change), then the closed-immersion criterion over `𝟙 (Spec k̄)`. -/
theorem solution {k : Type} [Field k] [Finite k] {Y : Scheme.{0}} (f : Y ⟶ Spec (.of k)) (hproj : WeilConjectures.IsProjectiveOver k f) :
    TraceFormula.Additivity.LocallyProjective (AlgebraicClosure k) (geomToSpec f) := by
  obtain ⟨N, i, hi, hif⟩ := hproj
  have hi' : i ≫ ProjSpace.π k N = f := by
    rw [← TraceFormula.ModEll.projectiveSpace_toSpec_eq_π]; exact hif
  let e := TraceFormula.ModEll.geomEmb f i hi'
  have he : IsClosedImmersion e := TraceFormula.ModEll.isClosedImmersion_geomEmb f i hi'
  let c : geom f ⟶ pullback (ProjSpace.π (AlgebraicClosure k) N) (𝟙 _) :=
    pullback.lift e (geomToSpec f) (by rw [TraceFormula.ModEll.geomEmb_π f i hi', Category.comp_id])
  have hc : c = e ≫ inv (pullback.fst (ProjSpace.π (AlgebraicClosure k) N) (𝟙 _)) := by
    rw [IsIso.eq_comp_inv, pullback.lift_fst]
  haveI : IsClosedImmersion c := by rw [hc]; infer_instance
  have := TraceFormula.ModEll.PNHc.locallyProjective_of_closed (AlgebraicClosure k)
    (𝟙 (Spec (.of (AlgebraicClosure k)))) N c
  rwa [show c ≫ pullback.snd _ _ = geomToSpec f from pullback.lift_snd _ _ _] at this

end
