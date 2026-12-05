-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.qfTrace_openFiniteModel_app
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T22:47:21.950537+00:00
-- url     : https://prove2.me/submissions/9e1bb361-03ba-4b36-82de-7450ae8f9392

import Mathlib
import Definitions.hex_4f.hex_cd.Def_WeilConjectures_PoincareDuality_TraceFKQfTraceFiniteModelApp
import Definitions.hex_83.hex_32.Def_WeilConjectures_PoincareDuality_TraceFKQfTraceHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.qfTrace_openFiniteModel_app`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat

namespace WeilConjectures.PoincareDuality.TraceFK

local notation "PB" => smallEtalePullback

set_option backward.isDefEq.respectTransparency.types false in

/-- The trace of a finite model read through the ordinary pushforward -/
theorem _root_.solution {U P Y : Scheme.{0}}
    (j : U ⟶ P) (p : P ⟶ Y) [IsOpenImmersion j] [IsFinite p]
    [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)] (F : SmallEtaleAbelianSheaf Y) :
    (qfTrace (openFiniteModel j p)).app F =
      (higherDirectImageZeroIso p).hom.app ((PB (j ≫ p) ⋙ shriek j).obj F) ≫
        (supportedTrace j p).app F := by
  let D := (PB (j ≫ p) ⋙ shriek j).obj F
  let H := higher (openFiniteModel j p) 0
  let Z := (higherDirectImageZeroIso p).hom.app D
  let τ := (supportedTrace j p).app F
  change H.map (𝟙 ((PB (j ≫ p)).obj F)) ≫ Z ≫ 𝟙 _ ≫ τ = Z ≫ τ
  rw [H.map_id, Category.id_comp, Category.id_comp]

end WeilConjectures.PoincareDuality.TraceFK
end

end
