-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.connectedConstUnit_isIso
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:30:36.785387+00:00
-- url     : https://prove2.me/submissions/e94cd8af-c41d-4edd-8dcc-bc473fb381ea

import Mathlib
import Definitions.hex_e6.hex_78.Def_WeilConjectures_Betti_Artin_LocConst
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.connectedConstUnit_isIso`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
open FiniteFields.Betti.Artin (phiLC toSheafify_phiLC)

namespace WeilConjectures.PoincareDuality.TraceFK

set_option backward.isDefEq.respectTransparency.types false in

/-- Global sections of a constant sheaf on a connected scheme -/
theorem _root_.solution (X : Scheme.{0}) [ConnectedSpace X] (A : Ab.{1}) :
    IsIso ((constantSheafAdj (smallEtaleSiteTopology X) Ab.{1} (termIsTerminal X)).unit.app A) := by
  let T := termObj X
  let u := (constantSheafAdj (smallEtaleSiteTopology X) Ab.{1} (termIsTerminal X)).unit.app A
  let w := (phiLC (X := X) A).hom.app (op T)
  have : IsIso w := by dsimp only [w]; infer_instance
  have hw := ConcreteCategory.bijective_of_isIso w
  have hpt (a : A) : w (u a) = LocallyConstant.const X a := by
    have h := ConcreteCategory.congr_hom
      (congrArg (fun f ↦ f.app (op T)) (toSheafify_phiLC (X := X) A)) a
    exact h
  apply (ConcreteCategory.isIso_iff_bijective _).2
  refine ⟨fun a b hab ↦ ?_, fun y ↦ ?_⟩
  · have h := congrArg w hab
    rw [hpt, hpt] at h
    exact congrArg (fun s : LocallyConstant X A ↦ s (Classical.arbitrary X)) h
  · let s : LocallyConstant X A := w y
    obtain ⟨a, ha⟩ := s.exists_eq_const
    exact ⟨a, hw.1 ((hpt a).trans ha.symm)⟩

end WeilConjectures.PoincareDuality.TraceFK
end

end
