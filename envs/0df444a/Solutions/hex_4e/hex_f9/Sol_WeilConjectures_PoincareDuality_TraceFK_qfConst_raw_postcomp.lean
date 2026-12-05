-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.qfConst_raw_postcomp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T22:47:19.135244+00:00
-- url     : https://prove2.me/submissions/f9dc1d92-88b3-4f90-9f98-2770fa30031a

import Mathlib
import Theorems.hex_e9.hex_59.Thm_WeilConjectures_PoincareDuality_TraceFK_qfTrace_openFiniteModel_baseChange
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_09.hex_ff.Def_FiniteFields_BettiNumbers
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.qfConst_raw_postcomp`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (sqPullIso)
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)
namespace WeilConjectures.PoincareDuality.TraceFK
local notation "PB" => smallEtalePullback

set_option backward.isDefEq.respectTransparency false

section
variable {U P Y U' P' Y' : Scheme.{0}}
variable (j : U ⟶ P) (p : P ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y')
variable [IsOpenImmersion j] [IsOpenImmersion j'] [IsFinite p] [IsFinite p']
variable {i : P' ⟶ P} {u : U' ⟶ U} {v : Y' ⟶ Y}
variable (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v)
variable [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]
variable [Flat (j' ≫ p')] [LocallyOfFinitePresentation (j' ≫ p')]
variable (A : Ab.{1})

set_option backward.isDefEq.respectTransparency.types false in

/-- The native base change formula for the trace of a finite model, after normalizing the output -/
theorem _root_.solution :
    (PB v).map ((qfTrace (openFiniteModel j p)).app (const Y A)) ≫ (constIso v A).hom =
      (higherDirectImageBaseChange hP 0 ((PB (j ≫ p) ⋙ shriek j).obj (const Y A)) ≫
        (higherDirectImage p' 0).map
          ((shriekCartesianIso j i u j' hJ).hom.app ((PB (j ≫ p)).obj (const Y A)) ≫
            (shriek j').map ((sqPullIso (j ≫ p) v (j' ≫ p') u
              (hJ.paste_vert hP).w.symm).hom.app (const Y A))) ≫
        (qfTrace (openFiniteModel j' p')).app ((PB v).obj (const Y A))) ≫ (constIso v A).hom := by
  exact congrArg (fun t ↦ t ≫ (constIso v A).hom)
    (qfTrace_openFiniteModel_baseChange j p j' p' hJ hP A)

end
end WeilConjectures.PoincareDuality.TraceFK
end

end
