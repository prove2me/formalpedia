-- Prove2me | solution 1 for WeilConjectures.CurveTrace.exists_open_lcc_constructible
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:59:40.239433+00:00
-- url     : https://prove2.me/submissions/8c2df4d7-a096-4e43-a4e1-82af1572cdae

import Mathlib
import Definitions.hex_f0.hex_bd.Def_WeilConjectures_CurveTrace_PerfectConstructibleOpen
import Theorems.hex_35.hex_f3.Thm_WeilConjectures_TraceFormula_Finiteness_exists_open_lcc_of_stratification

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.exists_open_lcc_constructible`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.TraceFormula.Finiteness

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

/-- A constructible sheaf on an integral scheme is finite locally constant on a dense open -/
theorem _root_.solution {X : Scheme.{0}} [IsIntegral X]
    {F : SmallEtaleAbelianSheaf X} (hF : IsConstructibleTorsion F) :
    ∃ U : X.Opens, Nonempty U ∧
      IsFiniteLocallyConstant ((smallEtalePullback U.ι).obj F) := by
  obtain ⟨W, hW, hη, -⟩ :=
    exists_isAffineOpen_mem_and_subset (x := genericPoint X) (U := ⊤) trivial
  let A : X.affineOpens := ⟨W, hW⟩
  have : Nonempty W := ⟨⟨genericPoint X, hη⟩⟩
  have : IsIntegral W.toScheme := isIntegral_of_isOpenImmersion W.ι
  obtain ⟨S, hS⟩ := hF A
  obtain ⟨O, ⟨o, ho⟩, hO⟩ := exists_open_lcc_of_stratification S hS
  let j := O.ι ≫ W.ι
  have hj : IsFiniteLocallyConstant ((smallEtalePullback j).obj F) :=
    isFiniteLocallyConstant_pullback_comp_of O.ι W.ι hO
  let e := j.isoOpensRange
  exact ⟨j.opensRange, ⟨e.hom ⟨o, ho⟩⟩, lcc_opensRange_of_lcc_pullback j hj⟩

end WeilConjectures.CurveTrace
end

end
