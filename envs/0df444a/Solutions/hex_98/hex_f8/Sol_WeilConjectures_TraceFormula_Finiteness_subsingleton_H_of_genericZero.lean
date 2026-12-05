-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.subsingleton_H_of_genericZero
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:55:10.297463+00:00
-- url     : https://prove2.me/submissions/4cc9aa06-44c1-4d9d-ab31-99aec8b3883e

import Mathlib
import Definitions.hex_74.hex_89.Def_WeilConjectures_Etale_CohColimEtaleHeavy2
import Definitions.hex_f4.hex_d1.Def_WeilConjectures_TraceFormula_FinitenessCdCurveColimHeavy
import Theorems.hex_1c.hex_07.Thm_WeilConjectures_Etale_Cech_ext_subsingleton_of_cechAcyclic
import Theorems.hex_ac.hex_1d.Thm_WeilConjectures_Etale_CohColim_ExtCommutes_bijective_colimit_post
import Theorems.hex_7b.hex_1b.Thm_WeilConjectures_Etale_CohColim_cechAcyclic_colimit
import Theorems.hex_8a.hex_7e.Thm_WeilConjectures_Etale_CohColim_extCommutes_succ
import Theorems.hex_29.hex_f8.Thm_WeilConjectures_Etale_CohColim_extCommutes_zero_of_secColim
import Theorems.hex_a9.hex_80.Thm_WeilConjectures_TraceFormula_Finiteness_subsingleton_H_of_suppIn

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.subsingleton_H_of_genericZero`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale Abelian

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{0}}

variable (R : SmallEtaleAbelianSheaf X)

variable {k : Type} [Field k] (c : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X]
  [SmoothOfRelativeDimension 1 c]

set_option maxHeartbeats 800000 in
include c in

/-- A curve has no higher cohomology for sheaves supported at closed points -/
theorem _root_.solution [IsAlgClosed k] [CompactSpace X] [QuasiSeparatedSpace X]
    (hR : GenericZero X R) (q : ℕ) : Subsingleton (R.H (q + 1)) := by
  obtain ⟨hc⟩ := TorsionColim.isColimit_of_local (locallyGenerated R c hR) (locallyKilled R)
  let E := extFunctorObj.{1} (freeSheaf (Scheme.smallEtaleTopology X) (topEtale X)) (q + 1)
  have hk : ∀ S, Subsingleton (ToType ((Ddiag R ⋙ E).obj S)) := fun S ↦ by
    have := subsingleton_H_of_suppIn c (ptsF S) (ptsF_closed S) (Dobj R S) (suppIn_Dobj R S) q
    exact subsingleton_ext_top_of_H (Dobj R S) (q + 1)
  have hcol : Subsingleton (ToType (colimit (Ddiag R ⋙ E))) := ⟨fun a b ↦ by
    obtain ⟨i, x, rfl⟩ := Concrete.colimit_exists_rep _ a
    obtain ⟨j, y, rfl⟩ := Concrete.colimit_exists_rep _ b
    rw [(hk i).elim x 0, (hk j).elim y 0, map_zero, map_zero]⟩
  have hpt : Subsingleton (Ext (freeSheaf (Scheme.smallEtaleTopology X) (topEtale X))
      (colimit (Ddiag R)) (q + 1)) :=
    (CohColim.bijective_colimit_post_topL (q + 1) (Ddiag R)).2.subsingleton
  let e : colimit (Ddiag R) ≅ R := (colimit.isColimit _).coconePointUniqueUpToIso hc
  have : Subsingleton (Ext (freeSheaf (Scheme.smallEtaleTopology X) (topEtale X)) R (q + 1)) :=
    subsingleton_ext_of_iso e.symm (q + 1)
  exact subsingleton_H_of_ext (Scheme.smallEtaleTopology X) (termIsTerminal X) R (q + 1) this

end WeilConjectures.TraceFormula.Finiteness
end

end
