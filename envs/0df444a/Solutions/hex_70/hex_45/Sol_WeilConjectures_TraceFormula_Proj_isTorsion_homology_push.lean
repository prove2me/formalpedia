-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Proj.isTorsion_homology_push
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T22:53:41.052717+00:00
-- url     : https://prove2.me/submissions/0c6de305-86fb-4a9e-bf18-55012ed341b7

import Mathlib
import Definitions.hex_63.hex_ac.Def_WeilConjectures_TraceFormula_ProjP1NInduction
import Theorems.hex_82.hex_7a.Thm_WeilConjectures_TraceFormula_Proj_isTorsionSheaf_higherDirectImage

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Proj.isTorsion_homology_push`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale DerivedCategory

namespace WeilConjectures.TraceFormula.Proj

open WeilConjectures.Etale WeilConjectures.Etale.LambdaInj

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

section Push

variable {W : Scheme.{0}} [CompactSpace W] [QuasiSeparatedSpace W]
  {F : SmallEtaleAbelianSheaf (P1W W)} (R : InjectiveResolution F)

/-- Higher direct images of torsion sheaves along the projective line -/
theorem _root_.solution (hF : HenselPair.IsTorsionSheaf F) (i : ℤ) :
    HenselPair.IsTorsionSheaf
      ((homologyFunctor _ i).obj (Q.obj ((cxPush (P1W.π W)).obj R.cochainComplex))) := by
  let f := P1W.π W
  have : CompactSpace (P1W W) := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace (P1W W) := quasiSeparatedSpace_of_quasiSeparated f
  refine isTorsionSheaf_of_iso ((homologyFunctorFactors _ i).app _).symm ?_
  let K₀ := ((smallEtalePushforward f).mapHomologicalComplex _).obj R.cocomplex
  have := isIso_extendMapG_id (smallEtalePushforward f) ComplexShape.embeddingUpNat R.cocomplex
  let e₁ := (HomologicalComplex.homologyFunctor _ _ i).mapIso
    (asIso (extendMapG (smallEtalePushforward f) ComplexShape.embeddingUpNat (𝟙 K₀)))
  refine isTorsionSheaf_of_iso e₁.symm ?_
  rcases lt_or_ge i 0 with hi | hi
  · refine isTorsionSheaf_of_isZero ?_
    exact (HomologicalComplex.extend_exactAt K₀ ComplexShape.embeddingUpNat i
      (fun j hj ↦ by simp at hj; omega)).isZero_homology
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : ℤ) = i := ⟨i.toNat, by omega⟩
    refine isTorsionSheaf_of_iso (K₀.extendHomologyIso ComplexShape.embeddingUpNat
      (j := n) (j' := (n : ℤ)) rfl).symm ?_
    refine isTorsionSheaf_of_iso ((higherDirectImageIsoRightDerived f F n) ≪≫
      R.isoRightDerivedObj (smallEtalePushforward f) n) ?_
    exact isTorsionSheaf_higherDirectImage f n hF

end Push

section OSh

variable (K : Type)
  [Field K]
  [PerfectField K]
  {A : Type}
  [CommRing A]
  [Algebra K A]
  [Algebra.FiniteType K A]
  {Ω : Type}
  [Field Ω]
  [IsSepClosed Ω]

end OSh

end WeilConjectures.TraceFormula.Proj
end

end
