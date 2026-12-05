-- Prove2me | solution 1 for WeilConjectures.Etale.lerayShriekCorner_open_qfTraceConst
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T05:51:10.31932+00:00
-- url     : https://prove2.me/submissions/32edd679-0678-42cf-8cdf-116fc48cd5c8

import Mathlib
import Theorems.hex_fe.hex_ad.Thm_WeilConjectures_Etale_lerayShriekCorner_open_zero_app_of_zeroObjIso
import Theorems.hex_9c.hex_10.Thm_WeilConjectures_Etale_qfTraceConst_open_of_cornerReading

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayShriekCorner_open_qfTraceConst`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

local notation "Hp" => DerivedCategory.Plus.homologyFunctor
local notation "Sp" => DerivedCategory.Plus.singleFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency.types false in

/-- Degree-zero trace of a finite model restricted to an open subset (Var 3 for an open immersion) -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] (ℓ : ℕ) [Fact ℓ.Prime]
    {W X T : Scheme.{0}} (w : T ⟶ Spec (.of K)) (ι : W ⟶ X) [IsOpenImmersion ι]
    {u : X ⟶ T} [Flat u] [LocallyOfFinitePresentation u] (a : Model u) [IsFinite a.p]
    {uW : W ⟶ T} [Flat uW] [LocallyOfFinitePresentation uW] (huW : ι ≫ u = uW)
    [LocallyOfFiniteType (a.p ≫ w)] [TopologicalSpace.NoetherianSpace W] [IsLocallyNoetherian T]
    (hq : LocallyProjective K a.p) (hr : LocallyProjective K (𝟙 X))
    (h : (ι ≫ a.j) ≫ a.p = ((ι ≫ 𝟙 X) ≫ a.j) ≫ a.p)
    (hd : ∀ s : T, topologicalKrullDim ↥((a.j ≫ a.p).base ⁻¹' {s}) ≤ (0 : ℕ)) (hS : IsUnit (ℓ : Γ(T, ⊤)))
    (hG : LerayLevelDiagram (CurveTr.Dsh ℓ W ⋙ Sp (SmallEtaleAbelianSheaf W) 0))
    [∀ ν, ((lerayShriekAb ι (𝟙 X)).obj ((CurveTr.Dsh ℓ W ⋙ Sp _ 0).obj ν)).IsLE ((2 * 0 : ℕ) : ℤ)]
    (ht : ∀ (ν : ℕ) (m : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ m).obj
      ((lerayShriekAb ι (𝟙 X)).obj ((CurveTr.Dsh ℓ W ⋙ Sp _ 0).obj ν))) = 0) (ν : ℕ) :
    (lerayShriekCorner w (ι ≫ a.j) a.p a.j a.p ι (𝟙 X) hq hq hr h 0 0 ℓ hd hS (CurveTr.Dsh ℓ W) hG ht).hom.app ν ≫
        (RfShriek.higher a.j a.p (2 * 0)).map ((openCounitLevels ℓ ι).app ν) ≫
          ((qfTraceConst a).app ((CurveTr.Lseq ℓ).obj ν) :
            (RfShriek.higher a.j a.p (2 * 0)).obj ((CurveTr.Dsh ℓ X).obj ν) ⟶ _) =
      ((qfTraceConst ({ P := a.P, j := ι ≫ a.j, p := a.p, fac := by rw [Category.assoc, a.fac, huW] } : Model uW)).app
          ((CurveTr.Lseq ℓ).obj ν) :
        (CurveTr.Dsh ℓ W ⋙ RfShriek.higher (ι ≫ a.j) a.p (2 * (0 + 0))).obj ν ⟶ _) := by
  exact qfTraceConst_open_of_cornerReading ℓ ι a _ _ rfl ν _
    (by
      have h' := lerayShriekCorner_open_zero_app_of_zeroObjIso w ι a.j a.p hq hr h ℓ hd hS (CurveTr.Dsh ℓ W) hG ht ν
      rw [show (rfShriekObjIso (ι ≫ a.j) a.p (2 * (0 + 0)) ((CurveTr.Dsh ℓ W).obj ν)).hom = 𝟙 _ from rfl, Category.id_comp,
        show (rfShriekZeroObjIso ι ((CurveTr.Dsh ℓ W).obj ν)).inv = 𝟙 _ from rfl, CategoryTheory.Functor.map_id, Category.comp_id] at h'
      exact h')

end WeilConjectures.Etale
end

end
