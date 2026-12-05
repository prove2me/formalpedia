-- Prove2me | solution 1 for WeilConjectures.Etale.chartBaseTrace_levels
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T04:27:27.331953+00:00
-- url     : https://prove2.me/submissions/b06c30dd-e79e-4468-bd6a-c6a1b29b5056

import Mathlib
import Definitions.hex_31.hex_e0.Def_WeilConjectures_Etale_ChartDatum_RecOnHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.chartBaseTrace_levels`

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
open WeilConjectures.TraceFormula.Assembly (iotaLam)

namespace WeilConjectures.Etale

private theorem tl_generic (ℓ : ℕ) [Fact ℓ.Prime] {W : Scheme.{0}} (H : SmallEtaleAbelianSheaf W ⥤ Ab.{1})
    (τ : CurveTr.Dsh ℓ W ⋙ H ⟶ CurveTr.Lseq ℓ) (ν : ℕ) :
    H.map ((Const W).map (iotaLam.{0} ℓ ν)) ≫ τ.app (ν + 1) = τ.app ν ≫ iotaLam.{0} ℓ ν := by
  have h := τ.naturality (homOfLE (Nat.le_succ ν))
  have hL : (CurveTr.Lseq ℓ).map (homOfLE (Nat.le_succ ν)) = iotaLam.{0} ℓ ν :=
    Functor.ofSequence_map_homOfLE_succ _ ν
  have hD : (CurveTr.Dsh ℓ W).map (homOfLE (Nat.le_succ ν)) = (Const W).map (iotaLam.{0} ℓ ν) :=
    congrArg (fun m => (Const W).map m) hL
  rw [Functor.comp_map, hD, hL] at h
  exact h

private theorem tl_square {C C' D E : Type*} [Category C] [Category C'] [Category D] [Category E]
    (R : C ⥤ C') (S : C' ⥤ D) (B : C ⥤ D) (F : D ⥤ E) (θ : R ⋙ S ⟶ B) {x y : C} (f : x ⟶ y)
    {X Y : E} (g : X ⟶ Y) (tx : (B ⋙ F).obj x ⟶ X) (ty : (B ⋙ F).obj y ⟶ Y)
    (h : (B ⋙ F).map f ≫ ty = tx ≫ g) :
    (S ⋙ F).map (R.map f) ≫ F.map (θ.app y) ≫ ty = (F.map (θ.app x) ≫ tx) ≫ g := by
  have n := θ.naturality f
  rw [Functor.comp_map] at h n
  rw [Functor.comp_map, ← F.map_comp_assoc, n, F.map_comp_assoc, h, Category.assoc]

set_option backward.isDefEq.respectTransparency.types false in

/-- The chart base traces are compatible with the levels -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K] (hℓ : (ℓ : K) ≠ 0)
    (d : ℕ) {U P W : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j] (p : P ⟶ Spec (.of K)) [IsProper p]
    (hp : LocallyProjective K p) (ι : W ⟶ U) [IsOpenImmersion ι] (D : ChartDatum K d j p ι) (ν : ℕ) :
    (compactH j (2 * d)).map ((shriek ι).map ((Const W).map (iotaLam.{0} ℓ ν))) ≫
        chartBaseTrace ℓ hℓ d j p hp ι D (ν + 1) =
      chartBaseTrace ℓ hℓ d j p hp ι D ν ≫ iotaLam.{0} ℓ ν :=
  tl_square (shriek ι) (shriek j) (shriek (ι ≫ j)) (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology P) (2 * d))
    (shriekCompIso ι j).inv ((Const W).map (iotaLam.{0} ℓ ν)) (iotaLam.{0} ℓ ν)
    ((chartBaseLevels ℓ hℓ d j p hp ι D).app ν) ((chartBaseLevels ℓ hℓ d j p hp ι D).app (ν + 1))
    (tl_generic ℓ (compactH (ι ≫ j) (2 * d)) (chartBaseLevels ℓ hℓ d j p hp ι D) ν)

end WeilConjectures.Etale
end

end
