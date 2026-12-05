-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.chartCurveTrace_finiteRefinement
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T11:29:52.520167+00:00
-- url     : https://prove2.me/submissions/bcd7d654-3a8f-4157-a30f-0927d63ad009

import Mathlib
import Definitions.hex_ea.hex_4b.Def_WeilConjectures_PoincareDuality_TraceFKRefinementRelativeCurveHeavy
import Theorems.hex_22.hex_0c.Thm_WeilConjectures_PoincareDuality_TraceFK_chartCurveTrace_supported
import Theorems.hex_6b.hex_ff.Thm_WeilConjectures_PoincareDuality_TraceFK_chartForgetSupport_const
import Theorems.hex_20.hex_2f.Thm_WeilConjectures_PoincareDuality_TraceFK_refinementRelativeTrace_eq

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.chartCurveTrace_finiteRefinement`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat

namespace WeilConjectures.PoincareDuality.TraceFK

set_option backward.isDefEq.respectTransparency.types false in

theorem chartCurveTrace_open_model {k : Type} [Field k] [IsAlgClosed k]
    {U P Y : Scheme.{0}} [IsIntegral P] [IsIntegral Y]
    (j : U ⟶ P) [IsOpenImmersion j] (p : P ⟶ Y)
    [IsFinite p] [Flat p] [LocallyOfFinitePresentation p] [IsDominant p] [IsLocallyNoetherian Y]
    (cP : P ⟶ Spec (.of k)) [IsProper cP] [SmoothOfRelativeDimension 1 cP]
    (cY : Y ⟶ Spec (.of k)) [IsProper cY] [SmoothOfRelativeDimension 1 cY]
    (hp : p ≫ cY = cP) (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)
    {ζ : k} (hζ : IsPrimitiveRoot ζ n)
    (z : ((shriek j).obj (constZN U n)).H 2) :
    let A := ZN n
    let G := (shriek j).obj ((smallEtalePullback (j ≫ p)).obj (const Y A))
    let a := (shriek j).map (constIso (j ≫ p) A).inv
    let ε := (shriek j).map ((constIso j A).inv ≫ (restrIsoPullback j).inv.app (const P A)) ≫
      (shriekAdj j).counit.app (const P A)
    HigherDirectImage.Curve.H2muEquivZMod cY n hn
      (Sheaf.H.map (phi cY n hζ) 2
        (Sheaf.H.map ((supportedTrace j p).app (const Y A)) 2
          ((HFiniteEquiv p G 2).symm (Sheaf.H.map a 2 z)))) =
      HigherDirectImage.Curve.H2muEquivZMod cP n hn (Sheaf.H.map (phi cP n hζ) 2 (Sheaf.H.map ε 2 z)) := by
  intro A G a ε
  let t := (forgetSupport j p).app (const Y A) ≫ (constIso p A).hom
  have h := chartCurveTrace_supported j p cP cY hp n hn hζ (Sheaf.H.map a 2 z)
  have hε : Sheaf.H.map t 2 (Sheaf.H.map a 2 z) = Sheaf.H.map ε 2 z :=
    (Sheaf.H.map_comp_apply (n := 2) a t z).symm.trans
      (congrArg (fun q ↦ Sheaf.H.map q 2 z) (chartForgetSupport_const j p A))
  exact h.trans (congrArg (fun x ↦
    HigherDirectImage.Curve.H2muEquivZMod cP n hn (Sheaf.H.map (phi cP n hζ) 2 x)) hε)

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat

namespace WeilConjectures.PoincareDuality.TraceFK

local notation "PB" => smallEtalePullback

variable {U P Q Y : Scheme.{0}} (j : U ⟶ P) (j' : U ⟶ Q)
    [IsOpenImmersion j] [IsOpenImmersion j'] {r : P ⟶ Q}
    (h : IsPullback (𝟙 U) j j' r) (p : Q ⟶ Y) (F : SmallEtaleAbelianSheaf Y)
    [IsFinite r] [IsFinite p]

local notation "G" => (Functor.obj (PB (j ≫ (r ≫ p)) ⋙ shriek j) F)
local notation "G₀" => (Functor.obj (PB (j' ≫ p) ⋙ shriek j') F)

set_option backward.isDefEq.respectTransparency.types false in

theorem refinementRelativeLeray_trace [Flat (j ≫ (r ≫ p))]
    [LocallyOfFinitePresentation (j ≫ (r ≫ p))]
    [Flat (j' ≫ p)] [LocallyOfFinitePresentation (j' ≫ p)] (n : ℕ) (z : Sheaf.H G₀ n) :
    Sheaf.H.map ((supportedTrace j (r ≫ p)).app F) n
      ((HFiniteEquiv (r ≫ p) G n).symm (refinementRelativeLeray j j' h p F n z)) =
    Sheaf.H.map ((supportedTrace j' p).app F) n ((HFiniteEquiv p G₀ n).symm z) := by
  let μ := refinementRelativePushMap j j' h p F
  let t := (supportedTrace j (r ≫ p)).app F
  let t₀ := (supportedTrace j' p).app F
  let w := (HFiniteEquiv p G₀ n).symm z
  let L := HFiniteEquiv (r ≫ p) G n
  have hw : refinementRelativeLeray j j' h p F n z = L (Sheaf.H.map μ n w) := rfl
  have he : μ ≫ t = t₀ := refinementRelativeTrace_eq j j' h p F
  change Sheaf.H.map t n (L.symm (refinementRelativeLeray j j' h p F n z)) = Sheaf.H.map t₀ n w
  rw [hw, AddEquiv.symm_apply_apply, ← Sheaf.H.map_comp_apply, he]

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat

namespace WeilConjectures.PoincareDuality.TraceFK

local notation "PB" => smallEtalePullback

variable {U P Q Y : Scheme.{0}} (j : U ⟶ P) (j' : U ⟶ Q)
    [IsOpenImmersion j] [IsOpenImmersion j'] {r : P ⟶ Q}
    (h : IsPullback (𝟙 U) j j' r) (p : Q ⟶ Y) [IsFinite r] [IsFinite p]

set_option backward.isDefEq.respectTransparency.types false in
private theorem refinementRelativeLerayConst_coeff (A : Ab.{1}) (m : ℕ)
    (z : ((shriek j').obj (const U A)).H m) :
    Sheaf.H.map ((shriek j).map (constIso (j ≫ (r ≫ p)) A).inv) m
        (refinementRelativeLerayConst j j' h p A m z) =
      refinementRelativeLeray j j' h p (const Y A) m
        (Sheaf.H.map ((shriek j').map (constIso (j' ≫ p) A).inv) m z) := by
  let a := (hIso ((shriek j').mapIso (constIso (j' ≫ p) A).symm) m)
  let b := refinementRelativeLeray j j' h p (const Y A) m
  let c := (hIso ((shriek j).mapIso (constIso (j ≫ (r ≫ p)) A).symm) m)
  change c (c.symm (b (a z))) = b (a z)
  exact c.apply_symm_apply (b (a z))

set_option backward.isDefEq.respectTransparency.types false in

/-- The trace of curves along a finite refinement -/
theorem _root_.solution {k : Type} [Field k] [IsAlgClosed k]
    [IsIntegral P] [IsIntegral Y] [Flat (r ≫ p)]
    [LocallyOfFinitePresentation (r ≫ p)] [IsDominant (r ≫ p)] [IsLocallyNoetherian Y]
    [Flat (j' ≫ p)] [LocallyOfFinitePresentation (j' ≫ p)]
    (cP : P ⟶ Spec (.of k)) [IsProper cP] [SmoothOfRelativeDimension 1 cP]
    (cY : Y ⟶ Spec (.of k)) [IsProper cY] [SmoothOfRelativeDimension 1 cY]
    (hp : (r ≫ p) ≫ cY = cP) (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)
    {ζ : k} (hζ : IsPrimitiveRoot ζ n)
    (z : ((shriek j').obj (constZN U n)).H 2) :
    let A := ZN n
    let G₀ := (shriek j').obj ((PB (j' ≫ p)).obj (const Y A))
    let a₀ := (shriek j').map (constIso (j' ≫ p) A).inv
    let w := refinementRelativeLerayConst j j' h p A 2 z
    let ε := (shriek j).map ((constIso j A).inv ≫ (restrIsoPullback j).inv.app (const P A)) ≫
      (shriekAdj j).counit.app (const P A)
    HigherDirectImage.Curve.H2muEquivZMod cY n hn
      (Sheaf.H.map (phi cY n hζ) 2
        (Sheaf.H.map ((supportedTrace j' p).app (const Y A)) 2
          ((HFiniteEquiv p G₀ 2).symm (Sheaf.H.map a₀ 2 z)))) =
      HigherDirectImage.Curve.H2muEquivZMod cP n hn (Sheaf.H.map (phi cP n hζ) 2 (Sheaf.H.map ε 2 w)) := by
  intro A G₀ a₀ w ε
  let G := (shriek j).obj ((PB (j ≫ (r ≫ p))).obj (const Y A))
  let a := (shriek j).map (constIso (j ≫ (r ≫ p)) A).inv
  let v := Sheaf.H.map a₀ 2 z
  let u := Sheaf.H.map a 2 w
  let T := fun x : G.H 2 ↦ Sheaf.H.map ((supportedTrace j (r ≫ p)).app (const Y A)) 2
    ((HFiniteEquiv (r ≫ p) G 2).symm x)
  have hu : u = refinementRelativeLeray j j' h p (const Y A) 2 v :=
    refinementRelativeLerayConst_coeff j j' h p A 2 z
  have htr := refinementRelativeLeray_trace j j' h p (const Y A) 2 v
  have he := htr.symm.trans (congrArg T hu.symm)
  exact (congrArg (fun x ↦ HigherDirectImage.Curve.H2muEquivZMod cY n hn
    (Sheaf.H.map (phi cY n hζ) 2 x)) he).trans
      (chartCurveTrace_open_model j (r ≫ p) cP cY hp n hn hζ w)

end WeilConjectures.PoincareDuality.TraceFK
end

end
