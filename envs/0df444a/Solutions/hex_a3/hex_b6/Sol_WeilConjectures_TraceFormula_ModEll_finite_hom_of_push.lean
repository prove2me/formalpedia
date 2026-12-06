-- Prove2me | solution 1 for WeilConjectures.TraceFormula.ModEll.finite_hom_of_push
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T13:44:25.965536+00:00
-- url     : https://prove2.me/submissions/4bb1aa9d-69df-46ba-98d5-ad2bb4eeff8a

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk
import Definitions.hex_74.hex_0d.Def_WeilConjectures_Etale_FreeSheaf
import Definitions.hex_37.hex_bc.Def_WeilConjectures_Etale_HigherDirectImage
import Definitions.hex_a2.hex_7d.Def_WeilConjectures_Etale_HigherDirectImageBaseChange
import Definitions.hex_0f.hex_d7.Def_WeilConjectures_Etale_P1BaseChangeStalk
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_89.hex_a8.Def_WeilConjectures_TraceFormula_CorollaryModEllFinGood
import Definitions.hex_b4.hex_6f.Def_WeilConjectures_TraceFormula_ProjBaseChange
import Definitions.hex_7d.hex_88.Def_WeilConjectures_TraceFormula_ProjLeray

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.ModEll.finite_hom_of_push`

The Stacks Project, Cohomology on Sites, Lemma 21.14.1 (Tag 072Z), and Étale Cohomology, Proposition 59.54.2 (Tag 03QC). Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes
it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Opposite
  FiniteFields.Etale DerivedCategory

namespace WeilConjectures.TraceFormula.ModEll

open WeilConjectures.Etale WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

section Hom

variable {X : Scheme.{0}}

end Hom

section Leray

variable {X Y : Scheme.{0}} (f : Y ⟶ X)

/-- **Leray transposition, finiteness** (Stacks 072Z, 03QC): for `I` bounded below with injective terms on `Y`, if
`Hom_{D(X)}(ℤ, f_* I)` is finite then so is `Hom_{D(Y)}(ℤ, I)` (adjunction `f^* ⊣ f_*` on the homotopy category, and
`Hom_K = Hom_D` for K-injective complexes). -/
theorem _root_.solution (I : CochainComplex (SmallEtaleAbelianSheaf Y) ℤ) (d : ℤ)
    [I.IsStrictlyGE d] [∀ n, Injective (I.X n)]
    (h : Finite (VT (topEtale X) ⟶ Q.obj ((cxPush f).obj I))) :
    Finite (VT (topEtale Y) ⟶ Q.obj I) := by
  have : I.IsKInjective := CochainComplex.isKInjective_of_injective I d
  have : ∀ n, Injective (((cxPush f).obj I).X n) := fun n ↦ injective_pushforward f (I.X n)
  have : CochainComplex.IsKInjective ((cxPush f).obj I) :=
    CochainComplex.isKInjective_of_injective _ d
  let T := topEtale X
  let adjf := smallEtalePullbackPushforwardAdjunction f
  let AX := freeSheaf (smallEtaleSiteTopology X) T
  let AY := freeSheaf (smallEtaleSiteTopology Y) ((smallEtaleBaseChange f).obj T)
  let m := fun (a : (qt Y).obj (sg AY) ⟶ (qt Y).obj I) ↦ hoTrans adjf ((qt Y).map (eY T) ≫ a)
  have hm : Function.Bijective m :=
    (hoTrans_bijective adjf).comp (bijective_precomp ((qt Y).map (eY T)))
  have h₁ : Finite ((qt X).obj (sg AX) ⟶ (qt X).obj ((cxPush f).obj I)) :=
    Finite.of_injective _ (toD_bijective (sg AX) ((cxPush f).obj I)).1
  have h₂ : Finite ((qt Y).obj (sg AY) ⟶ (qt Y).obj I) := Finite.of_injective _ hm.1
  have h₃ : Finite (VT ((smallEtaleBaseChange f).obj T) ⟶ Q.obj I) :=
    Finite.of_surjective _ (toD_bijective (sg AY) I).2
  have hT : IsTerminal T := termIsTerminal X
  let u : (smallEtaleBaseChange f).obj T ≅ topEtale Y :=
    (IsTerminal.isTerminalObj _ _ hT).uniqueUpToIso (termIsTerminal Y)
  let eS : VT ((smallEtaleBaseChange f).obj T) ≅ VT (topEtale Y) :=
    Q.mapIso ((HomologicalComplex.single _ _ 0).mapIso ((freeSheafFunctor _).mapIso u))
  exact finite_hom_of_iso_source eS h₃

end Leray

section Shift

variable {X : Scheme.{0}} {S : ShortComplex (SmallEtaleAbelianSheaf X)} (hS : S.ShortExact)

end Shift

end WeilConjectures.TraceFormula.ModEll
