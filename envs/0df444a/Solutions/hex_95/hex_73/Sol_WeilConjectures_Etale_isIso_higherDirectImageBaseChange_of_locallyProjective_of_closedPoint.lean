-- Prove2me | solution 1 for WeilConjectures.Etale.isIso_higherDirectImageBaseChange_of_locallyProjective_of_closedPoint
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:39:01.385232+00:00
-- url     : https://prove2.me/submissions/9d55e334-a65a-4e04-b5d3-ec21c20db898

import Mathlib
import Definitions.hex_4a.hex_44.Def_WeilConjectures_TraceFormula_AdditivityCompactLocal
import Definitions.hex_39.hex_51.Def_WeilConjectures_TraceFormula_AdditivityProjStalk
import Theorems.hex_07.hex_23.Thm_WeilConjectures_Etale_isIso_higherDirectImageBaseChange_of_chart_of_isClosedImmersion

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isIso_higherDirectImageBaseChange_of_locallyProjective_of_closedPoint`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.ShStalk
open WeilConjectures.TraceFormula.Proj WeilConjectures.TraceFormula.Finiteness

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Proper base change at a closed point for a locally projective morphism -/
theorem _root_.solution
    (K L : Type) [fieldK : Field K] [perfectK : PerfectField K] [fieldL : Field L]
    [perfectL : PerfectField L]
    {S P P' : Scheme.{0}} (fbar : P ⟶ S) [qcF : QuasiCompact fbar] [qsF : QuasiSeparated fbar]
    (hproj : WeilConjectures.TraceFormula.Additivity.LocallyProjective K fbar)
    (g : Spec (.of L) ⟶ S) [closedG : IsClosedImmersion g]
    {f' : P' ⟶ Spec (.of L)} {g' : P' ⟶ P} (h : IsPullback g' f' fbar g)
    (G : SmallEtaleAbelianSheaf P) (hG : HenselPair.IsTorsionSheaf G) (q : ℕ) :
    IsIso (higherDirectImageBaseChange h q G) := by
  have subL : Subsingleton (Spec (.of L)) := inferInstanceAs (Subsingleton (PrimeSpectrum L))
  obtain ⟨A, ringA, algKA, finTypeA, u, openU, N, jP, closedJP, hx, hjP⟩ :=
    hproj (g (default : Spec (.of L)))

  let g₀ : Spec (.of L) ⟶ Spec (.of A) := IsOpenImmersion.lift u g (by
    rintro _ ⟨a, rfl⟩
    rwa [Subsingleton.elim a default])
  have hg₀ : g₀ ≫ u = g := IsOpenImmersion.lift_fac _ _ _
  have closedComp : IsClosedImmersion (g₀ ≫ u) := by
    rw [hg₀]
    exact closedG
  have closedG₀ : IsClosedImmersion g₀ := IsClosedImmersion.of_comp (f := g₀) (g := u)

  let j : pullback fbar u ⟶ PS A N := (pullbackSymmetry fbar u).hom ≫ jP
  have closedJ : IsClosedImmersion j := by
    dsimp only [j]
    infer_instance
  have hj : j ≫ ProjSpace.π A N = pullback.snd fbar u := by
    change ((pullbackSymmetry fbar u).hom ≫ jP) ≫ ProjSpace.π A N = pullback.snd fbar u
    rw [Category.assoc, ← WeilConjectures.TraceFormula.Additivity.PN.toSpec_eq_π A N, hjP,
      pullbackSymmetry_hom_comp_fst]

  have hu_sq : IsPullback (pullback.fst fbar u) (pullback.snd fbar u) fbar u :=
    IsPullback.of_hasPullback fbar u
  let g'' : P' ⟶ pullback fbar u :=
    pullback.lift g' (f' ≫ g₀) (by rw [h.w, Category.assoc, hg₀])
  have hg''1 : g'' ≫ pullback.fst fbar u = g' := pullback.lift_fst _ _ _
  have hg''2 : g'' ≫ pullback.snd fbar u = f' ≫ g₀ := pullback.lift_snd _ _ _
  have hbig : IsPullback (g'' ≫ pullback.fst fbar u) f' fbar (g₀ ≫ u) := by
    rw [hg''1, hg₀]
    exact h
  have h₀ : IsPullback g'' f' (pullback.snd fbar u) g₀ := IsPullback.of_right hbig hg''2 hu_sq
  have qcF' : QuasiCompact f' := MorphismProperty.of_isPullback (P := @QuasiCompact) h inferInstance
  have qsF' : QuasiSeparated f' :=
    MorphismProperty.of_isPullback (P := @QuasiSeparated) h inferInstance

  let φ : CommRingCat.of A ⟶ CommRingCat.of L := Spec.preimage g₀
  let algAL : Algebra A L := φ.hom.toAlgebra
  have hφ : Spec.map (CommRingCat.ofHom (algebraMap A L)) = g₀ := Spec.map_preimage g₀
  have hPL : IsPullback (ProjSpace.map A L N) (ProjSpace.π L N) (ProjSpace.π A N) g₀ := by
    rw [← hφ]
    exact ProjSpace.isPullback_map A L N
  let j' : P' ⟶ PS L N := hPL.lift (g'' ≫ j) f' (by rw [Category.assoc, hj, h₀.w])
  have hj' : j' ≫ ProjSpace.π L N = f' := hPL.lift_snd _ _ _
  have sq : IsPullback g'' j' j (ProjSpace.map A L N) :=
    IsPullback.of_bot' (isPullback_congr h₀ rfl hj.symm) hPL
  have closedJ' : IsClosedImmersion j' :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) sq inferInstance
  have finTypeL : Algebra.FiniteType L L := inferInstance

  have key := isIso_higherDirectImageBaseChange_of_chart_of_isClosedImmersion K L fbar u N j hj f' h₀
    N j' hj' G hG q
  have gen : ∀ (k : Spec (.of L) ⟶ S) (c : P' ⟶ P) (Pk : IsPullback c f' fbar k),
      k = g₀ ≫ u → c = g'' ≫ pullback.fst fbar u →
      IsIso (higherDirectImageBaseChange Pk q G) := by
    rintro k c Pk rfl rfl
    exact key
  exact gen g g' h hg₀.symm hg''1.symm

end WeilConjectures.Etale
end

end
