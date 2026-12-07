-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.bijective_projectiveLineKummerMap_stalk
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T23:11:08.815123+00:00
-- url     : https://prove2.me/submissions/f56300ab-807b-46fa-90ea-b75038ad1fa9

import Mathlib
import Definitions.hex_d5.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineKummerIso
import Definitions.hex_eb.hex_48.Def_WeilConjectures_PoincareDuality_TraceFKHigherGlobalSectionGermHeavy
import Theorems.hex_99.hex_1a.Thm_WeilConjectures_PoincareDuality_TraceFK_isIso_projectiveLine_const_two_baseChange
import Theorems.hex_a2.hex_4c.Thm_WeilConjectures_PoincareDuality_TraceFK_projectiveLineKummer_fibre

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.bijective_projectiveLineKummerMap_stalk`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private WeilConjectures.PoincareDuality.TraceFK.bijective_signed_generator from Definitions.hex_d5.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineKummerIso

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.GabberAffine
open WeilConjectures.ProjLine WeilConjectures.HigherDirectImage.Curve
open WeilConjectures.HigherDirectImage.Sp (constGerm bijective_constGerm tP)
open GrothendieckTopology

namespace WeilConjectures.PoincareDuality.TraceFK
open private bijective_signed_generator from Definitions.hex_d5.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineKummerIso

set_option backward.isDefEq.respectTransparency.types false in

/-- The Kummer map of the projective line on stalks -/
theorem _root_.solution
    (K : Type) [Field K] [PerfectField K] {A : Type} [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    (ρ : A →+* Ω) {v : P1 Ω ⟶ P1 A}
    (h : IsPullback v (P1.π Ω) (P1.π A) (Spec.map (CommRingCat.ofHom ρ)))
    (m : ℕ) [NeZero m] {ζ : A} (hζ : ζ ^ m = 1)
    (hu : ∀ k : ℕ, 0 < k → k < m → IsUnit (ζ ^ k - 1))
    (hm : IsUnit (m : Γ(P1 A, ⊤))) (hmA : IsUnit (m : A)) :
    Function.Bijective ((Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom ρ))).sheafFiber.map
      (projectiveLineKummerMap A m hζ hu hm)) := by
  let s := Spec.map (CommRingCat.ofHom ρ)
  let T := Spec (.of Ω)
  let p := 𝟙 T
  let Φ := Scheme.pointSmallEtale p
  let Ψ := Scheme.pointSmallEtale (p ≫ s)
  let G := constZN (P1 A) m
  let G' := (smallEtalePullback v).obj G
  let R := (higherDirectImage (P1.π A) 2).obj G
  let R' := (higherDirectImage (P1.π Ω) 2).obj G'
  let φ := projectiveLineKummerMap A m hζ hu hm
  let a := constGerm (p ≫ s) (ZN.{0} m)
  let b := Ψ.sheafFiber.map φ
  have := isIso_projectiveLine_const_two_baseChange K Ω h m hmA
  let d := (sheafFiberPullbackIso s p).app R ≪≫
    Φ.sheafFiber.mapIso (asIso (higherDirectImageBaseChange h 2 G))
  let t := Φ.toPresheafFiber (topEtale T) (tP p) R'.obj
  have : IsIso t := isIso_germ_topEtale_id R'.obj
  let eSection := (asIso t).addCommGroupIsoToAddEquiv
  let u := (freeSheafFunctor (smallEtaleSiteTopology (P1 Ω))).mapIso
    ((bcTopIsTerminal (P1.π Ω)).uniqueUpToIso (termIsTerminal (P1 Ω)))
  let j : Ext (freeSheaf (smallEtaleSiteTopology (P1 Ω)) (topEtale (P1 Ω))) G' 2 →+
      ToType (R'.obj.obj (op (topEtale T))) :=
    ((toHigherDirectImage (P1.π Ω) 2 G').app (op (topEtale T))).hom.comp
      (extPrecompIso u G' 2).toAddMonoidHom
  let eGlobal := AddEquiv.ofBijective j (bijective_higherGlobalSection_sepClosed (P1.π Ω) 2 G')
  have hmΩ : (m : Ω) ≠ 0 := by
    have hw := hmA.map ρ
    rwa [map_natCast, isUnit_iff_ne_zero] at hw
  let ζ' := isPrimitiveRoot_map m hζ hu ρ
  let c := constIso v (ZN.{0} m) ≪≫ constIsoMu (P1.π Ω) m ζ'
  let eDegree := (extPrecompIso (freeSheafTerminalIso _ (termIsTerminal (P1 Ω))).symm G' 2).trans
    ((hIso c 2).trans (H2muEquivZMod (P1.π Ω) m hmΩ))
  let E := d.addCommGroupIsoToAddEquiv.trans (eSection.symm.trans (eGlobal.symm.trans eDegree))
  have hclass : d.hom (b (a ⟨1⟩)) =
      eSection (eGlobal (res v G 2 (projectiveLineKummerClass A m hζ hu hm))) :=
    (congrArg d.hom (projectiveLineKummerMap_germ_one A (p ≫ s) m hζ hu hm)).trans
      (higherGlobalSection_germ_baseChange h p 2 (projectiveLineKummerClass A m hζ hu hm))
  have hDegree : eDegree (res v G 2 (projectiveLineKummerClass A m hζ hu hm)) = -1 := by
    change H2muEquivZMod (P1.π Ω) m hmΩ
      (Sheaf.H.map ((constIso v (ZN.{0} m)).hom ≫ phi (P1.π Ω) m ζ') 2
        ((Ext.mk₀ (freeSheafTerminalIso _ (termIsTerminal (P1 Ω))).inv).comp
          (res v G 2 (projectiveLineKummerClass A m hζ hu hm)) (zero_add 2))) = -1
    rw [Sheaf.H.map_apply, Ext.comp_assoc_of_third_deg_zero]
    exact projectiveLineKummer_fibre h m hζ hu hm hmΩ
  have he : E (b (a ⟨1⟩)) = -1 := by
    change eDegree (eGlobal.symm (eSection.symm (d.hom (b (a ⟨1⟩))))) = -1
    rw [hclass, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
    exact hDegree
  have hb : Function.Bijective b :=
    (Function.Bijective.of_comp_iff b (bijective_constGerm (p ≫ s) (ZN.{0} m))).1
      (bijective_signed_generator m E (b.hom.comp a.hom) he)
  have hp : p ≫ s = s := Category.id_comp s
  exact (congrArg (fun w ↦ Function.Bijective ((Scheme.pointSmallEtale w).sheafFiber.map φ)) hp).mp hb

end WeilConjectures.PoincareDuality.TraceFK
end

end
