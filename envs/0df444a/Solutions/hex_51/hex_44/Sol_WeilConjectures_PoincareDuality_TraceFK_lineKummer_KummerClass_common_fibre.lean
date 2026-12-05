-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.lineKummer_KummerClass_common_fibre
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T23:09:04.908815+00:00
-- url     : https://prove2.me/submissions/9d96f327-5a5b-4fb5-a10f-c01de2999353

import Mathlib
import Definitions.hex_94.hex_ab.Def_WeilConjectures_HigherDirectImage_CurveResFiniteHeavy1
import Definitions.hex_8b.hex_63.Def_WeilConjectures_PoincareDuality_TraceFKLineKummerFibreComparisonHeavy
import Theorems.hex_a2.hex_4c.Thm_WeilConjectures_PoincareDuality_TraceFK_projectiveLineKummer_fibre

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.lineKummer_KummerClass_common_fibre`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.GabberAffine
open WeilConjectures.ProjLine WeilConjectures.HigherDirectImage.Curve

namespace WeilConjectures.PoincareDuality.TraceFK

theorem lineKummer_normalized_res_comp {X Y Z : Scheme.{0}}
    (a : Z ⟶ Y) (b : Y ⟶ X) (M : Ab.{1}) (q : ℕ)
    (x : Ext (freeSheaf (smallEtaleSiteTopology X) (topEtale X)) (const X M) q) :
    (res a (const Y M) q
      ((res b (const X M) q x).comp (Ext.mk₀ (constIso b M).hom) (add_zero q))).comp
        (Ext.mk₀ (constIso a M).hom) (add_zero q) =
      (res (a ≫ b) (const X M) q x).comp
        (Ext.mk₀ (constIso (a ≫ b) M).hom) (add_zero q) := by
  have hc : (smallEtalePullbackComp a b).hom.app (const X M) ≫
      ((smallEtalePullback a).map (constIso b M).hom ≫ (constIso a M).hom) =
        (constIso (a ≫ b) M).hom := by
    rw [← constIso_comp_hom b a M, ← Category.assoc,
      (smallEtalePullbackComp a b).hom_inv_id_app, Category.id_comp]
  rw [Gabber.res_comp_mk₀, HigherDirectImage.Res.res_comp,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
  exact congrArg (fun c ↦ (res (a ≫ b) (const X M) q x).comp (Ext.mk₀ c) (add_zero q)) hc

theorem lineKummer_constDegree_res {A Ω : Type} [CommRing A] [Field Ω] [IsAlgClosed Ω]
    (ρ : A →+* Ω) {g : P1 Ω ⟶ P1 A}
    (h : IsPullback g (P1.π Ω) (P1.π A) (Spec.map (CommRingCat.ofHom ρ)))
    (m : ℕ) [NeZero m] {ζ : A} (hζ : ζ ^ m = 1)
    (hu : ∀ k : ℕ, 0 < k → k < m → IsUnit (ζ ^ k - 1))
    (hΓ : IsUnit (m : Γ(P1 A, ⊤))) (hm : (m : Ω) ≠ 0) :
    lineKummer_constDegree m hm (isPrimitiveRoot_map m hζ hu ρ)
      ((res g (constZN (P1 A) m) 2 (projectiveLineKummerClass A m hζ hu hΓ)).comp
        (Ext.mk₀ (constIso g (ZN.{0} m)).hom) (add_zero 2)) = -1 := by
  change H2muEquivZMod (P1.π Ω) m hm
    (Sheaf.H.map (phi (P1.π Ω) m (isPrimitiveRoot_map m hζ hu ρ)) 2
      ((Ext.mk₀ (freeSheafTerminalIso _ (termIsTerminal (P1 Ω))).inv).comp
        ((res g (constZN (P1 A) m) 2 (projectiveLineKummerClass A m hζ hu hΓ)).comp
          (Ext.mk₀ (constIso g (ZN.{0} m)).hom) (add_zero 2)) (zero_add 2))) = -1
  rw [Sheaf.H.map_apply, Ext.comp_assoc_of_third_deg_zero,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
  exact projectiveLineKummer_fibre h m hζ hu hΓ hm

/-- Kummer classes of the projective line agree on a common fibre -/
theorem _root_.solution
    {A B Ω : Type} [CommRing A] [CommRing B] [Field Ω] [IsAlgClosed Ω]
    (φ : A →+* B) (ρ : B →+* Ω)
    {g : P1 B ⟶ P1 A} {w : P1 Ω ⟶ P1 B}
    (h : IsPullback g (P1.π B) (P1.π A) (Spec.map (CommRingCat.ofHom φ)))
    (hw : IsPullback w (P1.π Ω) (P1.π B) (Spec.map (CommRingCat.ofHom ρ)))
    (m : ℕ) [NeZero m] {ζA : A} {ζB : B}
    (hζA : ζA ^ m = 1) (huA : ∀ k : ℕ, 0 < k → k < m → IsUnit (ζA ^ k - 1))
    (hζB : ζB ^ m = 1) (huB : ∀ k : ℕ, 0 < k → k < m → IsUnit (ζB ^ k - 1))
    (hroot : φ ζA = ζB)
    (hΓA : IsUnit (m : Γ(P1 A, ⊤))) (hΓB : IsUnit (m : Γ(P1 B, ⊤)))
    (hmΩ : (m : Ω) ≠ 0) :
    res w (constZN (P1 B) m) 2
      ((res g (constZN (P1 A) m) 2 (projectiveLineKummerClass A m hζA huA hΓA)).comp
        (Ext.mk₀ (constIso g (ZN.{0} m)).hom) (add_zero 2)) =
      res w (constZN (P1 B) m) 2 (projectiveLineKummerClass B m hζB huB hΓB) := by
  let ρA := ρ.comp φ
  have hwA : IsPullback (w ≫ g) (P1.π Ω) (P1.π A)
      (Spec.map (CommRingCat.ofHom ρA)) := by
    have hs : Spec.map (CommRingCat.ofHom ρA) =
        Spec.map (CommRingCat.ofHom ρ) ≫ Spec.map (CommRingCat.ofHom φ) := by
      rw [← Spec.map_comp]
      rfl
    rw [hs]
    exact hw.paste_horiz h
  have hr : ρA ζA = ρ ζB := by change ρ (φ ζA) = ρ ζB; rw [hroot]
  let E := lineKummer_constDegree m hmΩ (isPrimitiveRoot_map m hζB huB ρ)
  apply (CohPb.ext_postcomp_bijective (constIso w (ZN.{0} m)) 2).1
  apply E.injective
  have hc := lineKummer_normalized_res_comp w g (ZN.{0} m) 2
    (projectiveLineKummerClass A m hζA huA hΓA)
  have hA := lineKummer_constDegree_res ρA hwA m hζA huA hΓA hmΩ
  have hB := lineKummer_constDegree_res ρ hw m hζB huB hΓB hmΩ
  have hA' : E
      ((res (w ≫ g) (constZN (P1 A) m) 2 (projectiveLineKummerClass A m hζA huA hΓA)).comp
        (Ext.mk₀ (constIso (w ≫ g) (ZN.{0} m)).hom) (add_zero 2)) = -1 := by
    simpa only [E, hr] using hA
  exact (congrArg E hc).trans (hA'.trans hB.symm)

end WeilConjectures.PoincareDuality.TraceFK
end

end
