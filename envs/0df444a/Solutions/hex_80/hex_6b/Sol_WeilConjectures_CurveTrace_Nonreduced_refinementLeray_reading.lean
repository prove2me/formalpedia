-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.refinementLeray_reading
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T07:38:37.279115+00:00
-- url     : https://prove2.me/submissions/5c6d3ffc-ceae-435a-9ef1-d5d663fdfe67

import Mathlib
import Definitions.hex_2b.hex_74.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveReduction
import Theorems.hex_86.hex_fe.Thm_WeilConjectures_PoincareDuality_TraceFK_normalizedRelativePull_augmentation
import Theorems.hex_60.hex_9d.Thm_WeilConjectures_PoincareDuality_TraceFK_refinementRelativeLerayConst_eq_reference
import Theorems.hex_fa.hex_b9.Thm_WeilConjectures_CurveTrace_Nonreduced_pullbackCoeff_eq_finite_cohomology

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.refinementLeray_reading`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {Y Y' : Scheme.{0}} (g : Y' ⟶ Y)

variable {K K' : Type} [Field K] [Field K'] (c : Y ⟶ Spec (.of K)) (c' : Y' ⟶ Spec (.of K'))
  (ρ : K →+* K') (hgc : g ≫ c = c' ≫ Spec.map (CommRingCat.ofHom ρ))

variable (N : ℕ) [NeZero N] {ζ : K} (hζ : IsPrimitiveRoot ζ N) (hζ' : IsPrimitiveRoot (ρ ζ) N)

include hgc in

theorem H_map_phi_pullbackH (i : ℕ) (x : (constZN Y N).H i) :
    Sheaf.H.map (phi c' N hζ') i (pullbackH g (ZN N) i x) =
      pullbackCoeff g (betaMu g N) i (Sheaf.H.map (phi c N hζ) i x) := by
  rw [pullbackH_eq_coeff]
  exact (pullbackCoeff_naturality g (phi c N hζ) (phi c' N hζ') (betaConst g (ZN N)) (betaMu g N)
    (phi_betaMu g c c' ρ hgc N hζ hζ') i x).symm

end WeilConjectures.Etale
end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality.TraceFK (refinementRelativeLerayConst refinementRelativeLerayConst_eq_reference normalizedRefinementSupportMap normalizedRefinementPull normalizedRelativePull_augmentation constSupportAug)

namespace WeilConjectures.CurveTrace.Nonreduced

local notation "PB" => smallEtalePullback
local notation "PF" => smallEtalePushforward

private theorem ls_phi {k : Type} [Field k] {X Y : Scheme.{0}}
    (f : Y ⟶ X) (c : X ⟶ Spec (.of k)) (d : Y ⟶ Spec (.of k))
    (h : f ≫ c = d) (n : ℕ) [NeZero n] {ζ : k} (hζ : IsPrimitiveRoot ζ n) :
    (PB f).map (phi c n hζ) ≫ muRestriction f n = (constIso f (ZN n)).hom ≫ phi d n hζ := by
  have hid : CommRingCat.ofHom (RingHom.id k) = 𝟙 (CommRingCat.of k) := rfl
  have hh : f ≫ c = d ≫ Spec.map (CommRingCat.ofHom (RingHom.id k)) := by
    rw [hid, Spec.map_id, Category.comp_id, h]
  have hφ := flat_naturality f (phi c n hζ) (phi d n hζ)
    (betaConst f (ZN n)) (betaMu f n) (phi_betaMu f c d (RingHom.id k) hh n hζ hζ)
  rw [show flat f (betaConst f (ZN n)) = (constIso f (ZN n)).hom from
    ((adjG f).homEquiv _ _).symm_apply_apply _] at hφ
  exact hφ

private theorem ls_forget {k : Type} [Field k] {X Q : Scheme.{0}} (j : X ⟶ Q) [IsOpenImmersion j]
    (q : Q ⟶ Spec (.of k)) (n : ℕ) [NeZero n] {ζ : k} (hζ : IsPrimitiveRoot ζ n)
    [IsIso (muRestriction j n)] :
    (shriek j).map (inv (phi (j ≫ q) n hζ)) ≫ constSupportAug j (ZN n) ≫ phi q n hζ =
      (shriek j).map ((asIso (muRestriction j n)).inv ≫ ((restrIsoPullback j).app (mu Q n)).inv) ≫
        (shriekAdj j).counit.app (mu Q n) := by
  have hN : (shriekAdj j).counit.app (const Q (ZN n)) ≫ phi q n hζ =
      (shriek j).map ((restr j).map (phi q n hζ)) ≫ (shriekAdj j).counit.app (mu Q n) :=
    ((shriekAdj j).counit.naturality (phi q n hζ)).symm
  have hR : (restrIsoPullback j).inv.app (const Q (ZN n)) ≫ (restr j).map (phi q n hζ) =
      (PB j).map (phi q n hζ) ≫ (restrIsoPullback j).inv.app (mu Q n) :=
    ((restrIsoPullback j).inv.naturality (phi q n hζ)).symm
  have hP : (constIso j (ZN n)).inv ≫ (PB j).map (phi q n hζ) =
      phi (j ≫ q) n hζ ≫ inv (muRestriction j n) := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← ls_phi j q (j ≫ q) rfl n hζ, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  have hS : inv (phi (j ≫ q) n hζ) ≫ (constIso j (ZN n)).inv ≫
      (restrIsoPullback j).inv.app (const Q (ZN n)) ≫ (restr j).map (phi q n hζ) =
      (asIso (muRestriction j n)).inv ≫ ((restrIsoPullback j).app (mu Q n)).inv := by
    rw [hR, reassoc_of% hP, IsIso.inv_hom_id_assoc, asIso_inv, Iso.app_inv]
  unfold constSupportAug
  rw [Category.assoc, hN, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, ← hS]
  simp only [Category.assoc]

/-- Reading a refinement of a finite model through the relative Leray identification -/
theorem _root_.solution {k : Type} [Field k] [IsAlgClosed k] {X Q Xb Y : Scheme.{0}}
    (jXb : X ⟶ Xb) (j : X ⟶ Q) [IsOpenImmersion jXb] [IsOpenImmersion j] {r : Xb ⟶ Q}
    (h : IsPullback (𝟙 X) jXb j r) (p : Q ⟶ Y) [IsFinite r] [IsFinite p]
    (q : Q ⟶ Spec (.of k)) (c : Xb ⟶ Spec (.of k)) (hc : r ≫ q = c)
    (n : ℕ) [NeZero n] {ζ : k} (hζ : IsPrimitiveRoot ζ n) [IsIso (muRestriction j n)] (z : HcTwo j n) :
    Sheaf.H.map (phi c n hζ) 2
      (Sheaf.H.map ((shriek jXb).map ((constIso jXb (ZN n)).inv ≫
          (restrIsoPullback jXb).inv.app (const Xb (ZN n))) ≫ (shriekAdj jXb).counit.app (const Xb (ZN n))) 2
        (refinementRelativeLerayConst jXb j h p (ZN n) 2
          (Sheaf.H.map ((shriek j).map (inv (phi (j ≫ q) n hζ))) 2 z))) =
      pullbackCoeff r (betaMu r n) 2 (forgetSupport j n z) := by
  let A := ZN n
  let z₀ := Sheaf.H.map ((shriek j).map (inv (phi (j ≫ q) n hζ))) 2 z
  let β₀ := normalizedRefinementSupportMap jXb j h A

  have h1 : refinementRelativeLerayConst jXb j h p A 2 z₀ = pullbackCoeff r β₀ 2 z₀ := by
    rw [refinementRelativeLerayConst_eq_reference, pullbackCoeff_eq_finite_cohomology]
    rfl

  have hcond : constSupportAug j A ≫ betaConst r A = β₀ ≫ (PF r).map (constSupportAug jXb A) := by
    have haug := normalizedRelativePull_augmentation jXb j h (𝟙 Q) A
    have hU : constSupportAug j A ≫ (adjG r).unit.app (const Q A) =
        (adjG r).unit.app _ ≫ (PF r).map ((PB r).map (constSupportAug j A)) :=
      (adjG r).unit.naturality (constSupportAug j A)
    change constSupportAug j A ≫ (adjG r).homEquiv _ _ (constIso r A).hom =
      ((adjG r).unit.app _ ≫ (PF r).map (normalizedRefinementPull jXb j h A)) ≫ (PF r).map (constSupportAug jXb A)
    rw [Adjunction.homEquiv_unit, reassoc_of% hU, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
    congr 2
    exact haug.symm
  have h2 : Sheaf.H.map (constSupportAug jXb A) 2 (pullbackCoeff r β₀ 2 z₀) =
      pullbackCoeff r (betaConst r A) 2 (Sheaf.H.map (constSupportAug j A) 2 z₀) :=
    (pullbackCoeff_naturality r (constSupportAug j A) (constSupportAug jXb A) β₀ (betaConst r A) hcond 2 z₀).symm

  have hid : CommRingCat.ofHom (RingHom.id k) = 𝟙 (CommRingCat.of k) := rfl
  have hgc : r ≫ q = c ≫ Spec.map (CommRingCat.ofHom (RingHom.id k)) := by
    rw [hid, Spec.map_id, Category.comp_id, hc]
  have h3 := H_map_phi_pullbackH r q c (RingHom.id k) hgc n hζ hζ 2 (Sheaf.H.map (constSupportAug j A) 2 z₀)
  rw [pullbackH_eq_coeff] at h3
  change Sheaf.H.map (phi c n hζ) 2 (Sheaf.H.map (constSupportAug jXb A) 2
    (refinementRelativeLerayConst jXb j h p A 2 z₀)) = _
  rw [h1, h2, h3]
  congr 1
  unfold forgetSupport
  have e := congrArg (fun g ↦ Sheaf.H.map g 2 z) (ls_forget j q n hζ)
  simp only [Sheaf.H.map_comp_apply] at e
  exact e.trans (Sheaf.H.map_comp_apply (f := (shriek j).map ((asIso (muRestriction j n)).inv ≫
    ((restrIsoPullback j).app (mu Q n)).inv)) ((shriekAdj j).counit.app (mu Q n)) z).symm

end WeilConjectures.CurveTrace.Nonreduced
end

end
