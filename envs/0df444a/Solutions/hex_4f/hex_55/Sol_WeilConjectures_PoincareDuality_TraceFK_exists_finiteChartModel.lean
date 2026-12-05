-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.exists_finiteChartModel
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T00:37:37.631568+00:00
-- url     : https://prove2.me/submissions/80060867-ee51-4b53-a3c4-b247ed8ec98b

import Mathlib
import Definitions.hex_4b.hex_d8.Def_WeilConjectures_PoincareDuality_TraceFKQfTrace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.exists_finiteChartModel`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace WeilConjectures.PoincareDuality.TraceFK

set_option backward.isDefEq.respectTransparency.types false in

/-- Quasi-finite points have finite charts -/
theorem _root_.solution {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.FiniteType R S] (x : PrimeSpectrum S) [Algebra.QuasiFiniteAt R x.asIdeal] :
    ∃ (s : S), s ∉ x.asIdeal ∧
      ∃ c : Model (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away s))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R S))), IsFinite c.p := by
  obtain ⟨T, hT, r, hr, hb⟩ :=
    Algebra.QuasiFiniteAt.exists_fg_and_exists_notMem_and_awayMap_bijective (R := R) x.asIdeal
  let a := Localization.awayMapₐ T.val r
  let e := RingEquiv.ofBijective a.toRingHom hb
  let l := Spec.map (CommRingCat.ofHom (algebraMap T (Localization.Away r)))
  let p := Spec.map (CommRingCat.ofHom (algebraMap R T))
  let j := (Scheme.Spec.mapIso e.toCommRingCatIso.op).hom ≫ l
  letI : Module.Finite R T := ⟨(Submodule.fg_top _).mpr hT⟩
  have hp : IsFinite p := (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.mpr inferInstance)
  have hj : IsOpenImmersion j := by
    change IsOpenImmersion ((Scheme.Spec.mapIso e.toCommRingCatIso.op).hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap T (Localization.Away r))))
    infer_instance
  have hfac : j ≫ p =
      Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away r.val))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R S)) := by
    change (Spec.map (CommRingCat.ofHom a.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap T (Localization.Away r)))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R T)) = _
    rw [Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun z ↦ ?_)
    change a (algebraMap T (Localization.Away r) (algebraMap R T z)) =
      algebraMap S (Localization.Away r.val) (algebraMap R S z)
    rw [← IsScalarTower.algebraMap_apply R T, ← IsScalarTower.algebraMap_apply R S]
    exact a.commutes z
  exact ⟨r.val, hr, { P := Spec (.of T)
                      j := j
                      p := p
                      open_j := hj
                      proper_p := inferInstanceAs (IsProper p)
                      fac := hfac }, hp⟩

end WeilConjectures.PoincareDuality.TraceFK
end

end
