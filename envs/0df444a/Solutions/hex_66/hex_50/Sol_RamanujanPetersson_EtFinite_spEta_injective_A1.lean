-- Prove2me | solution 1 for RamanujanPetersson.EtFinite.spEta_injective_A1
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-09T13:29:42.333025+00:00
-- url     : https://prove2.me/submissions/a4e7a8f0-1d94-4cad-b133-1b859bab17e3

import Mathlib
import Definitions.hex_22.hex_c5.Def_RPLib_FX_EtFinite_004
import Definitions.hex_f3.hex_d2.Def_RPLib_FX_Lisse2D_029

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace Topology
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenPt
open RamanujanPetersson.EtFinite

namespace RamanujanPetersson.EtFinite.SpInjSol

theorem spEta_injective_of_noThinSec' (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] [IsIntegrallyClosed A] [IsNoetherianRing A]
    (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))
    {Λ : Type} [CommRing Λ] (F : EtSh Λ (Spec (CommRingCat.of A)))
    (hF : NoThinSec F) :
    Function.Injective ((GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{0} Λ)
      (spEta k A t ht)).app F).hom := by
  refine (injective_iff_map_eq_zero _).2 fun ξ hξ => ?_
  obtain ⟨W, a, y, rfl⟩ := GrothendieckTopology.Point.toPresheafFiber_jointly_surjective
    (A := ModuleCat.{0} Λ) (geomPtAt t).point (P := F.obj) ξ
  obtain ⟨B, _, _, _, Fm, a', ha', huniq⟩ := exists_chart_lift A t W a
  have hz0 := germ_spEta_restr k A t ht F Fm a' y (by
    rw [ha']
    exact (spEta_germ k A t ht F W a y).symm.trans hξ)
  have hall := germs_zero_of_uniq A F huniq _ _ hz0
  have hthin : interior (Cech.supp F ((F.obj.map Fm.op).hom y)) = ∅ := by
    by_contra hne
    obtain ⟨p, hp⟩ := Set.nonempty_iff_ne_empty.2 hne
    obtain ⟨q, hq, hqη⟩ : ∃ q ∈ interior (Cech.supp F ((F.obj.map Fm.op).hom y)),
        (LT.specEt A B).hom q = GenBr.genPt A := by
      have hO := EssSurj.genPt_mem A _ ((LT.specEt A B).hom.isOpenMap _ isOpen_interior) ⟨_, p, hp, rfl⟩
      obtain ⟨q, hq, hqη⟩ := hO
      exact ⟨q, hq, hqη⟩
    obtain ⟨y', b, hb, hne'⟩ := interior_subset hq
    have hy' : y' = GenBr.genPt A := by
      rw [← Cech.fib_over y' b, hb, hqη]
    subst hy'
    exact hne' (hall b)
  have hz := hF _ _ hthin
  have hfin := Cech.germ_map F Fm t a' y
  rw [hz, ha'] at hfin
  exact hfin.symm.trans (map_zero _)

end RamanujanPetersson.EtFinite.SpInjSol

theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] (x : A1 k)
    (hx : IsClosed ({x} : Set (A1 k))) (H : EtSh Λ (A1 k)) (h : HcZero (A1.cpt k) H) :
    Function.Injective ((GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{0} Λ)
      (spEta k (Polynomial k) x hx)).app H).hom := by
  exact RamanujanPetersson.EtFinite.SpInjSol.spEta_injective_of_noThinSec' k (Polynomial k) x hx H
    (noThinSec_of_hc (chartA1 k) (A1.cpt k) H h)
