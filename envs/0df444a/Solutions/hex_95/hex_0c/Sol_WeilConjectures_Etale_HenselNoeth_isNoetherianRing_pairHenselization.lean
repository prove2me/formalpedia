-- Prove2me | solution 1 for WeilConjectures.Etale.HenselNoeth.isNoetherianRing_pairHenselization
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:08:38.666356+00:00
-- url     : https://prove2.me/submissions/2925e088-f2ac-4599-a062-7aa8b03b6cd3

import Mathlib
import Definitions.hex_fe.hex_ea.Def_WeilConjectures_Etale_AdicCompletionFlatHeavy
import Definitions.hex_f2.hex_26.Def_WeilConjectures_Etale_HenselNoethPairHeavy
import Definitions.hex_09.hex_3c.Def_WeilConjectures_Etale_HenselizationPairHeavy
import Theorems.hex_53.hex_a6.Thm_RingHom_IsIndEtale_flat
import Theorems.hex_ee.hex_33.Thm_WeilConjectures_Etale_HenselNoeth_flat_comp_of_quot

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.HenselNoeth.isNoetherianRing_pairHenselization`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits

namespace WeilConjectures.Etale.HenselNoeth

open WeilConjectures.Etale WeilConjectures.Etale.Henselization

universe u

/-- The henselization of a Noetherian pair is Noetherian -/
theorem _root_.solution {A : Type u} [CommRing A] [IsNoetherianRing A]
    (I : Ideal A) : IsNoetherianRing (pairHenselization I) := by
  classical
  let S := (pairHenselization I : Type u)
  let c := algebraicHenselizationCounit (henselizationQuotientMap I)
  have hc : c.comp (algebraMap A S) = Ideal.Quotient.mk I :=
    (algebraicHenselizationCounit_comp_algebraMap _).trans (RingHom.id_comp _)
  have hker : RingHom.ker c = I.map (algebraMap A S) := algebraicHenselizationCounit_quotient_ker I
  have hflatS : Module.Flat A S :=
    RingHom.flat_algebraMap_iff.mp (algebraicHenselization_isIndEtale _).flat
  let J := I.map (algebraMap A S)
  have hJ : J.FG := Ideal.FG.map (IsNoetherian.noetherian I) _
  have hjac : J ≤ Ideal.jacobson ⊥ := (henselianRing_pairHenselization I).jac
  have : IsNoetherianRing (S ⧸ J) := isNoetherianRing_of_ringEquiv _ (quotientEquiv I).symm
  have hlevS := levelwise I c hc hker
  refine isNoetherianRing_of_forall_fin J hJ hjac fun l s ↦ ?_

  have : PreservesColimit (pairRing I) (forget CommRingCat.{u}) :=
    have : PreservesFilteredColimits (forget CommRingCat.{u}) :=
      CommRingCat.FilteredColimits.forget_preservesFilteredColimits
    PreservesFilteredColimitsOfSize.preserves_filtered_colimits (PairNbhd I) |>.preservesColimit
  have hcol := isColimitOfPreserves (forget CommRingCat.{u}) (isColimitPairRingCocone I)
  choose j xj hxj using fun i ↦ Types.jointly_surjective_of_isColimit hcol (s i)
  let fs : Finset (PairNbhd I) := Finset.univ.image j
  let q : PairNbhd I := IsFiltered.sup fs ∅
  let mq (i : Fin l) : j i ⟶ q := IsFiltered.toSup fs ∅ (by simp [fs])
  let B := ((pairAlg I).obj q : Type u)
  let ιq : B →+* S := ((pairRingCocone I).ι.app q).hom
  have hx : ∀ i, ιq ((pairRing I).map (mq i) (xj i)) = s i := fun i ↦
    (ConcreteCategory.congr_hom ((pairRingCocone I).w (mq i)) (xj i)).trans (hxj i)
  have hιA : ιq.comp (algebraMap A B) = algebraMap A S :=
    RingHom.ext fun a ↦ (colimit.ι (pairAlg I) q).hom.commutes a
  let σ := algebraicHenselizationDiagramToTarget (henselizationQuotientMap I) q
  have hσ : σ.comp (algebraMap A B) = Ideal.Quotient.mk I :=
    (algebraicHenselizationDiagramToTarget_comp_algebraMap _ q).trans (RingHom.id_comp _)
  have hcι : c.comp ιq = σ := algebraicHenselizationCounit_comp_ι _ q

  obtain ⟨β, hβ1, hβ⟩ := exists_away_ker_eq I (algebraMap A B)
    (RingHom.etale_algebraMap.mpr inferInstance) σ hσ
  let B' := Localization.Away β
  let σ' := awayLift I σ β hβ1
  have hφ' : algebraMap A B' = (algebraMap B B').comp (algebraMap A B) :=
    IsScalarTower.algebraMap_eq A B B'
  have hσ' : σ'.comp (algebraMap A B') = Ideal.Quotient.mk I := by
    refine RingHom.ext fun a ↦ ?_
    rw [hφ', RingHom.comp_apply, RingHom.comp_apply, awayLift_algebraMap, ← RingHom.comp_apply,
      hσ]
  have hker' : RingHom.ker σ' = I.map (algebraMap A B') := by
    rw [hφ']
    exact ker_awayLift I (algebraMap A B) σ hσ β hβ1 hβ
  have hunit : IsUnit (ιq β) := by
    refine Ideal.isUnit_of_sub_one_mem_jacobson_bot _ (hjac ?_)
    rw [show J = RingHom.ker c from hker.symm, RingHom.mem_ker, map_sub, map_one,
      ← RingHom.comp_apply, hcι, hβ1, sub_self]
  let ψ : B' →+* S := IsLocalization.Away.lift β hunit
  have hψ : ∀ x : B, ψ (algebraMap B B' x) = ιq x := fun x ↦ IsLocalization.Away.lift_eq β hunit x
  have hψA : ψ.comp (algebraMap A B') = algebraMap A S := by
    rw [hφ', ← RingHom.comp_assoc, IsLocalization.Away.lift_comp, hιA]
  have : Algebra.FiniteType A B := inferInstance
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
  have : IsNoetherianRing B' := IsLocalization.isNoetherianRing (.powers β) B' inferInstance
  have hlevB := levelwise I σ' hσ' hker'
  have hI : (I.map (algebraMap A B')).map ψ = J := by rw [Ideal.map_map, hψA]
  refine ⟨B', inferInstance, ψ, fun i ↦ algebraMap B B' ((pairRing I).map (mq i) (xj i)),
    fun i ↦ by rw [hψ, hx], flat_comp_of_quot J hJ ψ _ hI (fun m y ↦ ?_) (fun m b hb ↦ ?_)⟩
  · obtain ⟨a, ha⟩ := (hlevS m).1 y
    exact ⟨algebraMap A B' a, by rw [← RingHom.comp_apply, hψA]; exact ha⟩
  · obtain ⟨a, ha⟩ := (hlevB m).1 b
    have h1 : ψ (b - algebraMap A B' a) ∈ J ^ m := by
      rw [← hI, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ ha
    rw [map_sub, ← RingHom.comp_apply, hψA] at h1
    have h2 : algebraMap A S a ∈ J ^ m := by
      have := sub_mem hb h1
      rwa [sub_sub_cancel] at this
    have h3 : algebraMap A B' a ∈ I.map (algebraMap A B') ^ m := by
      rw [← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ ((hlevS m).2 a h2)
    have := add_mem ha h3
    rwa [sub_add_cancel] at this

end WeilConjectures.Etale.HenselNoeth
end

end
