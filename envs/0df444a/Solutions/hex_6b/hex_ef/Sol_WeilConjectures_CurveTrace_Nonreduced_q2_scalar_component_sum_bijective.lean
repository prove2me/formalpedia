-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.q2_scalar_component_sum_bijective
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:43:56.228821+00:00
-- url     : https://prove2.me/submissions/eff890cd-791c-4124-8a7d-249bf7181c22

import Mathlib
import Theorems.hex_92.hex_a9.Thm_WeilConjectures_CurveTrace_Nonreduced_cokernel_H_succ_subsingleton_of_finite_closed
import Theorems.hex_2c.hex_fb.Thm_WeilConjectures_CurveTrace_Nonreduced_component_opens_finite_boundary
import Theorems.hex_2c.hex_dc.Thm_WeilConjectures_CurveTrace_Nonreduced_muRestriction_isIso
import Theorems.hex_00.hex_c8.Thm_WeilConjectures_CurveTrace_Nonreduced_q2_component_open_sum_isIso_at
import Theorems.hex_5a.hex_0c.Thm_WeilConjectures_CurveTrace_Nonreduced_q2_component_open_sum_mono

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.q2_scalar_component_sum_bijective`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry Topology
open FiniteFields.Etale WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Nonreduced

private theorem restriction_isIso_of_geometric_points
    {P W : Scheme.{0}} (j : W ⟶ P) [IsOpenImmersion j] {F G : SmallEtaleAbelianSheaf P} (a : F ⟶ G)
    (h : ∀ {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ W),
      IsIso ((Scheme.pointSmallEtale (s ≫ j)).sheafFiber.map a)) :
    IsIso ((restr j).map a) := by
  let b := (restr j).map a
  let Pts := fun w : W => algPt W w
  have hp := isConservative_pointSmallEtale_ulift Pts (by
    ext w
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨w, default, algPt_default W w⟩)
  have hi : ∀ Φ : (ObjectProperty.ofObj (fun w : W =>
      Point.ulift.{0,1} (Scheme.pointSmallEtale (Pts w)))).FullSubcategory,
      IsIso (Φ.obj.sheafFiber (A := Ab.{1}).map b) := by
    rintro ⟨_,⟨w⟩⟩
    let s := Pts w
    change IsIso ((Point.ulift.{0,1} (Scheme.pointSmallEtale s)).sheafFiber.map b)
    rw [isIso_map_iff_of_iso (sheafFiberUliftIso _)]
    exact (isIso_map_iff_of_iso
      (Functor.isoWhiskerRight (restrIsoPullback j) (Scheme.pointSmallEtale s).sheafFiber) a).mpr
        ((isIso_map_iff_of_iso (sheafFiberPullbackIso j s) a).mp (h s))
  exact (hp.jointlyReflectIsomorphisms Ab.{1}).isIso _

private theorem scalar_sum_bijective_of_sheaf_map
    {P : Scheme.{0}} {I : Type} [Fintype I]
    (A : I → SmallEtaleAbelianSheaf P) (B : SmallEtaleAbelianSheaf P)
    (a : ∀ i, A i ⟶ B)
    (h : Function.Bijective (Sheaf.H.map (biproduct.desc a) 2)) :
    Function.Bijective (fun z : ∀ i, (A i).H 2 =>
      ∑ i, Sheaf.H.map (a i) 2 (z i)) := by
  classical
  let e := Ext.addEquivBiproduct (const P (AddCommGrpCat.of (ULift.{1} ℤ)))
    (biproduct.isBilimit A) 2
  have heq : (fun z : ∀ i, (A i).H 2 =>
      ∑ i, Sheaf.H.map (a i) 2 (z i)) =
      (Sheaf.H.map (biproduct.desc a) 2) ∘ e.symm := by
    funext z
    change (∑ i, Sheaf.H.map (a i) 2 (z i)) =
      Sheaf.H.map (biproduct.desc a) 2
        (∑ i, Sheaf.H.map (biproduct.ι A i) 2 (z i))
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Sheaf.H.map_comp_apply, biproduct.ι_desc]
  exact heq.symm ▸ (h.comp e.symm.bijective)

/-- $H^2_c$ of a curve is the sum of the $H^2_c$ of opens in its components -/
theorem _root_.solution {k : Type} [Field k] [IsAlgClosed k]
    {X P : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j]
    (p : P ⟶ Spec (.of k)) [IsProper p] (hDim : topologicalKrullDim P ≤ 1)
    (hDense : DenseRange j) [Fintype (irreducibleComponents X)]
    (U : irreducibleComponents X → X.Opens) (hU : ∀ i, (U i : Set X).Nonempty)
    (hSub : ∀ i, (U i : Set X) ⊆ (i : Set X)) (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0) :
    letI hMu : ∀ i, IsIso (muRestriction (U i).ι n) :=
      fun i => muRestriction_isIso (U i).ι (j ≫ p) n hn
    Function.Bijective (fun z : ∀ i, HcTwo ((U i).ι ≫ j) n =>
      ∑ i, Sheaf.H.map (q2OpenSheafMap (U i).ι j n) 2 (z i)) := by
  letI : ∀ i, IsIso (muRestriction (U i).ι n) :=
    fun i => muRestriction_isIso (U i).ι (j ≫ p) n hn
  obtain ⟨Z,i,hI,hFin,hRange⟩ := component_opens_finite_boundary j p hDim hDense U hU hSub
  let A := fun r : irreducibleComponents X => (shriek ((U r).ι ≫ j)).obj (mu (U r).toScheme n)
  let a := fun r => q2OpenSheafMap (U r).ι j n
  let t := biproduct.desc a
  have ht : Mono t := q2_component_open_sum_mono j U hU hSub n
  have hIso : IsIso ((restr (jCompl i)).map t) := by
    apply restriction_isIso_of_geometric_points
    intro K _ _ s
    apply q2_component_open_sum_isIso_at j U hU hSub n (s ≫ jCompl i)
    let y := (s ≫ jCompl i) default
    have hy : y ∈ (Set.range i)ᶜ := (s default).property
    rw [hRange, compl_compl] at hy
    rcases hy with ⟨x,hx,hxy⟩
    obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hx
    exact ⟨r, ⟨⟨x,hr⟩, hxy⟩⟩
  let S := ShortComplex.mk t (cokernel.π t) (cokernel.condition t)
  have hs : S.ShortExact := {
    exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel t)
    mono_f := ht
    epi_g := inferInstanceAs (Epi (cokernel.π t)) }
  have h₁ : Subsingleton ((cokernel t).H 1) :=
    cokernel_H_succ_subsingleton_of_finite_closed p i t hIso 0
  have h₂ : Subsingleton ((cokernel t).H 2) :=
    cokernel_H_succ_subsingleton_of_finite_closed p i t hIso 1
  have he : Function.Bijective (Sheaf.H.map t 2) :=
    (WeilConjectures.CurveTrace.equivOfSubsingleton hs 0 h₁ h₂).bijective
  exact scalar_sum_bijective_of_sheaf_map A _ a he

end WeilConjectures.CurveTrace.Nonreduced
end

end
