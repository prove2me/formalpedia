-- Prove2me | solution 1 for ModularHypQEC.eq_S63
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T06:48:19.978263+00:00
-- url     : https://prove2.me/submissions/2585f6dc-19de-4645-b5c8-761dbda7d4f5

import Mathlib
import Definitions.hex_c6.hex_b4.Def_ModularHypQEC_ColourCodeSurface

set_option autoImplicit false

open Finset ModularHypQEC

namespace ModularHypQEC

variable (T : ColourTriangulation) (h : T.IsClosedSurface)
include h

private def edge (C : Fin 3) (f : T.F) : (T.restricted C).E :=
  ⟨T.fe f C, h.2.1 f C⟩

private theorem res_fiber (C : Fin 3) (x : T.F → ZMod 2) (e : (T.restricted C).E) :
    T.res C x e = ∑ f ∈ univ.filter (fun f => edge T h C f = e), x f := by
  rw [ColourTriangulation.res, sum_filter]
  apply sum_congr rfl
  intro f _
  by_cases he : T.fe f C = e.val
  · rw [if_pos he, if_pos (show edge T h C f = e from Subtype.ext he)]
  · rw [if_neg he, if_neg (show edge T h C f ≠ e from fun hh => he (congrArg Subtype.val hh))]

private theorem two_faces (C : Fin 3) (e : (T.restricted C).E) :
    ∃ f g : T.F, f ≠ g ∧ univ.filter (fun f => edge T h C f = e) = {f, g} := by
  apply card_eq_two.mp
  rw [show univ.filter (fun f => edge T h C f = e) =
      univ.filter (fun f => T.fe f (T.ecol e.val) = e.val) from by
    ext f
    simp only [mem_filter, mem_univ, true_and, e.property]
    exact ⟨congrArg Subtype.val, fun hf => Subtype.ext hf⟩]
  exact h.2.2.2.1 e.val

private theorem face_pair (C : Fin 3) (e : (T.restricted C).E)
    (f g : T.F) (hfg : f ≠ g) (hf : edge T h C f = e) (hg : edge T h C g = e) :
    univ.filter (fun f => edge T h C f = e) = {f, g} := by
  apply (eq_of_subset_of_card_le (s := {f,g}) (t := univ.filter (fun f => edge T h C f = e)) ?_ ?_).symm
  · intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl
    · simp [hf]
    · simp [hg]
  · obtain ⟨a,b,hab,he⟩ := two_faces T h C e
    rw [he, card_insert_of_notMem (notMem_singleton.mpr hab), card_insert_of_notMem (notMem_singleton.mpr hfg)]
    simp

private theorem res_flat (C : Fin 3) (x : T.F → ZMod 2) (hx : T.res C x = 0)
    {f g : T.F} (hfg : f ≠ g) (he : T.fe f C = T.fe g C) : x f = x g := by
  have hg : edge T h C g = edge T h C f := Subtype.ext he.symm
  have hp := congrFun hx (edge T h C f)
  rw [res_fiber T h, face_pair T h C _ f g hfg rfl hg, sum_insert (notMem_singleton.mpr hfg),
    sum_singleton, Pi.zero_apply] at hp
  linear_combination hp - ZModModule.add_self (x g)

private def liftStar (C : Fin 3) (b : (T.restricted C).F → ZMod 2) (f : T.F) : ZMod 2 :=
  b ⟨T.fv f C, h.1 f C⟩

private theorem lift_mem (C : Fin 3) (b : (T.restricted C).F → ZMod 2) :
    liftStar T h C b ∈ T.stabSpan := by
  classical
  have he : liftStar T h C b = ∑ v : (T.restricted C).F, b v • T.checkRow v.val := by
    ext f
    rw [Finset.sum_apply]
    simp only [liftStar, Pi.smul_apply, smul_eq_mul, ColourTriangulation.checkRow,
      ColourTriangulation.star, mem_filter, mem_univ, true_and]
    rw [sum_eq_single ⟨T.fv f C, h.1 f C⟩]
    · simp [h.1]
    · intro v _ hv
      have hvC : T.vcol v.val = C := v.property
      rw [hvC, if_neg (fun hv' => hv (Subtype.ext hv'.symm)), mul_zero]
    · exact fun hn => (hn (mem_univ _)).elim
  rw [he]
  exact T.stabSpan.sum_mem fun v _ => T.stabSpan.smul_mem _ (Submodule.subset_span ⟨v.val,rfl⟩)

private theorem res_lift_self (C : Fin 3) (b : (T.restricted C).F → ZMod 2) :
    T.res C (liftStar T h C b) = (T.restricted C).bd2 b := by
  classical
  ext e
  change _ = ∑ v : (T.restricted C).F,
    (∑ f : T.F, if T.fv f C = v.val ∧ T.fe f C = e.val then 1 else 0) * b v
  simp only [sum_mul]
  rw [sum_comm]
  unfold ColourTriangulation.res
  apply sum_congr rfl
  intro f _
  rw [sum_eq_single ⟨T.fv f C, h.1 f C⟩]
  · by_cases he : T.fe f C = e.val <;> simp [liftStar, he]
  · intro v _ hv
    simp [show T.fv f C ≠ v.val from fun he => hv (Subtype.ext he.symm)]
  · exact fun hn => (hn (mem_univ _)).elim

private theorem res_lift_other (C D : Fin 3) (hne : C ≠ D)
    (b : (T.restricted C).F → ZMod 2) :
    T.res D (liftStar T h C b) = 0 := by
  classical
  ext e
  obtain ⟨f,g,hfg,he⟩ := two_faces T h D e
  have hf : T.fe f D = e.val := by
    have hm : f ∈ univ.filter (fun f => edge T h D f = e) := by rw [he]; simp
    exact congrArg Subtype.val (mem_filter.mp hm).2
  have hg : T.fe g D = e.val := by
    have hm : g ∈ univ.filter (fun f => edge T h D f = e) := by rw [he]; simp
    exact congrArg Subtype.val (mem_filter.mp hm).2
  have hs : T.fv f C = T.fv g C := by rw [← h.2.2.1 f D C hne, hf, ← hg, h.2.2.1 g D C hne]
  rw [res_fiber T h, he, sum_insert (notMem_singleton.mpr hfg), sum_singleton, Pi.zero_apply]
  change b ⟨T.fv f C, _⟩ + b ⟨T.fv g C, _⟩ = 0
  rw [show (⟨T.fv f C, h.1 f C⟩ : (T.restricted C).F) = ⟨T.fv g C, h.1 g C⟩ from Subtype.ext hs]
  exact ZModModule.add_self _

omit h in
private theorem res_sub (C : Fin 3) (x y : T.F → ZMod 2) :
    T.res C (x-y) = T.res C x - T.res C y := by
  ext e
  simp only [ColourTriangulation.res, Pi.sub_apply, ← sum_sub_distrib]
  apply sum_congr rfl
  intro f _
  split <;> simp

private theorem both_bound (x : T.F → ZMod 2) (C D E : Fin 3)
    (hCD : C ≠ D) (hEC : E ≠ C) (hED : E ≠ D)
    (hC : (T.restricted C).IsBoundary (T.res C x))
    (hD : (T.restricted D).IsBoundary (T.res D x)) : x ∈ T.stabSpan := by
  classical
  obtain ⟨b,hb⟩ := hC
  obtain ⟨d,hd⟩ := hD
  let y := x - liftStar T h C b - liftStar T h D d
  have hyC : T.res C y = 0 := by
    dsimp only [y]
    rw [res_sub, res_sub, res_lift_self T h, res_lift_other T h D C hCD.symm, hb, sub_self, sub_zero]
  have hyD : T.res D y = 0 := by
    dsimp only [y]
    rw [res_sub, res_sub, res_lift_other T h C D hCD, res_lift_self T h, hd, sub_zero, sub_self]
  have flat (f g : T.F) (he : T.fv f E = T.fv g E) : y f = y g := by
    have hr := h.2.2.2.2 (T.fv f E) f g (by simp [h.1]) (by simpa [h.1] using he.symm)
    have hr' : Relation.ReflTransGen
        (fun g g' => T.fv g E = T.fv f E ∧ ∃ c, c ≠ E ∧ g ≠ g' ∧ T.fe g c = T.fe g' c)
        f g := by simpa [h.1] using hr
    clear hr he
    induction hr' with
    | refl => rfl
    | tail _ hh ih =>
      obtain ⟨_, c, hc, hne, heq⟩ := hh
      have hc' : c = C ∨ c = D := by
        fin_cases c <;> fin_cases C <;> fin_cases D <;> fin_cases E <;> simp_all
      rcases hc' with hc' | hc'
      · exact ih.trans (res_flat T h C y hyC hne (hc' ▸ heq))
      · exact ih.trans (res_flat T h D y hyD hne (hc' ▸ heq))
  let a (v : (T.restricted E).F) : ZMod 2 :=
    if hv : ∃ f : T.F, T.fv f E = v.val then y (Classical.choose hv) else 0
  have hay : liftStar T h E a = y := by
    ext f
    unfold liftStar a
    have hf : ∃ g : T.F, T.fv g E = T.fv f E := ⟨f,rfl⟩
    rw [dif_pos hf]
    exact flat _ _ (Classical.choose_spec hf)
  have hy := hay ▸ lift_mem T h E a
  have hx : x = y + liftStar T h D d + liftStar T h C b := by dsimp [y]; abel
  rw [hx]
  exact T.stabSpan.add_mem (T.stabSpan.add_mem hy (lift_mem T h D d)) (lift_mem T h C b)

private theorem res_cycle (x : T.F → ZMod 2) (hx : T.Hmul x = 0) (C : Fin 3) :
    (T.restricted C).IsCycle (T.res C x) := by
  classical
  ext v
  change (∑ e : (T.restricted C).E, _ * T.res C x e) = 0
  have he (e : (T.restricted C).E) :
      (T.restricted C).d1 e v = if T.ev e.val (T.vcol v.val) = v.val then 1 else 0 := by
    change (∑ c : Fin 3, if c ≠ T.ecol e.val ∧ T.ev e.val c = v.val then 1 else 0) = _
    rw [sum_eq_single (T.vcol v.val)]
    · simp [e.property, v.property]
    · intro c _ hc
      have hev : T.vcol (T.ev e.val c) = c ∨ c = C := by
        by_cases hn : c = C
        · exact Or.inr hn
        · left
          obtain ⟨f,g,hfg,hp⟩ := two_faces T h C e
          have hm : f ∈ univ.filter (fun f => edge T h C f = e) := by rw [hp]; simp
          have hf : T.fe f C = e.val := congrArg Subtype.val (mem_filter.mp hm).2
          rw [← hf, h.2.2.1 f C c hn, h.1]
      rcases hev with hev | rfl
      · simp [show T.ev e.val c ≠ v.val from fun hh => hc (hev.symm.trans (congrArg T.vcol hh))]
      · simp [e.property]
    · simp
  calc
    _ = ∑ e : (T.restricted C).E, ∑ f ∈ univ.filter (fun f => edge T h C f = e),
        (if T.fv f (T.vcol v.val) = v.val then 1 else 0) * x f := by
      apply sum_congr rfl
      intro e _
      rw [he, res_fiber T h, mul_sum]
      apply sum_congr rfl
      intro f hf
      have hf' : T.fe f C = e.val := congrArg Subtype.val (mem_filter.mp hf).2
      rw [← hf', h.2.2.1 f C _ v.property]
    _ = ∑ f : T.F, (if T.fv f (T.vcol v.val) = v.val then 1 else 0) * x f :=
      Finset.sum_fiberwise univ (edge T h C) _
    _ = 0 := by simpa [ColourTriangulation.Hmul, ColourTriangulation.star, sum_filter, ite_mul]
      using congrFun hx v.val

private theorem weight_le (x : T.F → ZMod 2) (C : Fin 3) :
    (T.restricted C).chainWeight (T.res C x) ≤ T.hw x := by
  classical
  apply card_le_card_of_surjOn (edge T h C)
  intro e he
  have he' := (mem_filter.mp he).2
  rw [res_fiber T h] at he'
  have ⟨f,hf,hx⟩ : ∃ f ∈ univ.filter (fun f => edge T h C f = e), x f ≠ 0 := by
    by_contra! hh
    exact he' (sum_eq_zero hh)
  exact ⟨f, mem_filter.mpr ⟨mem_univ _,hx⟩, (mem_filter.mp hf).2⟩

omit h in
theorem _root_.solution (T : ColourTriangulation) (hT : T.IsColourCodeSurface) : T.dres ≤ T.xDistance := by
  have h := hT.1
  unfold ColourTriangulation.xDistance
  refine le_iInf fun x => le_iInf fun _ => le_iInf fun hx => le_iInf fun hnon => ?_
  have bound (C : Fin 3) (hb : ¬ (T.restricted C).IsBoundary (T.res C x)) :
      T.sres C ≤ (T.hw x : ℕ∞) := by
    unfold ColourTriangulation.sres F2Complex.systole
    refine (iInf_le_of_le (T.res C x) (iInf_le_of_le (res_cycle T h x hx C)
      (iInf_le_of_le hb ?_)))
    exact_mod_cast weight_le T h x C
  have pair (C D E : Fin 3) (hCD : C ≠ D) (hEC : E ≠ C) (hED : E ≠ D) :
      min (T.sres C) (T.sres D) ≤ (T.hw x : ℕ∞) := by
    by_cases hc : (T.restricted C).IsBoundary (T.res C x)
    · have hd : ¬ (T.restricted D).IsBoundary (T.res D x) :=
        fun hd => hnon (both_bound T h x C D E hCD hEC hED hc hd)
      exact (min_le_right _ _).trans (bound D hd)
    · exact (min_le_left _ _).trans (bound C hc)
  unfold ColourTriangulation.dres median3
  rw [min_comm (max _ _) _, min_max_distrib_left]
  exact max_le (pair 0 1 2 (by decide) (by decide) (by decide))
    (max_le (pair 2 0 1 (by decide) (by decide) (by decide))
      (pair 2 1 0 (by decide) (by decide) (by decide)))

end ModularHypQEC
