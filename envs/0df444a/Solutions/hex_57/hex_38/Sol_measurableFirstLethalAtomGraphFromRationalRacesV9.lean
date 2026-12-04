-- Prove2me | solution 1 for measurableFirstLethalAtomGraphFromRationalRacesV9
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T11:48:48.335324+00:00
-- url     : https://prove2.me/submissions/8346920a-8732-4a6f-a050-f6f6c1592856

import Theorems.hex_9e.hex_b4.Thm_excursionSomeMeasurableEmbeddingV9
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
open MeasureTheory Set Function Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    (I : Set ExcursionMarkV2) (hI : MeasurableSet I)
    (D : Nat → Set ExcursionMarkV2) (hD : ∀ j, MeasurableSet (D j))
    (hSep : ∀ a b : ExcursionMarkV2, (∀ j, a ∈ D j ↔ b ∈ D j) → a = b)
    (v : Nat → NNReal) (hv : ∀ t : NNReal, ∀ l : WithTop NNReal,
      (t : WithTop NNReal) < l → ∃ k, t ≤ v k ∧ (v k : WithTop NNReal) < l) :
    let Good (N : Measure (NNReal × ExcursionMarkV2)) (l : WithTop NNReal) (J : Option ExcursionMarkV2) :=
      (∀ k, (v k : WithTop NNReal) < l ↔ N (Ioc 0 (v k) ×ˢ I) = 0) ∧
      (J = none ↔ l = ⊤) ∧
      (∀ j, J ∈ Option.some '' D j ↔ ∃ k, N (Ioc 0 (v k) ×ˢ (I ∩ D j)) ≠ 0 ∧
          N (Ioc 0 (v k) ×ˢ (I ∩ (D j)ᶜ)) = 0)
    MeasurableSet {z : Measure (NNReal × ExcursionMarkV2) × WithTop NNReal × Option ExcursionMarkV2 |
      Good z.1 z.2.1 z.2.2} ∧
      ∀ N l J l' J', Good N l J → Good N l' J' → l = l' ∧ J = J' := by
  classical
  dsimp only
  let X := Measure (NNReal × ExcursionMarkV2) × WithTop NNReal × Option ExcursionMarkV2
  have mIff (p q : X → Prop) (hp : MeasurableSet {z | p z}) (hq : MeasurableSet {z | q z}) :
      MeasurableSet {z | p z ↔ q z} := by
    have e : {z | p z ↔ q z} = ({z | p z} ∩ {z | q z}) ∪ ({z | p z}ᶜ ∩ {z | q z}ᶜ) := by
      ext z; simp only [mem_setOf_eq, mem_inter_iff, mem_union, mem_compl_iff]; tauto
    rw [e]
    exact (hp.inter hq).union (hp.compl.inter hq.compl)
  have mAll (p : Nat → X → Prop) (hp : ∀ n, MeasurableSet {z | p n z}) :
      MeasurableSet {z | ∀ n, p n z} := by
    simpa only [setOf_forall] using MeasurableSet.iInter hp
  have mAny (p : Nat → X → Prop) (hp : ∀ n, MeasurableSet {z | p n z}) :
      MeasurableSet {z | ∃ n, p n z} := by
    simpa only [setOf_exists] using MeasurableSet.iUnion hp
  have mT : Measurable (fun z : X => z.2.1) := measurable_fst.comp measurable_snd
  have mJ : Measurable (fun z : X => z.2.2) := measurable_snd.comp measurable_snd
  have mZ (t : NNReal) (B : Set ExcursionMarkV2) (hb : MeasurableSet B) :
      MeasurableSet {z : X | z.1 (Ioc 0 t ×ˢ B) = 0} :=
    ((Measure.measurable_coe (measurableSet_Ioc.prod hb)).comp measurable_fst) (measurableSet_singleton _)
  have mNone : MeasurableSet ({none} : Set (Option ExcursionMarkV2)) := by
    have e : ({none} : Set (Option ExcursionMarkV2)) =
        (Option.some '' (univ : Set ExcursionMarkV2))ᶜ := by ext a; cases a <;> simp
    rw [e]
    exact (excursionSomeMeasurableEmbeddingV9.measurableSet_image.mpr MeasurableSet.univ).compl
  constructor
  · refine MeasurableSet.inter (mAll _ (fun k => mIff _ _ (mT measurableSet_Ioi) (mZ _ _ hI)))
      (MeasurableSet.inter (mIff _ _ (mJ mNone) (mT (measurableSet_singleton ⊤))) ?_)
    exact mAll _ fun j => mIff _ _ (mJ (excursionSomeMeasurableEmbeddingV9.measurableSet_image.mpr (hD j)))
      (mAny _ fun k => (mZ (v k) _ (hI.inter (hD j))).compl.inter (mZ _ _ (hI.inter (hD j).compl)))
  · intro N l J l' J' h h'
    have cut (x y : WithTop NNReal) (hxy : ∀ k, (v k : WithTop NNReal) < x → (v k : WithTop NNReal) < y) : x ≤ y := by
      by_contra! hy
      have hy' : y ≠ ⊤ := ne_top_of_lt hy
      obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp hy'
      obtain ⟨k,htk,hkx⟩ := hv t x (ht.trans_lt hy)
      exact (not_lt_of_ge (ht ▸ WithTop.coe_le_coe.mpr htk)) (hxy k hkx)
    have el := le_antisymm (cut l l' (fun k h0 => (h'.1 k).mpr ((h.1 k).mp h0)))
      (cut l' l (fun k h0 => (h.1 k).mpr ((h'.1 k).mp h0)))
    refine ⟨el,?_⟩
    have hn : J = none ↔ J' = none := h.2.1.trans (el ▸ h'.2.1.symm)
    have hc (j : Nat) : J ∈ Option.some '' D j ↔ J' ∈ Option.some '' D j :=
      (h.2.2 j).trans (h'.2.2 j).symm
    cases J with
    | none => exact (hn.mp rfl).symm
    | some a =>
      cases J' with
      | none => exact (hn.mpr rfl)
      | some b =>
        apply congrArg Option.some
        exact hSep a b (fun j => by simpa using hc j)
