-- Prove2me | solution 1 for PvsNP.LowImageFunctions.card_functions_of_small_image
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T14:03:09.064712+00:00
-- url     : https://prove2.me/submissions/e95a028d-14e9-4640-9625-6004383e91e6

import Mathlib

set_option autoImplicit false

namespace LowImageFunctionProof

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]

private def Covered (positions : Finset I) (f : I → A) : Prop :=
  ∀ i, ∃ j ∈ positions, f j = f i

omit [Fintype A] in
private theorem cover_of_small_image (f : I → A) (k : ℕ)
    (small : ((Finset.univ : Finset I).image f).card ≤ k)
    (room : k ≤ Fintype.card I) :
    ∃ S ∈ (Finset.univ : Finset I).powersetCard k, Covered S f := by
  classical
  let values := (Finset.univ : Finset I).image f
  have preimage (a : values) : ∃ i, f i = a.val := by
    obtain ⟨i,_,value⟩ := Finset.mem_image.mp a.prop
    exact ⟨i,value⟩
  let chosen (a : values) : I := (preimage a).choose
  have hits (a : values) : f (chosen a) = a.val := (preimage a).choose_spec
  have injective : Function.Injective chosen := by
    intro a b equal
    exact Subtype.ext ((hits a).symm.trans ((congrArg f equal).trans (hits b)))
  let inside := (Finset.univ : Finset values).image chosen
  have length : inside.card ≤ k := by
    simpa only [inside,Finset.card_image_of_injective _ injective,Finset.card_univ,
      Fintype.card_coe,values] using small
  obtain ⟨S,contains,subset,size⟩ :=
    Finset.exists_subsuperset_card_eq (Finset.subset_univ inside) length (by simpa using room)
  refine ⟨S,Finset.mem_powersetCard.mpr ⟨subset,size⟩,?_⟩
  intro i
  let label : values := ⟨f i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  exact ⟨chosen label,contains (Finset.mem_image.mpr ⟨label,Finset.mem_univ _,rfl⟩),hits label⟩

omit [DecidableEq A] in
private theorem covered_count (positions : Finset I) :
    Nat.card {f : I → A // Covered positions f} ≤
      (Fintype.card A)^positions.card * positions.card^(Fintype.card I-positions.card) := by
  classical
  have index (f : {f : I → A // Covered positions f}) (i : ↥positionsᶜ) :
      ∃ j : positions, f.val j.val = f.val i.val := by
    obtain ⟨j,mem,eq⟩ := f.prop i.val
    exact ⟨⟨j,mem⟩,eq⟩
  let code (f : {f : I → A // Covered positions f}) :
      (positions → A) × (↥positionsᶜ → positions) :=
    (fun i => f.val i.val,fun i => (index f i).choose)
  have injective : Function.Injective code := by
    intro f g eq
    apply Subtype.ext
    funext i
    by_cases mem : i ∈ positions
    · exact congrFun (congrArg Prod.fst eq) ⟨i,mem⟩
    · let t : ↥positionsᶜ := ⟨i,Finset.mem_compl.mpr mem⟩
      have j : (index f t).choose = (index g t).choose := congrFun (congrArg Prod.snd eq) t
      have values := congrFun (congrArg Prod.fst eq) ((index f t).choose)
      change f.val (index f t).choose.val = g.val (index f t).choose.val at values
      calc
        f.val i = f.val (index f t).choose.val := (index f t).choose_spec.symm
        _ = g.val (index f t).choose.val := values
        _ = g.val (index g t).choose.val := congrArg (fun u : positions => g.val u.val) j
        _ = g.val i := (index g t).choose_spec
  calc
    _ ≤ Nat.card ((positions → A) × (↥positionsᶜ → positions)) :=
      Nat.card_le_card_of_injective code injective
    _ = _ := by
      rw [Nat.card_eq_fintype_card]
      simp

/-- A word using at most k different letters has a k-position certificate
for all its letters. The remaining positions can refer to that certificate.
The bound counts words even when the certificate is chosen for each word. -/
theorem card_functions_of_small_image (k : ℕ) (room : k ≤ Fintype.card I) :
    Nat.card {f : I → A // ((Finset.univ : Finset I).image f).card ≤ k} ≤
      (Fintype.card I).choose k * ((Fintype.card A)^k * k^(Fintype.card I-k)) := by
  classical
  let Sets := (Finset.univ : Finset I).powersetCard k
  let Small := {f : I → A // ((Finset.univ : Finset I).image f).card ≤ k}
  have find (f : Small) : ∃ S : Sets, Covered S.val f.val := by
    obtain ⟨S,mem,covered⟩ := cover_of_small_image f.val k f.prop room
    exact ⟨⟨S,mem⟩,covered⟩
  let encode (f : Small) : (Σ S : Sets, {g : I → A // Covered S.val g}) :=
    ⟨(find f).choose,⟨f.val,(find f).choose_spec⟩⟩
  have injective : Function.Injective encode := fun a b eq =>
    Subtype.ext (congrArg (fun p : Σ S : Sets, {g : I → A // Covered S.val g} => p.2.val) eq)
  have bound := Nat.card_le_card_of_injective encode injective
  have each (S : Sets) :
      Nat.card {g : I → A // Covered S.val g} ≤
        (Fintype.card A)^k * k^(Fintype.card I-k) := by
    have size := (Finset.mem_powersetCard.mp S.prop).2
    simpa only [size] using covered_count (A := A) S.val
  have size : Fintype.card Sets = (Fintype.card I).choose k := by
    simp [Sets]
  have sumBound :
      Nat.card (Σ S : Sets, {g : I → A // Covered S.val g}) ≤
        (Fintype.card I).choose k * ((Fintype.card A)^k * k^(Fintype.card I-k)) := by
    rw [Nat.card_eq_fintype_card,Fintype.card_sigma]
    calc
      _ ≤ ∑ _S : Sets, (Fintype.card A)^k * k^(Fintype.card I-k) :=
        Finset.sum_le_sum (fun S _ => by simpa only [Nat.card_eq_fintype_card] using each S)
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,size]
  exact bound.trans sumBound

end LowImageFunctionProof

theorem solution
    {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]
    (k : ℕ) (room : k ≤ Fintype.card I) :
    Nat.card {f : I → A // ((Finset.univ : Finset I).image f).card ≤ k} ≤
      (Fintype.card I).choose k * ((Fintype.card A)^k * k^(Fintype.card I-k)) :=
  LowImageFunctionProof.card_functions_of_small_image k room
