-- Prove2me | solution 1 for BorgersOpenQuestion.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:35:34.122229+00:00
-- url     : https://prove2.me/submissions/4348a450-19b9-47d2-8412-a186008e7535

import Theorems.hex_48.hex_28.Thm_BorgersOpenQuestion_claim_ud_inf_largest
import Mathlib
import Definitions.hex_1f.hex_38.Def_ProcNetStab_IsWeakOrder
import Definitions.hex_31.hex_87.Def_BorgersOpenQuestion_Model
import Definitions.hex_3e.hex_50.Def_BorgersOpenQuestion_Dominance
import Definitions.hex_be.hex_16.Def_BorgersOpenQuestion_Implementation

universe u
open BorgersOpenQuestion

private lemma euPure {Z : Type*} [Fintype Z] [DecidableEq Z] (v : Z → ℝ) (z : Z) :
    expectedUtility v (dirac z) = v z := by
  classical
  simp [expectedUtility, dirac, Pi.single_apply, ite_mul]

theorem solution {I Z : Type*} [Fintype I] [DecidableEq I] [Fintype Z] [DecidableEq Z]
    (hI : 2 ≤ Fintype.card I) (hZ2 : Fintype.card Z = 2)
    (Θ : Set (I → Z → Z → Prop)) (Ω : Set (I → Z → ℝ)) (f : (I → Z → Z → Prop) → Z)
    (hprob : IsCardinalProblem Θ Ω) (hsurj : Set.SurjOn f Θ Set.univ)
    {S : I → Type u} (hS : ∀ i, Finite (S i)) (g : ((i : I) → S i) → Lottery Z)
    (himpl : UDInfImplements Θ Ω f g) (i : I) (hi : ¬ IsDictator Θ f i) :
    (⋂ z : Z, Sz g i z).Nonempty := by
  classical
  unfold IsDictator at hi
  push_neg at hi
  obtain ⟨θ,hθ,w,hw,hnot⟩ := hi
  let z := f θ
  have hwz : w ≠ z := hw
  have two (x : Z) : x = z ∨ x = w := by
    obtain ⟨y,hy,uniq⟩ := (Nat.card_eq_two_iff' z).mp (Nat.card_eq_fintype_card.trans hZ2)
    by_cases hx : x = z
    · exact Or.inl hx
    · exact Or.inr ((uniq x hx).trans (uniq w hwz).symm)
  obtain ⟨v,hv⟩ := hprob.2.2 θ hθ
  have lew : v i z ≤ v i w := le_of_not_gt fun h =>
    hnot ⟨(hv.2 _ _ _).mpr h.le, fun h' => h.not_ge ((hv.2 _ _ _).mp h')⟩
  let T := fun j => ⋂ k : ℕ, udk g v (k+1) j
  have nd := (claim_ud_inf_largest hI (le_of_eq hZ2.symm) hS g v).1
  have img := himpl θ hθ v hv
  obtain ⟨s,hs,hsz⟩ : dirac z ∈ g '' UDInf g v := by rw [img]; rfl
  obtain ⟨φ,hφ,hfw⟩ := hsurj (Set.mem_univ w)
  obtain ⟨u,hu⟩ := hprob.2.2 φ hφ
  obtain ⟨t,_,htw⟩ : dirac w ∈ g '' UDInf g u := by rw [himpl φ hφ u hu,hfw]; rfl
  have tin : t i ∈ Sz g i w := ⟨t, by simpa using htw⟩
  suffices Hz : t i ∈ Sz g i z by
    refine ⟨t i, Set.mem_iInter.mpr fun x => ?_⟩
    rcases two x with rfl | rfl <;> assumption
  have upd (r : ∀ j, S j) (hr : ∀ j, j ≠ i → r j ∈ T j) (a : S i) (ha : a ∈ T i) :
      g (Function.update r i a) = dirac z := by
    have H : Function.update r i a ∈ UDInf g v := by
      intro j _
      change Function.update r i a j ∈ T j
      by_cases h : j = i
      · subst j; simpa using ha
      · simpa [Function.update_of_ne h] using hr j h
    have H' := Set.mem_image_of_mem g H
    rwa [img] at H'
  rcases lew.eq_or_lt with tie | strict
  · have flat (x : Z) : v i x = v i z := by rcases two x with rfl | rfl <;> simp [tie]
    have ev (y : Lottery Z) : expectedUtility (v i) y = v i z := by
      simp only [expectedUtility, flat, ← Finset.sum_mul]
      change (∑ x, y.val x) * _ = _
      rw [y.property.2,one_mul]
    have keep (k : ℕ) : t i ∈ udk g v k i := by
      induction k with
      | zero => trivial
      | succ k ih =>
        refine ⟨ih, ?_⟩
        rintro ⟨b,hb⟩
        have sub (j : I) : s j ∈ udk g v k j := by
          cases k with
          | zero => trivial
          | succ l => exact Set.mem_iInter.mp (hs j trivial) l
        have H := hb s fun j _ => sub j
        simpa only [ev, lt_self_iff_false] using H
    exact ⟨s,upd s (fun j _ => hs j trivial) _ (Set.mem_iInter.mpr fun k => keep (k+1))⟩
  · have H := nd i (s i) (hs i trivial)
    unfold StrictlyDominatedOn at H
    push_neg at H
    obtain ⟨r,hr,hvle⟩ := H (t i)
    rw [upd r hr _ (hs i trivial), euPure] at hvle
    let y := g (Function.update r i (t i))
    have sumtwo (v' : Z → ℝ) : ∑ x, v' x = v' z + v' w := by
      have U : (Finset.univ : Finset Z) = {z,w} := by ext x; simp [two x]
      rw [U, Finset.sum_insert (by simpa using hwz.symm), Finset.sum_singleton]
    have mass := sumtwo y.val
    rw [y.property.2] at mass
    change expectedUtility (v i) y ≤ v i z at hvle
    rw [expectedUtility,sumtwo] at hvle
    change y.val z * v i z + y.val w * v i w ≤ v i z at hvle
    have zero : y.val w = 0 := by
      have H : y.val w * (v i w - v i z) ≤ 0 := by nlinarith [congrArg (· * v i z) mass]
      exact le_antisymm (nonpos_of_mul_nonpos_left H (sub_pos.mpr strict)) (y.property.1 w)
    refine ⟨r, Subtype.ext (funext fun x => ?_)⟩
    change y.val x = (Pi.single (M := fun _ : Z => ℝ) z 1) x
    rcases two x with rfl | rfl
    · simp; linarith
    · simpa [Pi.single_apply,hwz,hwz.symm] using zero
