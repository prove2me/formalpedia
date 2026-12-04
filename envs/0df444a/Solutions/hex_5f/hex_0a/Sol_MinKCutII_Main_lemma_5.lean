-- Prove2me | solution 1 for MinKCutII.Main.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T16:19:05.64659+00:00
-- url     : https://prove2.me/submissions/1c65c59e-48ac-4282-aa2e-6c258904059e

import Mathlib
import Definitions.hex_1e.hex_14.Def_MinKCutII_Main_KCut
import Definitions.hex_18.hex_a6.Def_MinKCutII_Main_Cuts


open CombOpt.MinCut MinKCutII.Main

namespace MinKCutII.Lemma5Aux

/-- A labelling that depends only on membership in `S` and `T` cuts at most `δ(S) ∪ δ(T)`. -/
theorem partVal_le {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] (G : CapGraph V E)
    (hpos : PosCap G) (S T : Finset V) (h : Bool × Bool → Fin 3) :
    partVal G (fun v => h (decide (v ∈ S), decide (v ∈ T))) ≤ cutVal G S + cutVal G T := by
  classical
  have hsub : partDelta G (fun v => h (decide (v ∈ S), decide (v ∈ T))) ⊆
      G.delta S ∪ G.delta T := by
    intro e he
    simp only [partDelta, Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨a, ha, b, hb, hab⟩ := he
    simp only [CapGraph.delta, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases haS : a ∈ S <;> by_cases hbS : b ∈ S <;> by_cases haT : a ∈ T <;>
      by_cases hbT : b ∈ T <;> simp_all <;> first
        | exact Or.inl ⟨⟨a, ha, haS⟩, ⟨b, hb, hbS⟩⟩
        | exact Or.inl ⟨⟨b, hb, hbS⟩, ⟨a, ha, haS⟩⟩
        | exact Or.inr ⟨⟨a, ha, haT⟩, ⟨b, hb, hbT⟩⟩
        | exact Or.inr ⟨⟨b, hb, hbT⟩, ⟨a, ha, haT⟩⟩
  have hnn : ∀ e ∈ G.delta S ∪ G.delta T, 0 ≤ G.u e := fun e _ => (hpos e).le
  unfold partVal cutVal CapGraph.uSum
  calc ∑ e ∈ partDelta G _, G.u e ≤ ∑ e ∈ G.delta S ∪ G.delta T, G.u e :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e he _ => hnn e he)
    _ ≤ ∑ e ∈ G.delta S ∪ G.delta T, G.u e + ∑ e ∈ G.delta S ∩ G.delta T, G.u e :=
        le_add_of_nonneg_right (Finset.sum_nonneg fun e _ => (hpos e).le)
    _ = _ := Finset.sum_union_inter

end MinKCutII.Lemma5Aux

open MinKCutII.Lemma5Aux in
theorem solution {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] (G : CapGraph V E)
    (hpos : PosCap G) (hconn : IsConnected G) (hn : 3 ≤ Fintype.card V) (L : ℝ)
    (hL : lam G 3 = (L : WithTop ℝ)) (S T : Finset V) (hS : IsCut S) (hT : IsCut T)
    (hSv : cutVal G S < L / 2) (hTv : cutVal G T < L / 2) :
    s(S, Finset.univ \ S) = s(T, Finset.univ \ T) := by
  classical
  set reg : V → Bool × Bool := fun v => (decide (v ∈ S), decide (v ∈ T)) with hreg
  -- three vertices in distinct regions give a 3-cut of value < L
  have three : ∀ x y z : V, reg x ≠ reg y → reg x ≠ reg z → reg y ≠ reg z → False := by
    intro x y z hxy hxz hyz
    let h : Bool × Bool → Fin 3 := fun r => if r = reg x then 0 else if r = reg y then 1 else 2
    have hsurj : Function.Surjective (fun v => h (decide (v ∈ S), decide (v ∈ T))) := by
      intro i
      fin_cases i
      · exact ⟨x, by simp [h, reg]⟩
      · exact ⟨y, by simp [h, reg, Ne.symm hxy]⟩
      · exact ⟨z, by simp [h, reg, Ne.symm hxz, Ne.symm hyz]⟩
    have hle : lam G 3 ≤ ((partVal G (fun v => h (decide (v ∈ S), decide (v ∈ T))) : ℝ) :
        WithTop ℝ) :=
      Finset.inf_le (by simpa using hsurj)
    rw [hL, WithTop.coe_le_coe] at hle
    have := partVal_le G hpos S T h
    linarith
  by_contra hne
  have hST : S ≠ T := fun h => hne (by rw [h])
  have hSTc : S ≠ Finset.univ \ T := fun h => hne (by
    rw [h, Finset.sdiff_sdiff_eq_self (Finset.subset_univ T)]; exact Sym2.eq_swap)
  obtain ⟨x, hx⟩ : ∃ x, ¬ (x ∈ S ↔ x ∈ T) := by
    by_contra hc; push Not at hc; exact hST (Finset.ext hc)
  obtain ⟨y, hy⟩ : ∃ y, (y ∈ S ↔ y ∈ T) := by
    by_contra hc; push Not at hc
    refine hSTc (Finset.ext fun v => ?_)
    have := hc v
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    tauto
  obtain ⟨s1, hs1⟩ := hS.1
  obtain ⟨t1, ht1⟩ := hT.1
  obtain ⟨s2, hs2⟩ : ∃ v, v ∉ S := by
    by_contra hc; push Not at hc; exact hS.2 (Finset.eq_univ_iff_forall.2 hc)
  obtain ⟨t2, ht2⟩ : ∃ v, v ∉ T := by
    by_contra hc; push Not at hc; exact hT.2 (Finset.eq_univ_iff_forall.2 hc)
  by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S
  · -- x ∈ S \ T, y ∈ S ∩ T: s2 ∉ S
    have hxT : x ∉ T := by tauto
    exact three x y s2 (by simp [reg, hxS, hyS, hxT]; tauto) (by simp [reg, hxS, hs2])
      (by simp [reg, hyS, hs2])
  · -- x ∈ S \ T, y outside both: t1 ∈ T
    have hxT : x ∉ T := by tauto
    exact three x y t1 (by simp [reg, hxS, hyS]) (by simp [reg, hxT, ht1])
      (by simp [reg, ht1]; tauto)
  · -- x ∈ T \ S, y ∈ S ∩ T: t2 ∉ T
    have hxT : x ∈ T := by tauto
    exact three x y t2 (by simp [reg, hxS, hyS]) (by simp [reg, hxT, ht2])
      (by simp [reg, ht2]; tauto)
  · -- x ∈ T \ S, y outside both: s1 ∈ S
    have hxT : x ∈ T := by tauto
    exact three x y s1 (by simp [reg, hxS, hyS]; tauto) (by simp [reg, hxS, hs1])
      (by simp [reg, hyS, hs1])
