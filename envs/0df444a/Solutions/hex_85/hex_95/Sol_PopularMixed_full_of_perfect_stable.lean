-- Prove2me | solution 1 for PopularMixed.full_of_perfect_stable
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-03T05:25:25.804189+00:00
-- url     : https://prove2.me/submissions/2640cbc5-139d-4a59-9a6a-8e36ef798741

import Mathlib
import Definitions.hex_27.hex_b5.Def_PopularMixed_Model
import Definitions.hex_d4.hex_09.Def_PopularMixed_Fractional

open PopularMixed

private theorem stableEquiv {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : Instance A B) (S : Finset (A × B)) (hm : G.IsMatching S) (hf : IsPerfect S) :
    ∃ e : A ≃ B, ∀ a b, (a,b) ∈ S ↔ e a = b := by
  classical
  choose f hf' using hf.1
  choose g hg' using hf.2
  let e : A ≃ B := ⟨f,g, fun a => congrArg Prod.fst (hm.2.2 _ (hg' _) _ (hf' a) rfl),
    fun b => congrArg Prod.snd (hm.2.1 _ (hf' _) _ (hg' b) rfl)⟩
  exact ⟨e,fun a b => ⟨fun h => congrArg Prod.snd (hm.2.1 _ (hf' a) _ h rfl), fun h => h ▸ hf' a⟩⟩

private def sg (i j : ℕ) : ℝ := if i < j then 1 else if j < i then -1 else 0

private theorem signed {I : Type*} [Fintype I] (z : I → ℝ) (r : I → ℕ) (k : ℕ) (ok : I → Prop)
    [DecidablePred ok] (off : ∀ j, ¬ok j → z j = 0) :
    (∑ j ∈ Finset.univ.filter (fun j => ok j ∧ r j < k), z j) -
    (∑ j ∈ Finset.univ.filter (fun j => ok j ∧ k < r j), z j) = ∑ j, z j * sg (r j) k := by
  simp_rw [Finset.sum_filter]; rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro j _
  by_cases hj : ok j
  · rcases lt_trichotomy (r j) k with h|h|h
    · simp [sg,hj,h,h.not_gt]
    · simp [sg,hj,h]
    · simp [sg,hj,h,h.not_gt]
  · simp [hj,off j hj]

private theorem fullCore {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : Instance A B) (hG : G.HasPerfectStableMatching) (x : A → B → ℝ) (hx : G.InMG x)
    (votes : ∀ (S : Finset (A × B)) (e : A ≃ B), G.IsStable S → (∀ a b, (a,b) ∈ S ↔ e a = b) →
      0 ≤ (∑ a, G.voteA x a (some (e a))) + ∑ b, G.voteB x b (some (e.symm b))) :
    (∀ a, ∑ b, x a b = 1) ∧ ∀ b, ∑ a, x a b = 1 := by
  classical
  obtain ⟨S,hs,hf⟩ := hG
  obtain ⟨e,hem⟩ := stableEquiv G S hs.1 hf
  let ra a b := sg (G.rankA a b) (G.rankA a (e a))
  let rb a b := sg (G.rankB b a) (G.rankB b (e.symm b))
  have row a : G.voteA x a (some (e a)) = (∑ b, x a b * ra a b) - lrA x a := by
    exact congrArg (· - lrA x a) (signed (x a) (G.rankA a) (G.rankA a (e a)) (fun b : B => (a,b) ∈ G.E) (hx.2.1 a))
  have col b : G.voteB x b (some (e.symm b)) = (∑ a, x a b * rb a b) - lrB x b := by
    exact congrArg (· - lrB x b) (signed (fun i => x i b) (G.rankB b) (G.rankB b (e.symm b)) (fun i : A => (i,b) ∈ G.E) (fun i => hx.2.1 i b))
  have noPair (a : A) (b : B) : x a b * ra a b + x a b * rb a b ≤ 0 := by
    by_cases hab : (a,b) ∈ G.E
    · have ha := hs.1.1 ((hem a (e a)).mpr rfl)
      have hb := hs.1.1 ((hem (e.symm b) b).mpr (e.apply_symm_apply b))
      by_cases he : e a = b
      · have hi : e.symm b = a := by simp [← he]
        simp [ra,rb,sg,he,hi]
      have hneA : G.rankA a b ≠ G.rankA a (e a) := fun h => he (G.rankA_inj a _ _ hab ha h).symm
      have hneB : G.rankB b a ≠ G.rankB b (e.symm b) := by
        intro h; have eq := G.rankB_inj b _ _ hab hb h
        exact he (by simp [eq])
      have noBoth : ¬ (G.rankA a b < G.rankA a (e a) ∧ G.rankB b a < G.rankB b (e.symm b)) := by
        rintro ⟨h1,h2⟩; apply hs.2 a b
        refine ⟨hab, fun j hj => ?_, fun i hi => ?_⟩
        · simpa [← (hem _ _).mp hj] using h1
        · have h := e.symm_apply_eq.mpr ((hem _ _).mp hi).symm
          simpa only [← h] using h2
      dsimp [ra,rb,sg]; split_ifs <;> first | omega | linarith [hx.1 a b]
    · simp [hx.2.1 a b hab]
  have hv := votes S e hs hem
  simp_rw [row,col,Finset.sum_sub_distrib] at hv
  rw [Finset.sum_comm (f := fun b a => x a b * rb a b)] at hv
  have hneg : (∑ a, ∑ b, x a b * ra a b) + (∑ a, ∑ b, x a b * rb a b) ≤ 0 := by
    rw [← Finset.sum_add_distrib]; apply Finset.sum_nonpos; intro a _
    rw [← Finset.sum_add_distrib]; exact Finset.sum_nonpos (fun b _ => noPair a b)
  have hla (a : A) : 0 ≤ lrA x a := sub_nonneg.mpr (hx.2.2.1 a)
  have hlb (b : B) : 0 ≤ lrB x b := sub_nonneg.mpr (hx.2.2.2 b)
  have za := Finset.sum_nonneg (s := Finset.univ) (fun a _ => hla a)
  have zb := Finset.sum_nonneg (s := Finset.univ) (fun b _ => hlb b)
  constructor
  · intro a
    have h := Finset.single_le_sum (s := Finset.univ) (f := lrA x) (fun i _ => hla i) (Finset.mem_univ a)
    have : lrA x a = 0 := by linarith only [h,hla a,zb,hneg,hv]
    exact (sub_eq_zero.mp this).symm
  · intro b
    have h := Finset.single_le_sum (s := Finset.univ) (f := lrB x) (fun j _ => hlb j) (Finset.mem_univ b)
    have : lrB x b = 0 := by linarith only [h,hlb b,za,hneg,hv]
    exact (sub_eq_zero.mp this).symm

theorem solution {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (G : Instance A B)
    (hG : G.HasPerfectStableMatching) (x : A → B → ℝ) (hx : G.InPG x) :
    (∀ a, ∑ b, x a b = 1) ∧ ∀ b, ∑ a, x a b = 1 := by
  classical
  apply fullCore G hG x hx.1
  intro S e hs hem
  have h := hx.2 S hs.1
  have row a : G.voteAM x a S = G.voteA x a (some (e a)) := by
    have nh : ¬∀ j, (a,j) ∉ S := fun hh => hh _ ((hem _ _).mpr rfl)
    simp [Instance.voteAM, nh, hem, Finset.sum_filter]
  have hem' a b : (a,b) ∈ S ↔ e.symm b = a := (hem a b).trans (by rw [e.symm_apply_eq]; exact eq_comm)
  have col b : G.voteBM x b S = G.voteB x b (some (e.symm b)) := by
    have nh : ¬∀ i, (i,b) ∉ S := fun hh => hh _ ((hem' _ _).mpr rfl)
    simp [Instance.voteBM, nh, hem', Finset.sum_filter]
  simpa only [Instance.deltaFrac,row,col] using h
