-- Prove2me | solution 1 for MultidimBFM.theorem_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:58:20.685509+00:00
-- url     : https://prove2.me/submissions/fb277b85-4d6c-47eb-8c93-7648e2a4bb43

import Definitions.hex_cb.hex_6a.Def_MultidimBFM_Mechanism

open MultidimBFM Finset
private def own : Fin 2 → Fin 1 := fun _ => 0
private noncomputable def bundle (x y : ℝ) (S : Finset (Fin 2)) : ℝ :=
  (if 0 ∈ S then x else 0) + (if 1 ∈ S then y else 0)
private theorem addB (x y : ℝ) : IsAdditive (bundle x y) := by
  refine ⟨fun e => (if e = 0 then x else 0) + (if e = 1 then y else 0), ?_⟩
  intro S
  simp [bundle, sum_add_distrib]
private theorem cls (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    InClass (additiveCostClass own) (fun _ => bundle x y) := by
  intro i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  refine ⟨fun e => (if e = 0 then x else 0) + (if e = 1 then y else 0), ?_, ?_⟩
  · intro e
    positivity
  · intro S
    simp [bundle, G, own, sum_add_distrib]
private theorem lower (v : Finset (Fin 2) → ℝ) (c : Profile 2 1) (S : Finset (Fin 2))
    (h : c 0 S ≤ 1) : v S ≤ optAlg own v 1 c := by
  have hs : S ∈ univ.filter (fun T => totalCost own c T ≤ 1) := by
    simpa [totalCost,G,own,Fin.sum_univ_one] using h
  unfold optAlg fmax
  rw [dif_pos ⟨S, hs⟩]
  exact le_sup' _ hs

theorem solution :
    ∀ α : ℝ, 1 ≤ α → ∃ (n k : ℕ) (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ),
      IsValuation v ∧ IsAdditive v ∧ ∃ B : ℝ, 0 < B ∧
        ∀ M : DetMech n k, M.IsBF owner (additiveCostClass owner) B →
          ∃ c, InClass (additiveCostClass owner) c ∧ 0 < optAlg owner v B c ∧
            v (M.alloc c) ≤ optAlg owner v B c / α := by
  classical
  intro α ha
  let v := bundle α 1
  refine ⟨2,1,own,v,⟨by simp [v,bundle], ?_⟩,addB _ _,1,by norm_num,?_⟩
  · intro S
    dsimp [v,bundle]
    split_ifs <;> linarith
  intro M hM
  let a : Profile 2 1 := fun _ => bundle 1 0
  let b : Profile 2 1 := fun _ => bundle 2 1
  have ca : InClass (additiveCostClass own) a := cls _ _ (by norm_num) (by norm_num)
  have cb : InClass (additiveCostClass own) b := cls _ _ (by norm_num) (by norm_num)
  have A := lower v a {0} (by norm_num [a,bundle])
  have D := lower v b {1} (by norm_num [b,bundle])
  simp [v,bundle] at A D
  have budget (c) (hc : InClass (additiveCostClass own) c) : M.pay c 0 ≤ 1 := by
    simpa [Fin.sum_univ_one] using hM.2.2.2 c hc
  have ir := hM.2.1 b cb 0
  simp [DetMech.utility,b,G,own,bundle] at ir
  have hb := budget b cb
  have h0 : 0 ∉ M.alloc b := by
    intro hh
    simp [b,hh] at ir
    split_ifs at ir <;> linarith
  by_cases h1 : 1 ∈ M.alloc b
  · have ht := hM.1 a ca 0 (b 0) (cb 0)
    have upd : Function.update a 0 (b 0) = b := by
      funext i
      fin_cases i
      simp
    rw [upd] at ht
    simp [DetMech.utility,a,G,own,bundle,h0] at ht
    simp [b,h0,h1] at ir
    have ba := budget a ca
    have no : 0 ∉ M.alloc a := by
      intro hh
      simp [a,hh] at ht
      linarith
    refine ⟨a,ca,by linarith, (le_div_iff₀ (by linarith : 0 < α)).2 ?_⟩
    simp [v,bundle,no]
    split_ifs <;> linarith
  · refine ⟨b,cb,by linarith,?_⟩
    simp [v,bundle,h0,h1]
    positivity
