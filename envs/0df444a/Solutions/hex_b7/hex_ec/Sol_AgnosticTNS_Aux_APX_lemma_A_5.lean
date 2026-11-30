-- Prove2me | solution 1 for AgnosticTNS.Aux.APX.lemma_A_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:47:33.211998+00:00
-- url     : https://prove2.me/submissions/83ed18e9-e4ac-4aeb-b93c-9c6b76e352e0

import Mathlib
import Definitions.hex_97.hex_de.Def_AgnosticTNS_TNSchi
import Definitions.hex_d9.hex_d9.Def_AgnosticTNS_Run_IsValid
import Definitions.hex_2b.hex_c8.Def_AgnosticTNS_Run_Kupto
import Definitions.hex_1a.hex_ba.Def_AgnosticTNS_ptrace
import Definitions.hex_1a.hex_2d.Def_AgnosticTNS_rr
import Theorems.hex_bf.hex_28.Thm_AgnosticTNS_Aux_S4B_lemma_4_6
open Matrix

namespace AgnosticTNS.APXttn

lemma cut_subtree_card {n : ℕ} (T : SimpleGraph (Fin n)) (hT : T.IsTree) (r u : Fin n)
    (S : Finset (Fin n)) (hS : ∀ v, v ∈ S ↔ ∀ w : T.Walk v r, u ∈ w.support) :
    (cut T S).card ≤ 1 := by
  classical
  rw [Finset.card_le_one]
  have key : ∀ e ∈ cut T S, ∃ y : Fin n, T.Adj u y ∧ (∃ w : T.Walk y r, u ∉ w.support) ∧
      (e.1 : Sym2 (Fin n)) = s(u, y) := by
    intro e he
    unfold cut at he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨x, hx, y, hy, he⟩ := he
    have hadj : T.Adj x y := by
      have := e.2; rw [he] at this; exact this
    rw [hS] at hx hy
    push Not at hy
    obtain ⟨w, hw⟩ := hy
    have hux : u = x := by
      have := hx (SimpleGraph.Walk.cons hadj w)
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at this
      rcases this with h | h
      · exact h
      · exact absurd h hw
    subst hux
    exact ⟨y, hadj, ⟨w, hw⟩, he⟩
  intro a ha b hb
  obtain ⟨y, hy, ⟨w, hw⟩, hab⟩ := key a ha
  obtain ⟨y', hy', ⟨w', hw'⟩, hbb⟩ := key b hb
  apply Subtype.ext
  rw [hab, hbb]
  have hp : (SimpleGraph.Walk.cons hy (w.toPath : T.Walk y r)).IsPath :=
    (w.toPath.2).cons (fun h => hw (w.support_toPath_subset_support h))
  have hp' : (SimpleGraph.Walk.cons hy' (w'.toPath : T.Walk y' r)).IsPath :=
    (w'.toPath.2).cons (fun h => hw' (w'.support_toPath_subset_support h))
  obtain ⟨q, -, hq⟩ := hT.existsUnique_path u r
  have e := (hq _ hp).trans (hq _ hp').symm
  have : y = y' := by
    have := congrArg (fun z : T.Walk u r => z.getVert 1) e
    simpa using this
  rw [this]

lemma rr_le_subtree {n : ℕ} (T : SimpleGraph (Fin n)) (hT : T.IsTree) (r : Fin n) (χ : ℕ)
    (hχ : 1 ≤ χ) (Ls : LearningSequence n) (σ : Fin Ls.L ≃ Fin n)
    (hS : ∀ i v, v ∈ Ls.S i ↔ ∀ w : T.Walk v r, σ i ∈ w.support) (i : Fin Ls.L) :
    rr T χ Ls i ≤ χ := by
  unfold rr
  have h := cut_subtree_card T hT r (σ i) (Ls.S i) (hS i)
  interval_cases h' : (cut T (Ls.S i)).card
  · simpa using hχ
  · simp

end AgnosticTNS.APXttn

open AgnosticTNS in
theorem solution {n d : ℕ} (hd : 2 ≤ d) (χ : ℕ) (hχ : 1 ≤ χ) (T : SimpleGraph (Fin n)) (hT : T.IsTree)
    (r : Fin n) (ψ : (Fin n → Fin d) → ℂ) (hψ : ψ ∈ TNSchi d T χ)
    (κ : ℕ) (hκ : κ = max 1 (Nat.clog d χ)) (Ls : LearningSequence n) (σ : Fin Ls.L ≃ Fin n)
    (hF : ∀ i, Ls.F i = {σ i})
    (hS : ∀ i v, v ∈ Ls.S i ↔ ∀ w : T.Walk v r, σ i ∈ w.support)
    (hI : ∀ i j, j ∈ Ls.I i ↔ T.Adj (σ i) (σ j) ∧ ∀ w : T.Walk (σ j) r, σ i ∈ w.support)
    (run : Run d n Ls) (hrun : run.IsValid (fun _ => κ) (fun _ => χ))
    (hR : ∀ i, κ < (Mset Ls run.R i).card → σ i ∈ run.R i) (i : Fin Ls.L) :
    (ptrace (Mset Ls run.R i)
      (run.Kupto (fun _ => κ) i.val * vecMulVec ψ (star ψ) *
        (run.Kupto (fun _ => κ) i.val)ᴴ)).rank ≤ χ :=
  (AgnosticTNS.Aux.S4B.lemma_4_6 hd T χ Ls ψ hψ run _ _ hrun i).trans
    (AgnosticTNS.APXttn.rr_le_subtree T hT r χ hχ Ls σ hS i)
