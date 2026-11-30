-- Prove2me | solution 1 for AgnosticTNS.Aux.APX.lemma_A_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:24:00.219969+00:00
-- url     : https://prove2.me/submissions/c36a5e93-4f54-4521-9247-9249fc12b4c1

import Mathlib
import Definitions.hex_97.hex_de.Def_AgnosticTNS_TNSchi
import Definitions.hex_d9.hex_d9.Def_AgnosticTNS_Run_IsValid
import Definitions.hex_2b.hex_c8.Def_AgnosticTNS_Run_Kupto
import Definitions.hex_1a.hex_ba.Def_AgnosticTNS_ptrace
import Definitions.hex_1a.hex_2d.Def_AgnosticTNS_rr
import Theorems.hex_bf.hex_28.Thm_AgnosticTNS_Aux_S4B_lemma_4_6
open Matrix

namespace AgnosticTNS.APXcut

lemma cut_prefix_card (n k : ℕ) :
    (cut (SimpleGraph.pathGraph n) (Finset.univ.filter fun v : Fin n => v.val ≤ k)).card ≤ 1 := by
  classical
  rw [Finset.card_le_one]
  have key : ∀ e ∈ cut (SimpleGraph.pathGraph n) (Finset.univ.filter fun v : Fin n => v.val ≤ k),
      ∃ u v : Fin n, u.val = k ∧ v.val = k + 1 ∧ (e.1 : Sym2 (Fin n)) = s(u, v) := by
    intro e he
    unfold cut at he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨u, hu, v, hv, he⟩ := he
    have hadj : (SimpleGraph.pathGraph n).Adj u v := by
      have := e.2; rw [he] at this; exact this
    rw [SimpleGraph.pathGraph_adj] at hadj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hu hv
    exact ⟨u, v, by omega, by omega, he⟩
  intro a ha b hb
  obtain ⟨u, v, hu, hv, hab⟩ := key a ha
  obtain ⟨u', v', hu', hv', hbb⟩ := key b hb
  apply Subtype.ext
  rw [hab, hbb]
  have e1 : u = u' := Fin.ext (by omega)
  have e2 : v = v' := Fin.ext (by omega)
  rw [e1, e2]

lemma rr_le (n : ℕ) (χ : ℕ) (hχ : 1 ≤ χ) (Ls : LearningSequence n) (κ : ℕ)
    (hS : ∀ i, Ls.S i = Finset.univ.filter fun v : Fin n => v.val ≤ i.val + κ) (i : Fin Ls.L) :
    rr (SimpleGraph.pathGraph n) χ Ls i ≤ χ := by
  unfold rr
  rw [hS i]
  have h := cut_prefix_card n (i.val + κ)
  interval_cases h' : (cut (SimpleGraph.pathGraph n)
      (Finset.univ.filter fun v : Fin n => v.val ≤ i.val + κ)).card
  · simpa using hχ
  · simp

end AgnosticTNS.APXcut

open AgnosticTNS in
theorem solution {n d : ℕ} (hd : 2 ≤ d) (χ : ℕ) (hχ : 1 ≤ χ)
    (ψ : (Fin n → Fin d) → ℂ) (hψ : ψ ∈ TNSchi d (SimpleGraph.pathGraph n) χ)
    (κ : ℕ) (hκ : κ = max 1 (Nat.clog d χ)) (Ls : LearningSequence n)
    (hL : Ls.L = max (n - κ) 1)
    (hS : ∀ i, Ls.S i = Finset.univ.filter fun v : Fin n => v.val ≤ i.val + κ)
    (hF : ∀ i, Ls.F i = Finset.univ.filter fun v : Fin n =>
      if i.val = 0 then v.val ≤ κ else v.val = i.val + κ)
    (hI : ∀ i j, j ∈ Ls.I i ↔ j.val + 1 = i.val)
    (run : Run d n Ls) (hrun : run.IsValid (fun _ => κ) (fun _ => χ))
    (hR : ∀ i, κ < (Mset Ls run.R i).card →
      run.R i = (Mset Ls run.R i).filter fun v => i.val < v.val)
    (i : Fin Ls.L) :
    (ptrace (Mset Ls run.R i)
      (run.Kupto (fun _ => κ) i.val * vecMulVec ψ (star ψ) *
        (run.Kupto (fun _ => κ) i.val)ᴴ)).rank ≤ χ :=
  (AgnosticTNS.Aux.S4B.lemma_4_6 hd _ χ Ls ψ hψ run _ _ hrun i).trans
    (AgnosticTNS.APXcut.rr_le n χ hχ Ls κ hS i)
