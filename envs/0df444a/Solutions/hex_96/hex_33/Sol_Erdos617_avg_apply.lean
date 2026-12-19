-- Prove2me | solution 1 for Erdos617.avg_apply
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:44:06.493174+00:00
-- url     : https://prove2.me/submissions/47bff350-4e94-4669-9200-5b0531c159c3

import Mathlib
import Definitions.hex_3d.hex_f3.Def_E617_Pairs
import Theorems.hex_1a.hex_a3.Thm_Erdos617_exists_subset_avg

section
open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

variable {G}

lemma Indep.mono {S T : Finset V} (h : Indep G T) (hST : S ⊆ T) : Indep G S :=
  fun x hx y hy hxy => h x (hST hx) y (hST hy) hxy

lemma Clq.mono {S T : Finset V} (h : Clq G T) (hST : S ⊆ T) : Clq G S :=
  fun x hx y hy hxy => h x (hST hx) y (hST hy) hxy

lemma AlphaLe.mono {W W' : Finset V} {s : ℕ} (h : AlphaLe G W s) (hW : W' ⊆ W) :
    AlphaLe G W' s :=
  fun S hS hI => h S (hS.trans hW) hI

lemma HasK6.mono {W W' : Finset V} (h : HasK6 G W') (hW : W' ⊆ W) : HasK6 G W := by
  obtain ⟨B, hB, hc, hq⟩ := h
  exact ⟨B, hB.trans hW, hc, hq⟩

lemma Adm.mono {W W' : Finset V} (h : Adm G W) (hW : W' ⊆ W) : Adm G W' :=
  fun S hS hc => h S (hS.trans hW) hc

end Erdos617
end

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Erdos617
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem solution {U : Finset V} (q : ℕ) (hq : q ≤ U.card) (bound : ℕ)
    (havg : P G U * (q * (q - 1)) < (bound + 1) * (U.card * (U.card - 1)))
    (L : ∀ S ⊆ U, S.card = q → P G S ≤ bound → HasK6 G S) : HasK6 G U := by
  obtain ⟨S, hSU, hSc, hS⟩ := exists_subset_avg (G := G) U q hq
  refine (L S hSU hSc ?_).mono hSU
  by_contra h
  push Not at h
  have : (bound + 1) * (U.card * (U.card - 1)) ≤ P G S * (U.card * (U.card - 1)) :=
    Nat.mul_le_mul_right _ h
  omega
