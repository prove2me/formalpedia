-- Prove2me | solution 1 for RGC.two_lift_charpoly
-- status  : ACCEPTED   (disprove)
-- author  : @Max Petersen
-- created : 2026-12-10T21:55:17.118867+00:00
-- url     : https://prove2.me/submissions/4219d646-589b-4307-a2ac-fd8778c22633

import Definitions.hex_46.hex_22.Def_RGC_Graphs
import Definitions.hex_c6.hex_30.Def_RGC_Signings
import Definitions.hex_d0.hex_a9.Def_RGC_Lifts
open scoped Classical Matrix

noncomputable def fibreSwap16 : Equiv.Perm (Fin 2 × Bool) :=
  Equiv.prodCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.swap false true)

theorem solution :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α)
        (s : Sym2 α → ℤ),
      (RGC.twoLiftAdjMatrix G s).charpoly =
        (G.adjMatrix ℤ).charpoly * (RGC.signedAdjMatrix G s).charpoly := by
  classical
  intro h
  have hc := congrArg (fun p : Polynomial ℤ => p.eval 0)
    (h (Fin 2) (⊤ : SimpleGraph (Fin 2)) (fun _ => 2))
  simp only [Polynomial.eval_mul, Matrix.eval_charpoly] at hc
  have det0 : ∀ {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℤ),
      (Matrix.scalar n (0 : ℤ) - M).det = (-1 : ℤ) ^ (Fintype.card n) * M.det := by
    intro n _ _ M
    have hh : Matrix.scalar n (0 : ℤ) - M = -M := by ext i j; simp
    rw [hh, Matrix.det_neg]
  rw [det0, det0, det0] at hc
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at hc
  have hsigned : (RGC.signedAdjMatrix (⊤ : SimpleGraph (Fin 2)) (fun _ => 2)).det = -4 := by
    norm_num [RGC.signedAdjMatrix, Matrix.det_fin_two]
  have hadj : ((⊤ : SimpleGraph (Fin 2)).adjMatrix ℤ).det = -1 := by
    norm_num [SimpleGraph.adjMatrix_apply, Matrix.det_fin_two]
  have hlift : (RGC.twoLiftAdjMatrix (⊤ : SimpleGraph (Fin 2)) (fun _ => 2)).det = 1 := by
    have hperm : RGC.twoLiftAdjMatrix (⊤ : SimpleGraph (Fin 2)) (fun _ => 2) =
        fibreSwap16.permMatrix ℤ := by
      ext ⟨a, b⟩ ⟨c, d⟩
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
        simp [RGC.twoLiftAdjMatrix, fibreSwap16, Equiv.Perm.permMatrix, SimpleGraph.top_adj]
    rw [hperm, Matrix.det_permutation]
    decide
  norm_num [hsigned, hlift] at hc
  omega
