-- Prove2me | solution 1 for ssc_ham_supported_cut_rank
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:09.426945+00:00
-- url     : https://prove2.me/submissions/5afb82b7-24d6-4d46-95f7-70b2cf757c51

import Definitions.hex_b9.hex_7c.Def_SscHamCuts
import Theorems.hex_ea.hex_10.Thm_ssc_ham_cut_factorization
import Theorems.hex_a8.hex_e7.Thm_ssc_ham_rooted_cut_count
open Ssc Ssc.HamCuts

theorem solution {V U R C : Type*} [Fintype V] [Fintype U] [Fintype R] [Fintype C]
    (p : U → V) (root : U) (rows : R → EdgeRelation U) (cols : C → EdgeRelation V) :
    (table (p root) (fun i => embedRelation p (rows i)) cols).rank ≤ 2^(Fintype.card U-1) := by
  classical
  let B : Matrix (RootedCut root) (RootedCut (p root)) (ZMod 2) :=
    fun small full => if small=restrictCut p root full then 1 else 0
  have fact : cutIncidence (p root) (fun i=>embedRelation p (rows i))=cutIncidence root rows*B := by
    ext i f
    have same : Respects f.val (embedRelation p (rows i)) ↔ Respects (restrictCut p root f).val (rows i) := by
      constructor
      · intro h x y e; exact h (p x) (p y) ⟨x,y,e,rfl,rfl⟩
      · rintro h _ _ ⟨x,y,e,rfl,rfl⟩; exact h x y e
    change flag (Respects f.val (embedRelation p (rows i)))=∑ small : RootedCut root, flag (Respects small.val (rows i)) * (if small=restrictCut p root f then 1 else 0)
    simp [same,mul_ite]
  rw [ssc_ham_cut_factorization,fact,Matrix.mul_assoc,←ssc_ham_rooted_cut_count root]
  exact (Matrix.rank_mul_le_left _ _).trans (cutIncidence root rows).rank_le_card_width
