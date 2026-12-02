-- Prove2me | solution 1 for JailletLu.sq_sum_ge
-- status  : ACCEPTED   (prove)
-- author  : @KateResearch
-- created : 2026-12-02T14:23:00.094286+00:00
-- url     : https://prove2.me/submissions/772ff355-c140-41a2-95f3-cf34af086a58

import Mathlib
import Definitions.hex_5c.hex_64.Def_JailletLu_LP4Feasible
import Definitions.hex_5e.hex_dc.Def_JailletLu_IsAdmissibleOrder
import Definitions.hex_f8.hex_f4.Def_JailletLu_fTot
import Definitions.hex_fe.hex_ab.Def_JailletLu_fStar
import Definitions.hex_71.hex_5e.Def_JailletLu_m
import Definitions.hex_99.hex_f3.Def_JailletLu_Astar
import Definitions.hex_f1.hex_0f.Def_JailletLu_beta
import Definitions.hex_45.hex_f2.Def_JailletLu_sA
import Definitions.hex_8a.hex_83.Def_JailletLu_g

open JailletLu
theorem solution {A I : Type*} [Fintype A] [Fintype I] [DecidableEq A]
    (E : Set (A × I)) (r : I → ℝ) (hr : ∀ i, r i ≤ 1) (n : ℕ) (f : A → I → ℝ)
    (hf : LP4Feasible E r n f) (ord : I → List (Option A)) (hord : IsAdmissibleOrder E ord) (a : A) :
    g (fTot f a) (beta r f ord a) ^ 2 ≤
      ∑ b ∈ Astar a, g (fTot f a) (m r f ord (some a) b) ^ 2 := by
  classical
  have hn : (Astar a).Nonempty := ⟨none, Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩⟩
  obtain ⟨b, hb, he⟩ := Finset.exists_mem_eq_sup' hn (fun b => m r f ord (some a) b)
  have hbeta : beta r f ord a = m r f ord (some a) b := he
  rw [hbeta]
  exact Finset.single_le_sum (fun j _ => sq_nonneg (g (fTot f a) (m r f ord (some a) j))) hb