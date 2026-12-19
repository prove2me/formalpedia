-- Prove2me | solution 1 for ProperEqExtensive.Sec4.pureThrough_anc
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:43:42.168482+00:00
-- url     : https://prove2.me/submissions/a83ced5c-acd4-4ddb-81d4-83be1d043ee1

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq
import Theorems.hex_dd.hex_c5.Thm_ProperEqExtensive_Sec21_seqPoly_bounds

namespace ProperEqExtensive.Sec4

open ProperEqExtensive

theorem pureThrough_anc' (T : TFDP) (b τ : Fin T.m) (h : T.Anc b τ) :
    T.pureThrough τ ⊆ T.pureThrough b := by
  intro s hs
  simp only [TFDP.pureThrough, Finset.mem_filter] at hs ⊢
  obtain ⟨hsP, hsτ⟩ := hs
  have hX : s ∈ T.seqPoly := by
    simp only [TFDP.pure, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hsP
    obtain ⟨c, hc, rfl⟩ := hsP
    exact hc
  have h1 := (Sec21.seqPoly_bounds T s hX).2 b τ h
  have h2 := ((Sec21.seqPoly_bounds T s hX).1 b).2
  exact ⟨hsP, by linarith⟩

end ProperEqExtensive.Sec4

open ProperEqExtensive in
theorem solution (T : TFDP) (b τ : Fin T.m) (h : T.Anc b τ) :
    T.pureThrough τ ⊆ T.pureThrough b :=
  ProperEqExtensive.Sec4.pureThrough_anc' T b τ h
