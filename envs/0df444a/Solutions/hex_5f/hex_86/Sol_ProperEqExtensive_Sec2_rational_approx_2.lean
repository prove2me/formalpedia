-- Prove2me | solution 2 for ProperEqExtensive.Sec2.rational_approx
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:20:06.526974+00:00
-- url     : https://prove2.me/submissions/941e7974-11a1-433e-84b3-858c316afc18

import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq
import Mathlib
open ProperEqExtensive

theorem solution (Γ : EFG) (x : Γ.Profile) (δ : ℝ) (hδ : 0 < δ) :
    ∃ q : ∀ i : Fin Γ.n, Fin (Γ.T i).m → ℚ, Γ.profDist (Γ.ofRat q) x < δ := by
  have hd : DenseRange Γ.ofRat := by
    exact DenseRange.piMap (fun i : Fin Γ.n =>
      DenseRange.piMap (fun _ : Fin (Γ.T i).m =>
        (Rat.denseRange_cast : DenseRange (Rat.cast : ℚ → ℝ))))
  have hc : Continuous (fun y : Γ.Profile => Γ.profDist y x) := by
    unfold EFG.profDist
    fun_prop
  apply hd.exists_mem_open (isOpen_lt hc continuous_const)
  exact ⟨x, by simpa [EFG.profDist] using hδ⟩
