-- Prove2me | solution 1 for SP4Compression.homotopyGroup_pi_changeBase_equiv_ge2
-- status  : ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-13T07:58:10.078948+00:00
-- url     : https://prove2.me/submissions/844c6f83-56c6-479f-a4b5-3db1e9e0c5bf

import Mathlib.Topology.Homotopy.HomotopyGroup
import Theorems.hex_8a.hex_72.Thm_SP4Compression_genLoop_changeBase_pair_ge2

set_option autoImplicit false

universe v

-- The quotient construction is a genuine proof; only the collar pair itself is
-- transplanted.  This replaces the bare Open node
-- homotopyGroup_pi_changeBase_equiv_ge2 by a single atomic geometric gap.
theorem solution (Y : Type v) [TopologicalSpace Y]
    (y y' : Y) (p : Path y y') (k : ℕ) :
    Nonempty (HomotopyGroup.Pi (k+2) Y y ≃ HomotopyGroup.Pi (k+2) Y y') := by
  rcases SP4Compression.genLoop_changeBase_pair_ge2 Y y y' p k with
    ⟨F, G, hF, hG, hFG, hGF⟩
  let f : HomotopyGroup.Pi (k+2) Y y → HomotopyGroup.Pi (k+2) Y y' :=
    Quotient.lift (fun g => (Quotient.mk' (F g) : HomotopyGroup.Pi (k+2) Y y')) (by
      intro g₁ g₂ hg
      exact Quotient.sound ((hF g₁ g₂).mp hg))
  let ginv : HomotopyGroup.Pi (k+2) Y y' → HomotopyGroup.Pi (k+2) Y y :=
    Quotient.lift (fun g => (Quotient.mk' (G g) : HomotopyGroup.Pi (k+2) Y y)) (by
      intro g₁ g₂ hg
      exact Quotient.sound ((hG g₁ g₂).mp hg))
  refine ⟨{ toFun := f, invFun := ginv, left_inv := ?_, right_inv := ?_ }⟩
  · intro q
    refine Quotient.inductionOn q ?_
    intro g
    change (Quotient.mk' (G (F g)) : HomotopyGroup.Pi (k+2) Y y) = Quotient.mk' g
    exact Quotient.sound (Classical.choice (hFG g))
  · intro q
    refine Quotient.inductionOn q ?_
    intro g
    change (Quotient.mk' (F (G g)) : HomotopyGroup.Pi (k+2) Y y') = Quotient.mk' g
    exact Quotient.sound (Classical.choice (hGF g))
