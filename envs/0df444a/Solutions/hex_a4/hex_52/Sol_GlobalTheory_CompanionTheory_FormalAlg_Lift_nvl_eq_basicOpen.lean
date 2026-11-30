-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FormalAlg.Lift.nvl_eq_basicOpen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:33:17.181376+00:00
-- url     : https://prove2.me/submissions/e2245620-6df1-4b18-9b16-d96d195497a6

import Mathlib
import Definitions.hex_2e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubPairRight
import Definitions.hex_4f.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningRestrictionCompatibleOpens
import Definitions.hex_fb.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalLiftSectionsNonvanishing
import Theorems.hex_3c.hex_56.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_basicOpen_unit_mul
import Theorems.hex_9a.hex_2e.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_basicOpen_rs_eq_inf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
variable {X : Scheme.{0}} {N : LB X} {d : ℤ} {V : X.Opens}
namespace GlobalTheory.CompanionTheory.FormalAlg.Lift
theorem _root_.solution (hN : N.IsLB) {c : ℤ} {W : X.Opens} (x : SecOn (pw N c) W) (g : Γ(X, W))
    (u : ∀ i : N.ι, Γ(X, W ⊓ N.U i)ˣ)
    (hx : ∀ i : N.ι, cd x i =
      rs X inf_le_left g * (u i : Γ(X, W ⊓ N.U i))) : nvl x = X.basicOpen g := by
  have e : ∀ i : N.ι, X.basicOpen (cd x i) =
      (W ⊓ N.U i) ⊓ X.basicOpen g := fun i => by
    rw [hx i, mul_comm, basicOpen_unit_mul, basicOpen_rs_eq_inf]
  show (⨆ i : N.ι, X.basicOpen (cd x i)) = _
  rw [iSup_congr e, ← iSup_inf_eq, ← inf_iSup_eq, hN.cover, inf_top_eq]
  exact inf_eq_right.2 (X.basicOpen_le g)
end GlobalTheory.CompanionTheory.FormalAlg.Lift
