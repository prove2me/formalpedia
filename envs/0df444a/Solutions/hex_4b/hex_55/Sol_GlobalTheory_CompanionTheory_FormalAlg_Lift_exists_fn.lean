-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FormalAlg.Lift.exists_fn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:48:56.648409+00:00
-- url     : https://prove2.me/submissions/32630296-da99-4a60-ad76-ff65673f429f

import Mathlib
import Definitions.hex_2e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubPairRight
import Definitions.hex_4f.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningRestrictionCompatibleOpens
import Definitions.hex_fb.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalLiftSectionsNonvanishing
import Theorems.hex_6b.hex_ed.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_exists_fn_zero
import Theorems.hex_45.hex_60.Thm_GroundTheory_Arith_SchemeCoh_IsBasisOn_restrict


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
theorem _root_.solution (hN : N.IsLB) (τ : SecOn (pw N d) V) (y : SecOn (pw N (-d)) V)
    (hy : secMulOn rfl τ y = oneOn N (add_neg_cancel d) V) (n c : ℤ) (hc : c = d * n) {W : X.Opens}
    (h : W ≤ V) (x : SecOn (pw N c) W) :
    ∃ g : Γ(X, W), ∀ i : N.ι, cd x i =
      rs X inf_le_left g * rs X (inf_le_inf_right _ h)
        ((genU τ y hy i ^ n : Γ(X, V ⊓ N.U i)ˣ) : Γ(X, V ⊓ N.U i)) := by
  let G : SecOn (pw N (-c)) W :=
    SecOn.restrict (pw N (-c)) h (genPow τ y hy (-n) (-c) (by rw [hc]; ring))
  obtain ⟨g, hg⟩ := exists_fn_zero hN (add_neg_cancel c) (secMulOn rfl x G)
  refine ⟨g, fun i => ?_⟩
  have e : cd x i * cd G i =
    rs X inf_le_left g := hg i
  have hG : cd G i =
      (((ru (inf_le_inf_right _ h) (genU τ y hy i ^ n))⁻¹ : Γ(X, W ⊓ N.U i)ˣ) : Γ(X, W ⊓ N.U i)) := by
    rw [← map_inv, ← zpow_neg]
    rfl
  rw [← e, hG]
  have : rs X (inf_le_inf_right _ h) ((genU τ y hy i ^ n : Γ(X, V ⊓ N.U i)ˣ) : Γ(X, V ⊓ N.U i)) =
      ((ru (inf_le_inf_right _ h) (genU τ y hy i ^ n) : Γ(X, W ⊓ N.U i)ˣ) : Γ(X, W ⊓ N.U i)) := rfl
  rw [this, mul_assoc, Units.inv_mul, mul_one]
end GlobalTheory.CompanionTheory.FormalAlg.Lift
