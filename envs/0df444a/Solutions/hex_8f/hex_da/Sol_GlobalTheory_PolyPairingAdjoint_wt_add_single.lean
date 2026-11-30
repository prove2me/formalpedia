-- Prove2me | solution 1 for GlobalTheory.PolyPairingAdjoint.wt_add_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:24:24.383778+00:00
-- url     : https://prove2.me/submissions/b992af85-0c77-49a2-8ac0-9a85cd80c8cc

import Mathlib
import Definitions.hex_6c.hex_d5.Def_ReciprocityTheory_DualLattices_DetPolyMulCayleyOmegaPow
import Definitions.hex_05.hex_da.Def_ReciprocityTheory_DualLattices_VEqZeroOfPowEqOne
import Definitions.hex_04.hex_19.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuation
import Definitions.hex_0a.hex_82.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ConstantCoeffSubst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh
noncomputable section
open GlobalTheory GlobalTheory.PolyPairingAdjoint
open MvPolynomial Finset
variable {R : Type*} [CommRing R] {κ : Type*}
namespace GlobalTheory.PolyPairingAdjoint
theorem _root_.solution (B : κ →₀ ℕ) (v : κ) :
    wt R (B + Finsupp.single v 1) = wt R B * ((B v : R) + 1) := by
  classical
  unfold wt
  have h1 : (B + Finsupp.single v 1).support ⊆ insert v B.support := by
    intro x hx
    rw [Finsupp.mem_support_iff] at hx
    by_cases hxv : x = v
    · simp [hxv]
    · apply Finset.mem_insert_of_mem
      rw [Finsupp.mem_support_iff]
      simpa [Finsupp.single_apply, Ne.symm hxv] using hx
  have h2 : B.support ⊆ insert v B.support := Finset.subset_insert _ _
  rw [Finsupp.prod_of_support_subset _ h1 (fun _ e => (e.factorial : R)) (fun _ _ => by simp),
    Finsupp.prod_of_support_subset _ h2 (fun _ e => (e.factorial : R)) (fun _ _ => by simp),
    ← Finset.mul_prod_erase _ _ (Finset.mem_insert_self v B.support),
    ← Finset.mul_prod_erase _ (fun x => ((B x).factorial : R)) (Finset.mem_insert_self v B.support)]
  have h3 : ∏ x ∈ (insert v B.support).erase v,
        (((B + Finsupp.single v 1 : κ →₀ ℕ) x).factorial : R) =
      ∏ x ∈ (insert v B.support).erase v, ((B x).factorial : R) := by
    apply Finset.prod_congr rfl
    intro x hx
    have hxv : x ≠ v := Finset.ne_of_mem_erase hx
    simp [Ne.symm hxv]
  rw [h3]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ]
  push_cast
  ring
end GlobalTheory.PolyPairingAdjoint
