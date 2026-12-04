-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LecShift.leC_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T14:00:57.978843+00:00
-- url     : https://prove2.me/submissions/58446306-95cd-4780-b678-44eb5869378d

import Mathlib
import Definitions.hex_37.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BasisB
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_14.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SheafFiltrationPropertyStatement
import Definitions.hex_eb.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScalarMultiplicationShiftsFiltration
import Theorems.hex_c7.hex_23.Thm_GlobalTheory_CompanionTheory_DPFil_dividedPowerFiltration_mul_le
import Theorems.hex_ea.hex_26.Thm_GlobalTheory_LogCris_Thick_pdPow_anti


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LecShift
namespace GlobalTheory.CompanionTheory.LecShift
theorem _root_.solution : ∀ {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {I : Ideal A} (γ : DividedPowers I) {X : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of O)) (l s : ℕ) (𝒱 : Set X.Opens) (i : ℕ) (a : A), a ∈ pdP γ i → ∀ r : ℤ,
    (smO γ q l s 𝒱).LeC a (sFil _ (r - i)) (sFil _ r) := by
  intro O A _ _ _ I γ X q l s 𝒱 i a ha r T x hx
  have hx' : (show T.obj.B from x) ∈ pdP T.obj.δ (r - i).toNat := hx
  have h1 : T.obj.i a ∈ pdP T.obj.δ i := dividedPowerFiltration_map T.obj.compat i ha
  have h2 := GlobalTheory.CompanionTheory.DPFil.dividedPowerFiltration_mul_le T.obj.δ i (r - i).toNat (Ideal.mul_mem_mul h1 hx')
  exact T.obj.pdPow_anti (show r.toNat ≤ i + (r - i).toNat by omega) h2
end GlobalTheory.CompanionTheory.LecShift
