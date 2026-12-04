-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.nm_muB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T03:09:28.95476+00:00
-- url     : https://prove2.me/submissions/3876bf5f-562f-4d21-a336-b9335147aa03

import Mathlib
import Definitions.hex_ab.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MuBNat
import Definitions.hex_a6.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullInclRedMor
import Definitions.hex_df.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DPullCEqZero
import Definitions.hex_30.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InclRedM
import Definitions.hex_e8.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ResKOne
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_2b.hex_5d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_DividedPowerReduction_IsFirstChernThickening
import Definitions.hex_52.hex_a5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_DividedPowerReduction_ReductionChangeLevel
import Theorems.hex_9b.hex_f3.Thm_GlobalTheory_CompanionTheory_MuNat_muB_nat
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
namespace CrystallineSemistableComparison.Pb
theorem _root_.solution : ∀ {K B₁ B₂ : Type} [CommRing K] [CommRing B₁] [CommRing B₂] [Algebra K B₁] [Algebra K B₂] {I₁ : Ideal B₁} {I₂ : Ideal B₂}
    {γ₁ : DividedPowers I₁} {γ₂ : DividedPowers I₂} {X₁ X₂ : Scheme.{0}} {q₁ : X₁ ⟶ Spec (CommRingCat.of K)}
    {q₂ : X₂ ⟶ Spec (CommRingCat.of K)} {σ : B₁ →+* B₂} (nm : NMor γ₁ q₁ (κA K I₁) γ₂ q₂ (κA K I₂) σ) (hu : nm.u ≫ q₁ = q₂) (l s : ℕ),
    (∀ k, σ (algebraMap K B₁ k) = algebraMap K B₂ k) → ∀ (j : ℕ) (x : HdR q₁ j),
    nmHO nm l s j (muB γ₁ q₁ l s {⊤} j x) = muB γ₂ q₂ l s {⊤} j (pullR j nm.u hu x) := @GlobalTheory.CompanionTheory.MuNat.muB_nat
end CrystallineSemistableComparison.Pb
