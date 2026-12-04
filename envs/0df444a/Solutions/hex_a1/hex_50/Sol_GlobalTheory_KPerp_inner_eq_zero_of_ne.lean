-- Prove2me | solution 1 for GlobalTheory.KPerp.inner_eq_zero_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:59:38.503331+00:00
-- url     : https://prove2.me/submissions/533a62bb-25c7-42d9-961a-c411f31ecc84

import Mathlib
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MaxCompactIrreducibleHasHighestWeightAndIsoStatement
import Definitions.hex_d9.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqLowKOfLeLowKSub
import Definitions.hex_fb.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_KFiniteOrthogonalComplement
import Theorems.hex_84.hex_51.Thm_GlobalTheory_KPerp_cdom_of_not_le_orthogonal
import Theorems.hex_63.hex_c6.Thm_GlobalTheory_LowHW_cdom_antisymm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.KPerp
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace GlobalTheory.KPerp
theorem _root_.solution (hK : ∀ k ∈ Kset ε, ∀ v, ‖ρ k v‖ = ‖v‖) {Λ Λ' : Fin n → ℝ} {S T : Submodule ℂ H}
    (hS : IsKTypeOf ε ρ Λ S) (hT : IsKTypeOf ε ρ Λ' T) (hne : Λ ≠ Λ') :
    ∀ s ∈ S, ∀ t ∈ T, ⟪s, t⟫_ℂ = 0 := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨s, hs, t, ht, hst⟩ := hcon
  have hTS : ¬ T ≤ Sᗮ := fun h => hst (Submodule.inner_right_of_mem_orthogonal hs (h ht))
  have hST : ¬ S ≤ Tᗮ := fun h => hst (Submodule.inner_left_of_mem_orthogonal ht (h hs))
  obtain ⟨w, hwT, hw0, hww⟩ := hT.2.2.2.1
  obtain ⟨u, huS, hu0, huw⟩ := hS.2.2.2.1
  have h1 : CDom ε Λ' Λ := cdom_of_not_le_orthogonal hK hS hT.2.1 hT.2.2.1 hwT hw0 hww hTS
  have h2 : CDom ε Λ Λ' := cdom_of_not_le_orthogonal hK hT hS.2.1 hS.2.2.1 huS hu0 huw hST
  exact hne (GlobalTheory.LowHW.cdom_antisymm h2 h1)
end GlobalTheory.KPerp
