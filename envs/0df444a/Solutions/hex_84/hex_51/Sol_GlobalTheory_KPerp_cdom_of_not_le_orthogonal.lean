-- Prove2me | solution 1 for GlobalTheory.KPerp.cdom_of_not_le_orthogonal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:27:56.918717+00:00
-- url     : https://prove2.me/submissions/3aa57433-ab83-4713-bc18-5a81d7984457

import Mathlib
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MaxCompactIrreducibleHasHighestWeightAndIsoStatement
import Definitions.hex_d9.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqLowKOfLeLowKSub
import Definitions.hex_fb.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_KFiniteOrthogonalComplement
import Theorems.hex_ee.hex_2c.Thm_GlobalTheory_KPerp_isKStableOn_orthogonal
import Theorems.hex_62.hex_ec.Thm_GlobalTheory_KPerp_starProjection_mem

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
theorem _root_.solution (hK : ∀ k ∈ Kset ε, ∀ v, ‖ρ k v‖ = ‖v‖) {Λ μ : Fin n → ℝ} {S T : Submodule ℂ H}
    (hS : IsKTypeOf ε ρ Λ S) (hTK : IsKStableOn ε ρ T)
    (hTirr : ∀ S' : Submodule ℂ H, S' ≤ T → IsKStableOn ε ρ S' → S' = ⊥ ∨ S' = T) {v : H} (hvT : v ∈ T)
    (hv0 : v ≠ 0) (hvw : IsWtOn (Kset ε) ρ μ v) (hTS : ¬ T ≤ Sᗮ) : CDom ε μ Λ := by
  haveI : FiniteDimensional ℂ S := hS.1
  have hSo : IsKStableOn ε ρ Sᗮ := isKStableOn_orthogonal hK hS.2.1
  have hmeet : T ⊓ Sᗮ = ⊥ :=
    (hTirr _ inf_le_left fun k hk x hx => ⟨hTK k hk x hx.1, hSo k hk x hx.2⟩).resolve_right
      fun h => hTS (inf_eq_left.1 h)
  have hPv : S.starProjection v ≠ 0 := by
    intro h
    have hv : v ∈ T ⊓ Sᗮ := ⟨hvT, (Submodule.starProjection_apply_eq_zero_iff S).1 h⟩
    rw [hmeet, Submodule.mem_bot] at hv
    exact hv0 hv
  have comm : ∀ k ∈ Kset ε, ∀ x, S.starProjection (ρ k x) = ρ k (S.starProjection x) := by
    intro k hk x
    have hx : ρ k x = ρ k (S.starProjection x) + ρ k (x - S.starProjection x) := by
      rw [← map_add, add_sub_cancel]
    rw [hx, map_add, Submodule.starProjection_eq_self_iff.2 (hS.2.1 k hk _ (starProjection_mem S x)),
      (Submodule.starProjection_apply_eq_zero_iff S).2 (hSo k hk _ (Submodule.sub_starProjection_mem_orthogonal x)),
      add_zero]
  refine hS.2.2.2.2 μ _ (starProjection_mem S v) hPv ?_
  intro θ hθ
  rw [← comm _ hθ, hvw θ hθ, map_smul]
end GlobalTheory.KPerp
