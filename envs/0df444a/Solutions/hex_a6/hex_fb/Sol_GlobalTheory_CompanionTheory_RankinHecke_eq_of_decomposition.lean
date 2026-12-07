-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinHecke.eq_of_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:16:58.601485+00:00
-- url     : https://prove2.me/submissions/8107b56e-e20a-4593-a6bd-ebc4a3cdeb5d

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_31.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftHeckeEigenvalues
import Theorems.hex_40.hex_e0.Thm_GroundTheory_Automorphic_GL2Classical_exists_decomposition


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinHecke
open Ad3 Ad3.R
namespace GlobalTheory.CompanionTheory.RankinHecke
theorem _root_.solution (N : ℕ) [NeZero N] {φ T : G2 → ℂ} (lam : ℂ) (hφ : LInv φ) (hT : LInv T)
    (hreal : ∀ x : GL (Fin 2) ℝ, 0 < x.det.val → T (realEmb x) = lam * φ (realEmb x))
    (hc : ∀ u ∈ Gamma0Level N, ∃ c : ℂ, (∀ g, φ (g * finEmb ℚ 2 u) = c * φ g) ∧ ∀ g, T (g * finEmb ℚ 2 u) = c * T g)
    (g : G2) : T g = lam * φ g := by
  obtain ⟨γ, r, hr, u, hu, rfl⟩ := GL2Classical.exists_decomposition N g
  obtain ⟨c, h1, h2⟩ := hc u hu
  rw [h1, h2, hT γ, hφ γ, hreal r hr]
  ring
end GlobalTheory.CompanionTheory.RankinHecke
