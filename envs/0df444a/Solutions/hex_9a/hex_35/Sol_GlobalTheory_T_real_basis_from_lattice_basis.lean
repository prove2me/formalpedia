-- Prove2me | solution 1 for GlobalTheory.T.real_basis_from_lattice_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T17:39:19.089207+00:00
-- url     : https://prove2.me/submissions/fbf5d751-cddd-46f7-bbce-11333c47e0bb

import Mathlib
import Definitions.hex_f5.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RealBasisFromLatticeBasis
import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_ef.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntEmbInjective
import Definitions.hex_b7.hex_47.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_BlockGLSupportedMemMirabolicSupported
import Definitions.hex_bd.hex_75.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RealBasisFromLatticeBasisStatement
import Theorems.hex_fc.hex_a6.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_exists_realBasis_of_latBasis


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume GroundTheory.Automorphic GlobalTheory.CompanionTheory.Ar.Cusp.Dict
open scoped ENNReal InnerProductSpace
open scoped ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (Ψ : Type) [Fintype Ψ] (g N : ℕ) (σ : Ψ → (𝓞 E →+* ℂ)), IsCMFam σ → g = Fintype.card Ψ * N → ∀ (Λ : Type) [AddCommGroup Λ] (e : Λ →+ (Fin N → E)), (∀ v : Fin N → E, ∃ (k : ℕ) (x : Λ), k ≠ 0 ∧ e x = k • v) → ∀ lam : Module.Basis (Fin (2 * g)) ℤ Λ, ∃ bas : Module.Basis (Fin (2 * g)) ℝ (Ψ → Fin N → ℂ), ∀ k τ i, bas k τ i = embOf (σ τ) (e (lam k) i) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Cusp.Dict.exists_realBasis_of_latBasis | exact GlobalTheory.CompanionTheory.Ar.Cusp.Dict.exists_realBasis_of_latBasis | (intros; apply GlobalTheory.CompanionTheory.Ar.Cusp.Dict.exists_realBasis_of_latBasis <;> assumption)
end _root_.GlobalTheory.T
