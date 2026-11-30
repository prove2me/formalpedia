-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocDual.CobDetect.Sol.proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:42:05.902391+00:00
-- url     : https://prove2.me/submissions/60dd10e7-d4dc-45fe-9280-7caf042990b3

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_7a.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GoodOAdicCompleteCompactBasisStatement
import Definitions.hex_4c.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralOfNormLeOne
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_64.hex_d9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsMore
import Definitions.hex_e1.hex_37.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsLimitOfCauchyAdicFiltration
import Theorems.hex_f0.hex_1e.Thm_GlobalTheory_CompanionTheory_LocDual_CobDetect_proj_mk
import Theorems.hex_ac.hex_11.Thm_GlobalTheory_CompanionTheory_LocDual_CobDetect_actQ_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module GlobalTheory.CompanionTheory.LocDual
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocDual GlobalTheory.CompanionTheory.LocDual.CobDetect
variable {G : Type} [Group G] [TopologicalSpace G] {LL : Type} [Field LL] {O : Type} [CommRing O]
    [Algebra O LL] {V : Type} [AddCommGroup V] [Module LL V] [Module O V] [IsScalarTower O LL V]
    {ρ : Representation LL G V} (L : WeaklyAdmissibleFiltrations.Lattice (O := O) ρ) (ϖ : O)
namespace GlobalTheory.CompanionTheory.LocDual.CobDetect
namespace Sol
theorem _root_.solution {w : G × G → ↥L.T} {n : ℕ} {c : G → ↥L.T ⧸ pw L ϖ (n + 1)} (hc : Sol L ϖ w (n + 1) c) :
    Sol L ϖ w n fun g => proj L ϖ n (c g) := by
  refine ⟨hc.1.comp _, fun g h => ?_⟩
  have h1 := congrArg (CobDetect.proj L ϖ n) (hc.2 g h)
  rw [map_add, map_sub, proj_mk] at h1
  rw [← h1]
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (c h)
  beta_reduce
  rw [← hy, proj_mk, actQ_mk, actQ_mk, proj_mk]
end Sol
end GlobalTheory.CompanionTheory.LocDual.CobDetect
