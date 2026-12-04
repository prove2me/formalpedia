-- Prove2me | solution 1 for GlobalTheory.DepthZeroPass.isCompact_leviKOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:26:59.946695+00:00
-- url     : https://prove2.me/submissions/6fdff61c-a692-4c79-85e2-79212c7d0d66

import Mathlib
import Definitions.hex_37.hex_14.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroInduction_aa5ea5fdca2dd31e
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_49.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DepthZeroJacquetInjective_c3bc9a59fdc232f4
import Definitions.hex_1d.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriProjSurjective
import Definitions.hex_65.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubquotientJacquetModuleOfSupercuspidalSupStatement
import Definitions.hex_4b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetProUnipotentRadicalFixedVectorsLiftStatement
import Definitions.hex_c0.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixedNeBotOfIsSubquotient
import Theorems.hex_7e.hex_d3.Thm_GlobalTheory_IwahoriInj_mem_fixed
import Theorems.hex_98.hex_62.Thm_GlobalTheory_LGrp_mem_fixed
import Theorems.hex_f4.hex_9b.Thm_GlobalTheory_LocGL_isCompact_levelPre
import Theorems.hex_e1.hex_a0.Thm_GlobalTheory_OpTrace_mem_fixed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel
open GlobalTheory.Parabolic (mem_fixed)
open GlobalTheory GlobalTheory.DepthZeroPass
namespace GlobalTheory.DepthZeroPass
theorem _root_.solution {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] {α : Type} {m : α → Type} [∀ a, Fintype (m a)] [∀ a, DecidableEq (m a)] :
    IsCompact (leviKOne k m : Set (Levi k m)) := by
  rw [leviKOne, Subgroup.coe_pi]
  exact isCompact_univ_pi fun a => levelPre_bot (k := k) (n := m a) ▸ isCompact_levelPre ⊥
end GlobalTheory.DepthZeroPass
