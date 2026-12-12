-- Prove2me | solution 1 for GlobalTheory.CycAwayCover.etale_awayToCyc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T11:24:25.790432+00:00
-- url     : https://prove2.me/submissions/e3e32609-e470-4138-9f00-d76f5f80a637

import Mathlib
import Definitions.hex_d1.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaAwayPowSelf
import Definitions.hex_17.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFiniteEtaleLatticeTorsionHom
import Definitions.hex_77.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RangeSubsetOfGeom
import Definitions.hex_ac.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SpMapComp
import Definitions.hex_b1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsClopenLocusTorsionSectionsHeckeKernel
import Definitions.hex_a0.hex_20.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoIffBijectiveOverAlgClosed
import Definitions.hex_cf.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTypeCycAway
import Definitions.hex_98.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInclusionCyclotomicAwayRingFiniteEtale
import Definitions.hex_19.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCyclotomicAwayFiniteEtaleCover
import Theorems.hex_cd.hex_e6.Thm_GlobalTheory_CycAwayCover_awayToCyc_injective
import Theorems.hex_f2.hex_a6.Thm_GlobalTheory_CycAwayCover_finite_awayToCyc
import Theorems.hex_97.hex_9d.Thm_GlobalTheory_PowGrp_powers
import Theorems.hex_b2.hex_d8.Thm_GlobalTheory_SiegelTor_formallyUnramified_cycAway


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.SiegelTor GlobalTheory.HTSympCover
noncomputable section
open GlobalTheory GlobalTheory.CycAwayCover
namespace GlobalTheory.CycAwayCover
theorem _root_.solution {M : ℕ} (hM : M ≠ 0) : (awayToCyc M hM).Etale := by
  letI := (awayToCyc M hM).toAlgebra
  have hle : Submonoid.powers (M : ℤ) ≤ nonZeroDivisors ℤ :=
    powers_le_nonZeroDivisors_of_noZeroDivisors (by exact_mod_cast hM)
  haveI : IsDomain (Localization.Away (M : ℤ)) := IsLocalization.isDomain_localization hle
  haveI : IsDedekindDomain (Localization.Away (M : ℤ)) :=
    IsLocalization.isDedekindDomain ℤ hle (Localization.Away (M : ℤ))
  haveI : Module.Finite (Localization.Away (M : ℤ)) (cycAway M) := finite_awayToCyc hM
  haveI : FaithfulSMul (Localization.Away (M : ℤ)) (cycAway M) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (awayToCyc_injective hM)
  haveI : Module.Flat (Localization.Away (M : ℤ)) (cycAway M) := inferInstance
  haveI : Algebra.FinitePresentation (Localization.Away (M : ℤ)) (cycAway M) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  haveI := formallyUnramified_cycAway hM (Localization.Away (M : ℤ))
  exact (Algebra.Etale.of_formallyUnramified_of_flat : Algebra.Etale (Localization.Away (M : ℤ)) (cycAway M))
end GlobalTheory.CycAwayCover
