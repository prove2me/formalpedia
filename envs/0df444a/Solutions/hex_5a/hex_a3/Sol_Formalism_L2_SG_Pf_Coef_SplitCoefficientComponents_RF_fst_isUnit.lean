-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents.RF.fst_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T14:18:23.033459+00:00
-- url     : https://prove2.me/submissions/73db441a-1bcf-40f8-918c-18192954d68e

import Mathlib
import Definitions.hex_96.hex_f8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SRLiftM
import Definitions.hex_36.hex_8b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NotIntDensOfSteps
import Definitions.hex_0e.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityUnderRingMap_MemIntegerOfIsIntegralMap
import Definitions.hex_72.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DualCountBound_HaarIdx
import Definitions.hex_4e.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SRLiftFin
import Theorems.hex_84.hex_64.Thm_Formalism_L2_SG_Pf_Coef_SplitCoefficientComponents_RF_mem_R_some
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_25.hex_85.Thm_PI_PoincareSeriesInner_W_split


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Coef Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents.RF
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG ValuativeRel PI.IntegralDiscriminantMembership
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
namespace Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents.RF
theorem _root_.solution (M : Model F E) {g : SplitG M.L} (hs : M.split = some g) (x : M.R) (hx : IsUnit x)
    (a b : 𝒪[F]) (he : g.e x = ((a : F), (b : F))) : IsUnit a := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨a', b', he', -⟩ := (mem_R_some M hs (((u⁻¹ : (M.R)ˣ) : M.R) : E)).mp ((u⁻¹ : (M.R)ˣ) : M.R).2
  have h1 : g.e ((((u : (M.R)ˣ) : M.R) : E) * (((u⁻¹ : (M.R)ˣ) : M.R) : E)) = 1 := by
    rw [← MulMemClass.coe_mul, Units.mul_inv, OneMemClass.coe_one, map_one]
  rw [map_mul, he, he'] at h1
  have h2 : (a : F) * a' = 1 := congrArg Prod.fst h1
  exact ⟨⟨a, a', Subtype.ext (by push_cast; exact h2), Subtype.ext (by push_cast; rw [mul_comm]; exact h2)⟩, rfl⟩
end Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents.RF
