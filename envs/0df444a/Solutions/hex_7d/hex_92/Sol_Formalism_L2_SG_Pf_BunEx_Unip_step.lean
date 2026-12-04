-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BunEx.Unip.step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T16:08:05.422157+00:00
-- url     : https://prove2.me/submissions/8355eec4-e233-4295-a8db-3e14db738086

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_17.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RightRegularIsometricMultiplicative
import Definitions.hex_aa.hex_c6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrdStronglyMeasurable
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_2b.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ProjRows
import Definitions.hex_29.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionA
import Definitions.hex_a2.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionB
import Definitions.hex_e1.hex_d8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionD
import Definitions.hex_82.hex_99.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AdIndexEq
import Definitions.hex_1c.hex_46.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLitG
import Definitions.hex_45.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_UnitaryPointsRankZeroSubsingleton
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_1d.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BunExists
import Theorems.hex_47.hex_af.Thm_Formalism_L2_SG_Pf_BunEx_Unip_D1
import Theorems.hex_2d.hex_85.Thm_Formalism_L2_SG_Pf_BunEx_Unip_F1
import Theorems.hex_aa.hex_4f.Thm_Formalism_L2_SG_Pf_unitaryCongruence_Mo_mono
import Theorems.hex_5d.hex_19.Thm_Formalism_L2_SG_Pf_unitaryCongruence_mL_Mo
import Theorems.hex_d1.hex_9b.Thm_Formalism_L2_SG_Pf_unitaryCongruence_pres1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.unitaryCongruence Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BunEx
open Formalism.L2.SG.Pf.BunEx.Unip
variable {I : AutInst} {g : ℕ} {r k : ℕ} {e0 f0 : Fin r → VA I} {z0 : VA I} {bw bwd : Fin k → VA I}
  {ew : I.E ⊗[I.F] Af I.F}
namespace Formalism.L2.SG.Pf.BunEx.Unip
theorem _root_.solution (h : FH I g e0 f0 z0 bw bwd ew) {x : I.Gf} (hx : x ∈ I.Kset) (hcx : K2cong I g e0 z0 bw x) (s : ℕ) :
    ∀ v ∈ Mo I g (Gs e0 f0 z0 bw bwd (s + 1)), (I.fmat x - 1) *ᵥ v ∈ Mo I g (Gs e0 f0 z0 bw bwd s) := by
  refine pres1 I hx g _ _ ?_ (mL_Mo I)
  rintro u ((((⟨b, hb, rfl⟩ | ⟨rfl, hz⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨b, hb, rfl⟩)
  · have hb' : b.1 + 1 ≤ s + 1 := hb
    refine Mo_mono I ?_ (hcx.1 b)
    rintro _ ⟨c, hc, rfl⟩
    have hc' : c.1 < b.1 := hc
    exact Or.inl (Or.inl (Or.inl (Or.inl ⟨c, show c.1 + 1 ≤ s by omega, rfl⟩)))
  · refine Mo_mono I ?_ hcx.2.1
    rintro _ ⟨c, rfl⟩
    exact Or.inl (Or.inl (Or.inl (Or.inl ⟨c, show c.1 + 1 ≤ s by have := c.isLt; omega, rfl⟩)))
  · have hj' : r + 2 + j.1 ≤ s + 1 := hj
    refine Mo_mono I ?_ (hcx.2.2 j)
    rintro _ (⟨c, rfl⟩ | ⟨l, hl, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨c, show c.1 + 1 ≤ s by have := c.isLt; omega, rfl⟩)))
    · have hl' : l.1 < j.1 := hl
      exact Or.inl (Or.inl (Or.inr ⟨l, show r + 2 + l.1 ≤ s by omega, rfl⟩))
  · have hj' : r + 1 + k ≤ s + 1 + j.1 := hj
    have hjk := j.isLt
    refine Mo_mono I ?_ (D1 h hx hcx j)
    rintro _ ((⟨c, rfl⟩ | hz) | ⟨l, hl, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨c, show c.1 + 1 ≤ s by have := c.isLt; omega, rfl⟩)))
    · rw [Set.mem_singleton_iff] at hz
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hz, by omega⟩)))
    · have hl' : j.1 < l.1 := hl
      exact Or.inl (Or.inr ⟨l, show r + 1 + k ≤ s + l.1 by omega, rfl⟩)
  · have hb' : 2 * r + 1 + k ≤ s + 1 + b.1 := hb
    have hbr := b.isLt
    refine Mo_mono I ?_ (F1 h hx hcx b)
    rintro _ ((((⟨c, rfl⟩ | hz) | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨c, hc, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨c, show c.1 + 1 ≤ s by have := c.isLt; omega, rfl⟩)))
    · rw [Set.mem_singleton_iff] at hz
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hz, by omega⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨j, show r + 2 + j.1 ≤ s by have := j.isLt; omega, rfl⟩))
    · exact Or.inl (Or.inr ⟨j, show r + 1 + k ≤ s + j.1 by have := j.isLt; omega, rfl⟩)
    · have hc' : b.1 < c.1 := hc
      exact Or.inr ⟨c, show 2 * r + 1 + k ≤ s + c.1 by omega, rfl⟩
end Formalism.L2.SG.Pf.BunEx.Unip
