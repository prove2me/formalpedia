-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocModel.LM.finrank_fp_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:59:31.110889+00:00
-- url     : https://prove2.me/submissions/570372a3-a406-47cf-81a5-e0b35136e596

import Mathlib
import Definitions.hex_b1.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DataCut
import Definitions.hex_53.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportProposition
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_f8.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_LocalModelsSplitCofinite
import Definitions.hex_d2.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_BasisEApply
import Definitions.hex_6f.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_DenEqOneOfForallPadicNormLeOne
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
import Definitions.hex_5f.hex_47.Def_Formalism_DoubleCosetMeasures_LatticeCoset
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
import Theorems.hex_45.hex_bb.Thm_P2M_Formalism_L2_SG_Pf_LocModel_LM_t2Space_of_nonarchimedeanLocalField__af97eaec9d89
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_e4.hex_16.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mono
import Theorems.hex_2f.hex_dc.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mono
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_bd.hex_a5.Thm_Formalism_MainNotions_S_LargeEv_mono
import Theorems.hex_39.hex_1c.Thm_Formalism_MainNotions_S_OwnEv_mono
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocModel Formalism.L2.SG.Pf.LocModel.LM
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal IsDedekindDomain
open Classical ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf.LocModel.LM
theorem _root_.solution (D : Formalism.BasicNotions.D7) (p : PlF D) :
    haveI := (D.s.atP p).ellPrime
    Module.finrank ℚ_[Loc.resChar p] (D.s.atP p).Fp ≤ Module.finrank ℚ D.host.F := by
  haveI := (D.s.atP p).ellPrime
  haveI := (D.s.atP p).lf
  haveI := (D.s.atP p).qlFin
  haveI := t2Space_of_nonarchimedeanLocalField' (D.s.atP p).Fp
  haveI : ContinuousSMul ℚ_[Loc.resChar p] (D.s.atP p).Fp :=
    continuousSMul_of_algebraMap _ _ (D.s.atP p).qlCont
  let b := Module.finBasis ℚ D.host.F
  let S : Submodule ℚ_[Loc.resChar p] (D.s.atP p).Fp :=
    Submodule.span ℚ_[Loc.resChar p] (Set.range fun i => (D.s.atP p).ιF (b i))
  have hsub : Set.range (D.s.atP p).ιF ⊆ (S : Set (D.s.atP p).Fp) := by
    rintro _ ⟨x, rfl⟩
    rw [← b.sum_repr x, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    have : (D.s.atP p).ιF (b.repr x i • b i) =
        ((b.repr x i : ℚ) : ℚ_[Loc.resChar p]) • (D.s.atP p).ιF (b i) := by
      rw [Rat.smul_def, map_mul, map_ratCast, Algebra.smul_def, map_ratCast]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hcl : IsClosed (S : Set (D.s.atP p).Fp) := Submodule.closed_of_finiteDimensional S
  have htop : S = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hd : Dense (S : Set (D.s.atP p).Fp) := (D.s.atP p).dense.mono hsub
    have : x ∈ closure (S : Set (D.s.atP p).Fp) := hd x
    rwa [hcl.closure_eq] at this
  calc Module.finrank ℚ_[Loc.resChar p] (D.s.atP p).Fp
      = Module.finrank ℚ_[Loc.resChar p] (⊤ : Submodule ℚ_[Loc.resChar p] (D.s.atP p).Fp) := (finrank_top ℚ_[Loc.resChar p] (D.s.atP p).Fp).symm
    _ = Module.finrank ℚ_[Loc.resChar p] S := by rw [htop]
    _ ≤ Fintype.card (Fin (Module.finrank ℚ D.host.F)) := finrank_range_le_card _
    _ = Module.finrank ℚ D.host.F := Fintype.card_fin _
end Formalism.L2.SG.Pf.LocModel.LM
