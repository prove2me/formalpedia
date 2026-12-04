-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.DualityBasisChange.q_gS_inv_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:47:50.951294+00:00
-- url     : https://prove2.me/submissions/5cd08fbf-a0c0-4313-b384-9ea0b1877a0c

import Mathlib
import Definitions.hex_d5.hex_e5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_LocGlobInt
import Definitions.hex_21.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_SecondFlagXsLeBigBlock
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Definitions.hex_5f.hex_01.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CntNotInt
import Definitions.hex_c2.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PairCorankPositivity_EqZeroOfMulVec
import Definitions.hex_66.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DensFrame
import Theorems.hex_d3.hex_22.Thm_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_q_eq_ell
import Theorems.hex_f8.hex_35.Thm_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_iE_gS_inv_mul
import Theorems.hex_78.hex_3e.Thm_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_typed_cases
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_9f.hex_c7.Thm_Formalism_L2_SG_Pf_BBTie_bt_natF_unit
import Theorems.hex_b2.hex_83.Thm_PI_CntNotIntW_algMap_mem_O


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical ValuativeRel
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.Cnt.DualityBasisChange
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}
  {δ : ∀ p : PlF D, (D.s.atP p).Fp}
namespace Formalism.L2.SG.Pf.Cnt.DualityBasisChange
theorem _root_.solution (hA : ∀ p, Agree δ M p) (p : PlF D) {g : Loc.SplitG (M p).L} (hs : (M p).split = some g) :
    (D.s.atP p).ιE (((Lat.gS D : ℕ) : D.host.E))⁻¹ * algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (g.q : (D.s.atP p).Fp)
      ∈ (M p).L.O := by
  obtain ⟨h1, h2, -⟩ := typed_cases hA p hs
  obtain ⟨w, hw⟩ := Formalism.L2.SG.Pf.BBTie.bt_natF_unit p (gj p) h2
  have hu := iE_gS_inv_mul (D := D) p
  have hw' : algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (w : (D.s.atP p).Fp) * ((gj p : ℕ) : (D.s.atP p).Ep) = 1 := by
    rw [← map_natCast (algebraMap (D.s.atP p).Fp (D.s.atP p).Ep), ← map_mul, hw, map_one]
  have hgs : ((Lat.gS D : ℕ) : (D.s.atP p).Ep) =
      ((Loc.resChar p : ℕ) : (D.s.atP p).Ep) * ((gj p : ℕ) : (D.s.atP p).Ep) := by
    rw [← h1, Nat.cast_mul]
  have key : (D.s.atP p).ιE (((Lat.gS D : ℕ) : D.host.E))⁻¹ *
      algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (g.q : (D.s.atP p).Fp) =
      algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (w : (D.s.atP p).Fp) := by
    rw [q_eq_ell hA p hs, map_natCast]
    calc _ = (D.s.atP p).ιE (((Lat.gS D : ℕ) : D.host.E))⁻¹ * ((Loc.resChar p : ℕ) : (D.s.atP p).Ep) *
          (algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (w : (D.s.atP p).Fp) * ((gj p : ℕ) : (D.s.atP p).Ep)) := by
          rw [hw', mul_one]
      _ = ((D.s.atP p).ιE (((Lat.gS D : ℕ) : D.host.E))⁻¹ *
          (((Loc.resChar p : ℕ) : (D.s.atP p).Ep) * ((gj p : ℕ) : (D.s.atP p).Ep))) *
          algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (w : (D.s.atP p).Fp) := by ring
      _ = _ := by rw [← hgs, hu, one_mul]
  rw [key, (hA p).2.2.2.1]
  exact PI.CntNotIntW.algMap_mem_O D p _ w.2
end Formalism.L2.SG.Pf.Cnt.DualityBasisChange
