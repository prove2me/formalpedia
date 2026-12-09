-- Prove2me | solution 1 for PositivityTheory.PfSWUS.SwsHwfin.nu2_eq_modu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T00:03:08.159007+00:00
-- url     : https://prove2.me/submissions/3a822cbe-157e-43ac-b6ca-7ae6a4029187

import Definitions.hex_19.hex_c1.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_FockLatticeHeights_HWDefs
import Definitions.hex_ce.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelParabolicUnnMatrixBlockUpperTriangular
import Definitions.hex_40.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddEquivAddHaarCharMulVecArtinianReduced
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_41.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrablePowerNormCompact
import Definitions.hex_bc.hex_70.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_BlockMulVec_BotVBlk4MulVec
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_a0.hex_75.Thm_GlobalTheory_CuspDecay_measure_lt_top
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_2e.hex_86.Thm_GlobalTheory_ModuArtin_addEquivAddHaarChar_mulVecCE
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.PfSWUS PositivityTheory.PfSWUS.SwsHwfin
open GlobalTheory.StdUnn NumberField IsDedekindDomain
namespace PositivityTheory.PfSWUS.SwsHwfin
theorem _root_.solution {B : Type} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [LocallyCompactSpace B]
    [T2Space B] [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B] (hA : IsArtinianRing B)
    (hR : IsReduced B) {n : ℕ} (lam : Measure (Fin n → B)) [lam.IsAddHaarMeasure] (O : Set (Fin n → B))
    (hOo : IsOpen O) (hOc : IsCompact O) (hO0 : (0 : Fin n → B) ∈ O) (d : Matrix (Fin n) (Fin n) B)
    (hd : IsUnit d.det) :
    (lam ((fun y => d *ᵥ y) '' O) / lam O).toReal = (GlobalTheory.GaugeEx.modu B d.det : ℝ) := by
  have hc := GlobalTheory.ModuArtin.addEquivAddHaarChar_mulVecCE B hA hR (Fin n) d hd
  have hpre := addEquivAddHaarChar_smul_preimage lam (X := (fun y => d *ᵥ y) '' O) (GlobalTheory.ModuLR.mulVecCE d hd)
  have e : ⇑(GlobalTheory.ModuLR.mulVecCE d hd) ⁻¹' ((fun y => d *ᵥ y) '' O) = O := by
    have hf : (fun y => d *ᵥ y) = ⇑(GlobalTheory.ModuLR.mulVecCE d hd) := rfl
    rw [hf]
    exact Set.preimage_image_eq O (GlobalTheory.ModuLR.mulVecCE d hd).injective
  rw [e, hc, ENNReal.smul_def, smul_eq_mul] at hpre
  have h0 : lam O ≠ 0 := (hOo.measure_pos lam ⟨0, hO0⟩).ne'
  have ht : lam O ≠ ⊤ := hOc.measure_lt_top.ne
  rw [← hpre, mul_div_assoc, ENNReal.div_self h0 ht, mul_one, ENNReal.coe_toReal]
end PositivityTheory.PfSWUS.SwsHwfin
