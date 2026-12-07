-- Prove2me | solution 1 for GlobalTheory.St.SpectralData.exists_setting
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:10:10.235766+00:00
-- url     : https://prove2.me/submissions/533dc937-4ab7-44c5-b4d8-12b462b3d5f5

import Mathlib
import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_dc.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InstExists
import Definitions.hex_ae.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalAdditiveCharContinuous
import Definitions.hex_a5.hex_a9.Def_Formalism_PeriodIntegrals_BesselMapUniq
import Definitions.hex_19.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_WeightedGaugeFactors_FactsDS
import Definitions.hex_06.hex_9c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_CoefWeightedLocHolds
import Definitions.hex_ca.hex_d2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WuDecayClosed
import Definitions.hex_c9.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_JExistsAll
import Definitions.hex_32.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatExistsOfForms0
import Definitions.hex_a2.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MExistsHolds
import Definitions.hex_de.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPlaceFunctionBlockExistsOfBesselCoef
import Definitions.hex_e0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GenusMatchHolds
import Definitions.hex_ca.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HcExistsAll
import Definitions.hex_9f.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LevelConjHolds
import Definitions.hex_db.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WittExistsHolds
import Definitions.hex_e6.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RescaleStep3
import Definitions.hex_7c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColDictCoreHolds
import Definitions.hex_2c.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FullExistsOfLocTied
import Definitions.hex_b5.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnLevelStabTriv
import Definitions.hex_3f.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FinXOfDecay
import Definitions.hex_2b.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsGlobalSetting
import Theorems.hex_1d.hex_ca.Thm_GlobalTheory_St_SpectralData_exists_transport
import Theorems.hex_c4.hex_10.Thm_Formalism_L2_SG_Closed_BesselNVGap_holds
import Theorems.hex_c2.hex_e3.Thm_Formalism_L2_SG_Closed_BunExists_holds
import Theorems.hex_1a.hex_1c.Thm_Formalism_L2_SG_Closed_CoefWeightedLoc_holds
import Theorems.hex_a9.hex_6a.Thm_Formalism_L2_SG_Closed_MuExists_holds
import Theorems.hex_12.hex_f8.Thm_Formalism_L2_SG_Closed_PiExists_holds
import Theorems.hex_d9.hex_17.Thm_Formalism_L2_SG_Closed_PsiExists_holds
import Theorems.hex_84.hex_7b.Thm_Formalism_L2_SG_Closed_RefExists_holds
import Theorems.hex_ef.hex_05.Thm_Formalism_L2_SG_Closed_XuExists_holds
import Theorems.hex_5e.hex_75.Thm_GlobalTheory_St_Lat_latExists_of_forms0
import Theorems.hex_1f.hex_bb.Thm_GlobalTheory_St_Rescale_rescaleStep3
import Theorems.hex_46.hex_cb.Thm_GlobalTheory_St_mExists_holds
import Theorems.hex_f0.hex_a0.Thm_GlobalTheory_WBlockExists_realPlaceFunctionBlockExists_of_bessel_coef


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.PackageTie2 Formalism.L2.SG.ColDict
open GlobalTheory GlobalTheory.St GlobalTheory.St.SpectralData
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.SplitPrimeNormLemmas
namespace GlobalTheory.St.SpectralData
theorem _root_.solution (hSW : HeckeCharacterZeroLocus.SiegelWeilU.SiegelWeilUnitaryConvergent)
    (D : D7) (F : ∀ u, Formalism.L2.Forms.Forms0 D u) (hG : Formalism.L2.SG.ConcreteSettingExists.GapHyp D) :
      ∃ (X : HidaSetting D) (hb : Formalism.L2.SG.AdBridge.AdBridgeIso X.B.I)
        (ψ : AddChar (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF X.B.I.F) ℂ), X.B.I = Formalism.L2.SG.InstExistsPf.instOf D ∧
        (∀ x : X.B.I.E, HEq (X.ιE x) x) ∧ X.MeasTie hb ∧ Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.IsCharAF X.B.I.F ψ ∧
        Formalism.L2.SG.LocVol.IsStdChar ψ ∧
        Formalism.L2.SG.MassDataConc.MeasCompatψ X ψ ∧ (∀ w, Formalism.L2.SG.LocVol.LocCompatX X ψ w) ∧
        ∀ hK : X.LevelSubgroupCharacter, ∀ u, ∃ Tr : Transport X u (F u), LevelMatch X Tr hK := by
  have hB : BesselNVGap := Formalism.L2.SG.Closed.BesselNVGap_holds
  have hC : CoefWeightedLoc := Formalism.L2.SG.Closed.CoefWeightedLoc_holds
  let A := Formalism.L2.SG.InstExistsPf.instanceOfRecord D
  obtain ⟨L⟩ := GlobalTheory.St.Lat.latExists_of_forms0 D (F D.u₀)
  obtain ⟨P⟩ := Formalism.L2.SG.Closed.PsiExists_holds D A
  obtain ⟨Rf⟩ := Formalism.L2.SG.Closed.RefExists_holds D A L
  obtain ⟨Xu⟩ := Formalism.L2.SG.Closed.XuExists_holds D A L Rf
  obtain ⟨Bu⟩ := Formalism.L2.SG.Closed.BunExists_holds D hC hG A L P Rf
  obtain ⟨Pi⟩ := Formalism.L2.SG.Closed.PiExists_holds D A L
  obtain ⟨Mu⟩ := Formalism.L2.SG.Closed.MuExists_holds D A L
  obtain ⟨Wb⟩ := GlobalTheory.WBlockExists.realPlaceFunctionBlockExists_of_bessel_coef hB hC D hG A L P Rf Bu Pi Mu
  obtain ⟨Mb, hb, hM⟩ := GlobalTheory.St.mExists_holds D A L P Rf Xu Bu Pi Mu Wb
  obtain ⟨mg, hg, mw, hw, hM', ψ, hψ, hstd, hCm, hL⟩ :=
    GlobalTheory.St.Rescale.rescaleStep3 hSW D (mk A L P Rf Xu Bu Pi Mu Wb Mb) hb hM
  refine ⟨Formalism.L2.SG.SettingExistsMeasured.withMeas (mk A L P Rf Xu Bu Pi Mu Wb Mb) mg hg mw hw, hb, ψ, rfl,
    fun _ => HEq.rfl, hM', hψ, hstd, hCm, hL, fun hK u => ?_⟩
  exact exists_transport F _ hK ⟨RingEquiv.refl _, fun _ => rfl, fun _ => Iff.rfl⟩ u
end GlobalTheory.St.SpectralData
