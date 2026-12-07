-- Prove2me | solution 2 for GlobalTheory.SumRepAdd.wd_sum_above
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:24:53.000143+00:00
-- url     : https://prove2.me/submissions/600c328f-674f-4804-9b31-599754d98839

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_7b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsContinuousLadicGalRepModelFiniteExtHostStatement
import Definitions.hex_11.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SumRepDeRhamIffAndMultiplicityAddStatement
import Definitions.hex_61.hex_de.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFinitePlaceOverLOfHostEmbeddingQbarStatement
import Definitions.hex_1f.hex_05.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCompletionEmbeddingInducingHostEmbeddingStatement
import Definitions.hex_79.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeilDeligneParamOfLadicRepSumRepAwayFromLHostStatement
import Definitions.hex_4a.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeilDeligneParamAboveLDirectSumPotSemistableStatement
import Definitions.hex_d4.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeilDeligneParamAboveLIndependentLocalEmbeddingStatement
import Definitions.hex_83.hex_35.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DeRhamWeightDirectSum
import Theorems.hex_c8.hex_e5.Thm_GlobalTheory_SumRepAdd_wdAt_sumRep
import Theorems.hex_3e.hex_68.Thm_GlobalTheory_SumRepAdd_wdAt_bridge
import Theorems.hex_19.hex_3f.Thm_GlobalTheory_SumRepAdd_comp_sumRep
import Theorems.hex_ff.hex_d3.Thm_GlobalTheory_SumRepAdd_cont_sumRep
import Theorems.hex_be.hex_e6.Thm_GlobalTheory_SumRepAdd_dR_sum
import Theorems.hex_f3.hex_9c.Thm_GlobalTheory_SumRepAdd_pst_of_dR
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_0f.hex_74.Thm_GlobalTheory_Pst_SumParam_wdAt_sumRep
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.SumRepAdd
open Formalism.BasicNotions.Loc
variable (D : D7) (T : WDTie D.nd D.naut) (W : WDSide D T) (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ)
namespace GlobalTheory.SumRepAdd
theorem _root_.solution (hB : GlobalTheory.Published.DeRhamPotSemistable) {a b : ℕ} (ρ : G D.host.E D.nd.Om →* GL (Fin a) (Qbar l))
    (ρ' : G D.host.E D.nd.Om →* GL (Fin b) (Qbar l))
    (hρ : Continuous (fun g => ((ρ g : GL (Fin a) (Qbar l)) : Matrix (Fin a) (Fin a) (Qbar l))))
    (hρ' : Continuous (fun g => ((ρ' g : GL (Fin b) (Qbar l)) : Matrix (Fin b) (Fin b) (Qbar l))))
    (w : PlE D.host) (hw : w ∈ placesOver D.host.E l) (d₁ : W.IsdRW l ι ρ w) (d₂ : W.IsdRW l ι ρ' w) :
    W.wdOf l ι (Formalism.MainNotions.SumRepresentations.At.sumRep ρ ρ') w = D.naut.lpSum (W.wdOf l ι ρ w) (W.wdOf l ι ρ' w) := by
  have d₃ := (dR_sum D T W l ι ρ ρ' hρ hρ' w hw).2 ⟨d₁, d₂⟩
  have c₃ := cont_sumRep ρ ρ' hρ hρ'
  obtain ⟨p_power_smul_sub_sum, B1, j1, E1⟩ := W.above l ι ρ w hw
  obtain ⟨logJacobianTwoPoints, B2, j2, E2⟩ := W.above l ι ρ' w hw
  obtain ⟨ColumnLift, B3, j3, E3⟩ := W.above l ι (Formalism.MainNotions.SumRepresentations.At.sumRep ρ ρ') w hw
  have tie : Nonempty (LocTied l (D.loc l) (D.locA l)) := ⟨D.locT l⟩
  apply (T.e w).injective
  rw [T.sum, E1, E2, E3]
  have p31 := pst_of_dR D T W l ι hB _ c₃ w hw d₃ B1 j1
  have p33 := pst_of_dR D T W l ι hB _ c₃ w hw d₃ B3 j3
  have p11 := pst_of_dR D T W l ι hB _ hρ w hw d₁ B1 j1
  have p21 := pst_of_dR D T W l ι hB _ hρ' w hw d₂ B1 j1
  have p22 := pst_of_dR D T W l ι hB _ hρ' w hw d₂ B2 j2
  rw [wdAt_bridge l (D.loc l) (D.locA l) tie ι D.host.E D.nd.Om (D.nd.plOm.1 w) w _ _ B3 B1 (D.nd.plOm.2 w) j3 j1 (a + b) _
      (c₃.comp continuous_subtype_val) p33 p31,
    wdAt_bridge l (D.loc l) (D.locA l) tie ι D.host.E D.nd.Om (D.nd.plOm.1 w) w _ _ B2 B1 (D.nd.plOm.2 w) j2 j1 b _
      (hρ'.comp continuous_subtype_val) p22 p21]
  rw [GlobalTheory.Pst.resDec, comp_sumRep] at p31 ⊢
  exact wdAt_sumRep l (D.loc l) (D.locA l) tie ι D.host.E D.nd.Om (D.nd.plOm.1 w) w _ B1 (D.nd.plOm.2 w) j1 a b _ _ p11 p21 p31
end GlobalTheory.SumRepAdd
