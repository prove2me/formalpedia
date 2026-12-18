-- Prove2me | solution 1 for GlobalTheory.LevPrimeAll.lawLevelPrime_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T02:44:04.673484+00:00
-- url     : https://prove2.me/submissions/23305c93-33d3-4290-9d90-207fc8682e70

import Mathlib
import Definitions.hex_55.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SmallPair
import Definitions.hex_0e.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawLevelPrimeLawDoubleStepStatement
import Definitions.hex_b8.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelPrimeLawLastTwoStepsAllTuplesStatement
import Definitions.hex_42.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RamifiedOperatorsBijectiveAtPlaces
import Definitions.hex_9f.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeesawLevelPrimeLawAllTuples
import Theorems.hex_d2.hex_ad.Thm_GlobalTheory_LevPrimeAll_ram_S
import Theorems.hex_56.hex_b1.Thm_GlobalTheory_LevPrimeAll_exists_choice
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_d3.hex_6e.Thm_Formalism_FG_FormalGroupCoefficients_inj
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_25.hex_98.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Side_inj
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_04.hex_59.Thm_Formalism_IndefR_FWT_OMDat_exists_choice
import Theorems.hex_dd.hex_a1.Thm_Formalism_L2_Th1_D_FormalExponential_inj
import Theorems.hex_ad.hex_98.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_inj
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_23.hex_a5.Thm_GlobalTheory_Mem_Col2_Reads_inj
import Theorems.hex_75.hex_66.Thm_GlobalTheory_SymLiftFrame_exists_choice
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel IsLocalRing GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw GlobalTheory.FinPl
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LevPrimeAll
variable {D : D7}
namespace GlobalTheory.LevPrimeAll
theorem _root_.solution : ∀ D : D7, GlobalTheory.SeeSaw.TOfShape D := by
  intro D c v k _ _ _ _ ι o hc hv hS
  choose ε op r e hr hop Hm Hl using exists_choice c v k ι o hc hv hS
  refine ⟨ε, op, r, e, hr, ?_, fun t w ht hW hU hK hT => ⟨?_, ?_⟩⟩
  · refine ⟨hv.disj, hv.sd, hv.sdT, hv.b, hv.bT, hv.Ψ, hv.ΨT, hv.JG, hv.atG, fun j => ⟨(hv.atT j).1, hop j⟩, fun j φ hφ => ?_⟩
    refine ⟨(hv.ram j φ hφ).1, ?_⟩
    change o.S ε j φ ∈ v.RamAd j
    change φ ∈ v.RamAd j at hφ
    rw [hS.ram j] at hφ ⊢
    exact ram_S o hS.pre.inj ε j φ hφ
  · intro j σ h Ψ₁ Ψ₂ h₁ h₂
    obtain ⟨H1, H2⟩ := Hm j σ h t ht hW hU Ψ₁ Ψ₂ h₁ h₂
    refine ⟨H1, fun d d' hd hd' φ hφ => ?_⟩
    rw [hT j (σ + 1) h]
    exact H2 d d' hd hd' φ (hS.ram j ▸ hφ)
  · intro j h Ψ₁ Ψ₂ h₁ h₂
    obtain ⟨H1, H2⟩ := Hl j h t ht hW hU hK Ψ₁ Ψ₂ h₁ h₂
    refine ⟨H1, fun d d' hd hd' φ hφ f hf _ => ?_⟩
    rw [hT j 0 h]
    exact H2 d d' hd hd' φ (hS.ram j ▸ hφ) f hf
end GlobalTheory.LevPrimeAll
