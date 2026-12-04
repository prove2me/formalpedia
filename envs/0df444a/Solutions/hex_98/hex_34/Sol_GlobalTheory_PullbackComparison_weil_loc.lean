-- Prove2me | solution 1 for GlobalTheory.PullbackComparison.weil_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:10:52.796893+00:00
-- url     : https://prove2.me/submissions/f7e6a656-5589-460b-b003-c8c806491f03

import Mathlib
import Definitions.hex_9c.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ConstC
import Definitions.hex_2f.hex_7b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocJEqMeas
import Definitions.hex_7a.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotMeas
import Definitions.hex_b6.hex_f0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RowsBij
import Definitions.hex_70.hex_95.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselFrame
import Definitions.hex_ce.hex_76.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BaseOfCore
import Definitions.hex_a9.hex_14.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_Choice
import Definitions.hex_28.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EquivPf
import Definitions.hex_ea.hex_21.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WuDecayAll
import Definitions.hex_d4.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalHaarMeasuresPullbackRealGroup
import Theorems.hex_47.hex_82.Thm_GlobalTheory_PullbackComparison_eM_emb
import Theorems.hex_87.hex_6b.Thm_GlobalTheory_PullbackComparison_eM_mul
import Theorems.hex_58.hex_d9.Thm_GlobalTheory_PullbackComparison_eM_inv
import Theorems.hex_1a.hex_96.Thm_GlobalTheory_PullbackComparison_eM_eq_smap
import Theorems.hex_0b.hex_e3.Thm_GlobalTheory_PullbackComparison_eM_smap
import Theorems.hex_11.hex_d3.Thm_GlobalTheory_PullbackComparison_map_muL
import Theorems.hex_3e.hex_e6.Thm_GlobalTheory_PullbackComparison_map_nuL
import Theorems.hex_f2.hex_cf.Thm_GlobalTheory_PullbackComparison_conjM_meas
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_c9.hex_45.Thm_Formalism_L2_SG_Pf_Choice_measurable_mulF
import Theorems.hex_77.hex_e4.Thm_Formalism_L2_SG_Pf_LocJEq_smap_measEmb
import Theorems.hex_9c.hex_78.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_comap
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_55.hex_7d.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdHom_comp_e56caf253ac3
import Theorems.hex_a8.hex_91.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdNice_comp_05c907947cd1
import Theorems.hex_f2.hex_83.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdPin_comp_f04e52f7cbd6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf
open GlobalTheory GlobalTheory.PullbackComparison
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} (C : Choice X 1) {Y : Full X} {u : D.what₂.Word} (t : GlobalTheory.TypeAsm.GT Y u)
  (τ : D.what₂.Tau)
namespace GlobalTheory.PullbackComparison
theorem _root_.solution {μτ ντ : Measure (Formalism.QuantumDeterminants.Mt D.R.k D.R.rS)}
    (hH : IsHaarOn (Rset D.R.k D.R.rS (GlobalTheory.TypeAsm.gamT C t τ)⁻¹) μτ)
    (hC : ντ {x | Matrix.of x ∉ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk D.R.k D.R.rS)} = 0)
    (hQ : IsQuotMeas (muGB X (C.Q τ) (C.Qi τ) τ) (μτ.map (Formalism.QuantumDeterminants.conjM (GlobalTheory.TypeAsm.gamT C t τ)⁻¹)) ντ)
    (f : Formalism.REAL.UJ (X.B.I.ε (vOf X τ)) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f x ∂(Formalism.REAL.muG (X.B.I.ε (vOf X τ))) =
      ∫⁻ z, ∫⁻ a, f (a * z) ∂(μτ.comap (eM C τ))
        ∂(ντ.comap (Formalism.L2.SG.Pf.LocJEq.Smap C τ (t.pt.1 (vOf X τ)))) := by
  set γ := t.pt.1 (vOf X τ) with hγ
  set S := Formalism.L2.SG.Pf.LocJEq.Smap C τ γ with hSdef
  have hS : MeasurableEmbedding S := Formalism.L2.SG.Pf.LocJEq.smap_measEmb C τ γ
  have he := eM_emb C τ
  set F : Formalism.QuantumDeterminants.Mt D.R.k D.R.rS → ℝ≥0∞ := Function.extend S f 0 with hFdef
  have hFm : Measurable F := hS.measurable_extend hf measurable_const
  have hFS : ∀ z, F (S z) = f z := fun z => hS.injective.extend_apply f 0 z
  have h1 : ∫⁻ x, f x ∂(Formalism.REAL.muG (X.B.I.ε (vOf X τ))) = ∫⁻ x, F x ∂(muGB X (C.Q τ) (C.Qi τ) τ) := by
    have hG : muGB X (C.Q τ) (C.Qi τ) τ = (Formalism.REAL.muG (X.B.I.ε (vOf X τ))).map (eM C τ) := rfl
    rw [hG, he.lintegral_map]
    have e1 : ∀ g, F (eM C τ g) = f (γ * g * cY C τ) := fun g => by rw [eM_eq_smap C τ γ g, hFS]
    simp_rw [e1]
    rw [lintegral_mul_left_eq_self (fun g => f (g * cY C τ)) γ, lintegral_mul_right_eq_self f (cY C τ)]
  rw [h1, hQ F hFm]
  conv_lhs => rw [← map_nuL C t τ hC]
  rw [hS.lintegral_map]
  refine lintegral_congr fun z => ?_
  have hin : Measurable fun s : Formalism.QuantumDeterminants.Mt D.R.k D.R.rS =>
      F (fun i j => (Matrix.of s * Matrix.of (S z)) i j) :=
    hFm.comp ((Formalism.L2.SG.Pf.Choice.measurable_mulF (k := D.R.k) (r := D.R.rS)).comp
      (measurable_id.prodMk measurable_const))
  rw [lintegral_map hin (conjM_meas D.R.k D.R.rS _)]
  conv_lhs => rw [← map_muL C t τ hH]
  rw [he.lintegral_map]
  refine lintegral_congr fun a => ?_
  have hg : GlobalTheory.TypeAsm.gamT C t τ = Matrix.of (eM C τ γ) := rfl
  have e1 : Matrix.of (Formalism.QuantumDeterminants.conjM (GlobalTheory.TypeAsm.gamT C t τ)⁻¹ (eM C τ a)) = Matrix.of (eM C τ (γ⁻¹ * a * γ)) := by
    show (GlobalTheory.TypeAsm.gamT C t τ)⁻¹ * Matrix.of (eM C τ a) * ((GlobalTheory.TypeAsm.gamT C t τ)⁻¹)⁻¹ = _
    rw [hg, eM_inv, eM_inv, inv_inv, eM_mul, eM_mul]
    rfl
  have e2 : (fun i j => (Matrix.of (Formalism.QuantumDeterminants.conjM (GlobalTheory.TypeAsm.gamT C t τ)⁻¹ (eM C τ a)) * Matrix.of (S z)) i j :
      Formalism.QuantumDeterminants.Mt D.R.k D.R.rS) = S (a * z) := by
    rw [e1, eM_smap, show γ * (γ⁻¹ * a * γ) * γ⁻¹ * z = a * z by group]
    rfl
  rw [e2, hFS]
end GlobalTheory.PullbackComparison
