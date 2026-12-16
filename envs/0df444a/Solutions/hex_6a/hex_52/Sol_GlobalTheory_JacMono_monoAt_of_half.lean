-- Prove2me | solution 1 for GlobalTheory.JacMono.monoAt_of_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T04:24:47.092274+00:00
-- url     : https://prove2.me/submissions/6c635624-58a9-47ac-a458-32afeda0f655

import Mathlib
import Definitions.hex_5b.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SymRead
import Definitions.hex_8e.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevTrue
import Definitions.hex_98.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RatioOKOfRootOfUnity
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_a0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualSplitComponentIsLatticeStabilizerEq
import Definitions.hex_c4.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticeAtPlaceSplitsHyperbolicPlusCore
import Definitions.hex_22.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSelfDualLatticeAtPlaceLatticeCompletion
import Definitions.hex_18.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSplitPointWeilCharConductorOneOfUnits
import Definitions.hex_b5.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MonoAtOfJacFrame
import Theorems.hex_ae.hex_6e.Thm_GlobalTheory_JacMono_conj_herm
import Theorems.hex_75.hex_2f.Thm_GlobalTheory_JacMono_herm_smul_right
import Theorems.hex_66.hex_c4.Thm_GlobalTheory_JacMono_line_eps
import Theorems.hex_79.hex_04.Thm_GlobalTheory_JacMono_line_mem
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_b9.hex_f4.Thm_Formalism_FourierDecayAlt_P_B2x4_herm_smul_right
import Theorems.hex_88.hex_d6.Thm_Formalism_FourierDecayAlt_P_B2x6_herm_smul_right
import Theorems.hex_f8.hex_3a.Thm_Formalism_FourierDecayAlt_P_B2x7_herm_smul_right
import Theorems.hex_b5.hex_08.Thm_Formalism_FourierDecayAlt_P_B2x8_herm_smul_right
import Theorems.hex_f0.hex_12.Thm_Formalism_FourierDecayAlt_P_HermitianProjections_herm_smul_right
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_84.hex_19.Thm_Formalism_FourierDecayAlt_P_SettingConstruction_herm_smul_right
import Theorems.hex_cd.hex_53.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_smul_right
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_0e.hex_9e.Thm_Formalism_L2_Th1_F_OperatorUThetaLemmas_conj_herm
import Theorems.hex_50.hex_af.Thm_Formalism_MainNotions_S_Pv_Frames_herm_smul_right
import Theorems.hex_8e.hex_57.Thm_Formalism_NG_IdemLiftAlt_mul_mem_left
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_1d.hex_a5.Thm_GlobalTheory_FinPl_FrameLat_latV_supp
import Theorems.hex_9e.hex_05.Thm_GlobalTheory_IwaDecomp_adelicHermitianForm_wittCoreInclusion_left
import Theorems.hex_ff.hex_82.Thm_GlobalTheory_IwaDecomp_decomp_vec
import Theorems.hex_51.hex_7b.Thm_GlobalTheory_IwaDecomp_hermAt_smul_left
import Theorems.hex_61.hex_b1.Thm_GlobalTheory_IwaDecomp_mulVec_eq_sum_colMul
import Theorems.hex_b4.hex_58.Thm_GlobalTheory_IwaPlace_LocSD_isSDAt_latV
import Theorems.hex_22.hex_01.Thm_GlobalTheory_IwaPlace_mulVec_mem_idAt
import Theorems.hex_9a.hex_bd.Thm_PI_ET_HornW_conj_herm
import Theorems.hex_bb.hex_60.Thm_PI_PolynomialProperness_CoreW_herm_smul_right
import Theorems.hex_27.hex_7d.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_herm_smul_right
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.RootEx GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.SplitWeil GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.LocMod GlobalTheory.MiS GlobalTheory.MiTop GlobalTheory.Fam ValuativeRel
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (latV MonoAt idAt intAt colMul Lat SplitPt Pl)
open GlobalTheory.IwaPlace GlobalTheory.IwaDecomp GlobalTheory.FinPl.FrameLat
noncomputable section
open GlobalTheory GlobalTheory.JacMono
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable (q : SplitPt D k)
variable {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ) {L : Lat S} {L₀ : Lat S₀}
namespace GlobalTheory.JacMono
theorem _root_.solution (hL : IsSelfDualC S L) (hL₀ : IsSelfDualC S₀ L₀)
    (hp : ∀ x ∈ latV S L (· = q.v), (∀ i, q.e * (d.pX *ᵥ x) i ∈ intAt D (· = q.v)) ∧
      (∀ i, q.e * (d.pY *ᵥ x) i ∈ intAt D (· = q.v)) ∧ q.e • (d.p0 *ᵥ x) ∈ latV S₀ L₀ (· = q.v))
    (hX : ∀ i, colMul d.jX i q.e ∈ latV S L (· = q.v)) (hY : ∀ i, colMul d.jY i q.e ∈ latV S L (· = q.v))
    (h0 : ∀ w ∈ latV S₀ L₀ (· = q.v), q.e • (d.j0 *ᵥ w) ∈ latV S L (· = q.v)) : MonoAt d L L₀ q.v := by
  have sd := (LocSD.isSDAt_latV D S L q.v hL).2.2
  have sd₀ := (LocSD.isSDAt_latV D S₀ L₀ q.v hL₀).2.2
  have hX' : ∀ i, colMul d.jX i (q.e + cA D q.e) ∈ latV S L (· = q.v) := fun i =>
    line_eps q hL d.jX i (hX i) fun x hx => by rw [← d.pY_eq]; exact (hp x hx).2.1 i
  have hY' : ∀ i, colMul d.jY i (q.e + cA D q.e) ∈ latV S L (· = q.v) := fun i =>
    line_eps q hL d.jY i (hY i) fun x hx => by rw [← d.pX_eq]; exact (hp x hx).1 i
  have h0' : ∀ w ∈ latV S₀ L₀ (· = q.v), d.j0 *ᵥ w ∈ latV S L (· = q.v) := by
    intro w hw
    have hs : ∀ r, (d.j0 *ᵥ w) r ∈ idAt D (· = q.v) := mulVec_mem_idAt _ (latV_supp hw)
    have e1 : d.j0 *ᵥ w = q.e • (d.j0 *ᵥ w) + cA D q.e • (d.j0 *ᵥ w) := by
      funext r
      rw [← add_smul, Pi.smul_apply, smul_eq_mul, (idem_iff q _).1 (hs r)]
    rw [e1]
    refine add_mem (h0 w hw) ((sd (cA D q.e • (d.j0 *ᵥ w)) fun r => Ideal.mul_mem_left _ _ (hs r)).2 fun x hx => ?_)
    rw [hermAt_smul_left, adelicHermitianForm_wittCoreInclusion_left, ← herm_smul_right]
    exact (sd₀ w (latV_supp hw)).1 hw _ (hp x hx).2.2
  intro y
  constructor
  · intro hy
    refine ⟨fun i => ?_, fun i => ?_, ?_⟩
    · rw [d.pX_eq]; exact line_mem q hL _ _ i (hX' i) (hY' i) hy
    · rw [d.pY_eq]; exact line_mem q hL _ _ i (hY' i) (hX' i) hy
    · refine (sd₀ _ (mulVec_mem_idAt _ (latV_supp hy))).2 fun w hw => ?_
      rw [← conj_herm, ← adelicHermitianForm_wittCoreInclusion_left, conj_herm]
      exact (sd y (latV_supp hy)).1 hy _ (h0' w hw)
  · rintro ⟨h1, h2, h3⟩
    rw [decomp_vec d y, mulVec_eq_sum_colMul d.jX, mulVec_eq_sum_colMul d.jY]
    exact add_mem (add_mem (sum_mem fun i _ => h1 i) (h0' _ h3)) (sum_mem fun i _ => h2 i)
end GlobalTheory.JacMono
