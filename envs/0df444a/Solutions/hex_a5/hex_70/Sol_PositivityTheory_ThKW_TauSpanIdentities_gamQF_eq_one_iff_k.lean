-- Prove2me | solution 1 for PositivityTheory.ThKW.TauSpanIdentities.gamQF_eq_one_iff_k
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:49:34.608921+00:00
-- url     : https://prove2.me/submissions/51abb4e8-80ec-49a9-b6d4-0790aeeea0dc

import Definitions.hex_ce.hex_c1.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_SpanInfRatF
import Definitions.hex_98.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_SplitStab
import Definitions.hex_28.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_IsLatRepL
import Definitions.hex_97.hex_23.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_RedWpAutDef
import Definitions.hex_28.hex_18.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_ArchimedeanChartThetaEquivariant
import Definitions.hex_f0.hex_7e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_ActOFIotaVFEqIotaVFMulVec
import Definitions.hex_54.hex_f1.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SpanInfRatFK
import Theorems.hex_ed.hex_fe.Thm_PositivityTheory_ThKW_TauSpanIdentities_piWF_ratWF_k
import Theorems.hex_25.hex_8f.Thm_PositivityTheory_ThKW_TauSpanIdentities_beta_iota_right_k
import Theorems.hex_a6.hex_19.Thm_PositivityTheory_ThKW_TauSpanIdentities_psi_rat_k
import Theorems.hex_32.hex_4f.Thm_GlobalTheory_HeisDerivCM_symplOHF_add_left
import Theorems.hex_72.hex_dc.Thm_GlobalTheory_HeisDerivCM_symplOHF_add_right
import Theorems.hex_9d.hex_be.Thm_GlobalTheory_HeisKeepF_symplOHF_add_left
import Theorems.hex_92.hex_dd.Thm_GlobalTheory_HeisKeepF_symplOHF_add_right
import Theorems.hex_3a.hex_63.Thm_GlobalTheory_HeisLineDiffF_symplOHF_add_right
import Theorems.hex_8e.hex_97.Thm_GlobalTheory_HeisLineF_symplOHF_add_left
import Theorems.hex_15.hex_74.Thm_GlobalTheory_HeisLineF_symplOHF_add_right
import Theorems.hex_eb.hex_64.Thm_GlobalTheory_HeisThetaF_symplOHF_add_left
import Theorems.hex_d9.hex_e3.Thm_GlobalTheory_HeisThetaF_symplOHF_add_right
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_10.hex_e9.Thm_GlobalTheory_RealWeilF_real_iotaVF
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_f7.hex_5e.Thm_GlobalTheory_T_halvedSymplecticForm_finite_real_orthogonal
import Theorems.hex_fd.hex_17.Thm_GlobalTheory_ThetaLineSmoothF_symplOHF_add_left
import Theorems.hex_f5.hex_55.Thm_GlobalTheory_ThetaLineSmoothF_symplOHF_add_right
import Theorems.hex_e1.hex_aa.Thm_PositivityTheory_ThKW_TauSpanIdentities_finIdem_add_iota
import Theorems.hex_21.hex_22.Thm_PositivityTheory_ThKW_TauSpanIdentities_piWF_iotaVF
import Theorems.hex_93.hex_fb.Thm_PositivityTheory_ThKW_TauSpanIdentities_symplOF_eq_add
import Theorems.hex_74.hex_66.Thm_PositivityTheory_ThKW_finIdem_add_iota
import Theorems.hex_ee.hex_01.Thm_PositivityTheory_ThKW_piWF_iotaVF


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open scoped TensorProduct Matrix Topology Kronecker ComplexOrder Classical
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF MeasureTheory GlobalTheory.FinWeil GlobalTheory.FinLatF GlobalTheory.RealWeilF GlobalTheory.WeilPartsF
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.TauSpanIdentities
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {B : Base F E} {nS nT : ℕ} {JS : Matrix (Fin nS) (Fin nS) E} {JT : Matrix (Fin nT) (Fin nT) E}
  {ξ₀ : E} {θ : InfinitePlace F → (Ainf F ⊗[F] E →+* ℂ)} {ι : (InfinitePlace F → ℂ) →+ AEF F E}
namespace PositivityTheory.ThKW.TauSpanIdentities
theorem _root_.solution (C : _root_.PositivityTheory.ThKW.Ctx_k σ B JS JT ξ₀ θ ι) (x y : Matrix (Fin nT) (Fin nS) E) :
    gamQF σ JS JT ξ₀ B.ψ x y = 1 ↔
      ∃ z : ℤ, omV (HMF JS JT ξ₀ (tauB B)) (infRatF (tauB B) x) (infRatF (tauB B) y) = z := by
  have hx : ratWF (F := F) x = finIdem F E • ratWF (F := F) x + iotaVF ι (infRatF (tauB B) x) := by
    have := finIdem_add_iota C.chart (ratWF (F := F) x); rwa [_root_.PositivityTheory.ThKW.TauSpanIdentities.piWF_ratWF_k C] at this
  have hy : ratWF (F := F) y = finIdem F E • ratWF (F := F) y + iotaVF ι (infRatF (tauB B) y) := by
    have := finIdem_add_iota C.chart (ratWF (F := F) y); rwa [_root_.PositivityTheory.ThKW.TauSpanIdentities.piWF_ratWF_k C] at this
  have cross : ∀ (a : WOF F E nS nT) (b : IxF F nS nT → ℂ), a.map (infPartF F E) = 0 →
      symplOHF σ JS JT ξ₀ a (iotaVF ι b) = 0 ∧ symplOHF σ JS JT ξ₀ (iotaVF ι b) a = 0 :=
    fun a b ha => GlobalTheory.T.halvedSymplecticForm_finite_real_orthogonal F E σ nS nT JS JT ξ₀ a (iotaVF ι b) ha (real_iotaVF C.chart b)
  have hr := _root_.PositivityTheory.ThKW.TauSpanIdentities.psi_rat_k C x y
  rw [hx, hy, GlobalTheory.RealWeilF.symplOHF_add_left, GlobalTheory.RealWeilF.symplOHF_add_right, GlobalTheory.RealWeilF.symplOHF_add_right,
    (cross _ _ (finIdem_smul_fin _)).1, (cross _ _ (finIdem_smul_fin _)).2, add_zero, zero_add,
    AddChar.map_add_eq_mul, _root_.PositivityTheory.ThKW.TauSpanIdentities.beta_iota_right_k C, piWF_iotaVF C.chart] at hr
  set om := omV (HMF JS JT ξ₀ (tauB B)) (infRatF (tauB B) x) (infRatF (tauB B) y)
  set P := B.ψ (symplOHF σ JS JT ξ₀ (finIdem F E • ratWF (F := F) x) (finIdem F E • ratWF (F := F) y))
  have hg : gamQF σ JS JT ξ₀ B.ψ x y = P * P := by
    show B.ψ (symplOF σ JS JT ξ₀ (finIdem F E • ratWF (F := F) x) (finIdem F E • ratWF (F := F) y)) = _
    rw [symplOF_eq_add, AddChar.map_add_eq_mul]
  have hP : P = Complex.exp (Real.pi * Complex.I * (om : ℂ)) := by
    calc P = P * (Complex.exp (-(Real.pi * Complex.I) * (om : ℂ)) * Complex.exp (Real.pi * Complex.I * (om : ℂ))) := by
          rw [← Complex.exp_add, show -(Real.pi * Complex.I) * (om : ℂ) + Real.pi * Complex.I * (om : ℂ) = 0 by ring,
            Complex.exp_zero, mul_one]
      _ = _ := by rw [← mul_assoc, hr, one_mul]
  rw [hg, hP, ← Complex.exp_add, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hpi : (2 : ℂ) * (Real.pi * Complex.I) ≠ 0 :=
      mul_ne_zero two_ne_zero (mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero)
    have : (om : ℂ) = (n : ℂ) := by
      apply mul_left_cancel₀ hpi
      linear_combination hn
    exact_mod_cast this
  · rintro ⟨n, hn⟩
    exact ⟨n, by rw [hn]; push_cast; ring⟩
end PositivityTheory.ThKW.TauSpanIdentities
