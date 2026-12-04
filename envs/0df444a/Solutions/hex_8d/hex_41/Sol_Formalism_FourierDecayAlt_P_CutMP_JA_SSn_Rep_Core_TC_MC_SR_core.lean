-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.MC.SR.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T13:14:46.85354+00:00
-- url     : https://prove2.me/submissions/b94e8c61-091a-4049-bc56-4ab5ceeff7c3

import Definitions.hex_81.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJATCModConst
import Definitions.hex_49.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSPointwise
import Definitions.hex_e6.hex_4d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LineScalingNorm_ConstantOneMemNonvanishing
import Theorems.hex_93.hex_aa.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_MC_SR_constant_one_mem_nonvanishing
import Theorems.hex_81.hex_0b.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_MC_SR_conj_back
import Theorems.hex_5f.hex_f0.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_MC_SR_conj_fwd
import Theorems.hex_31.hex_d5.Thm_Formalism_FourierDecayAlt_P_BigCellInversePair_uw_inv
import Theorems.hex_50.hex_b0.Thm_Formalism_FourierDecayAlt_P_CutBP_hsVec_norm_CinL
import Theorems.hex_a0.hex_1a.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_tz_TT
import Theorems.hex_bc.hex_c6.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_decomp
import Theorems.hex_0e.hex_6d.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_decomp
import Theorems.hex_87.hex_d2.Thm_Formalism_FourierDecayAlt_P_Dx2_VV_CinL_apply
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_HaarUniquenessConjugation_conj_back
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_4a.hex_40.Thm_Formalism_FourierDecayAlt_P_HermitianFormRankFour_decomp
import Theorems.hex_b2.hex_4a.Thm_Formalism_FourierDecayAlt_P_HermitianProjections_decomp
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_27.hex_c2.Thm_Formalism_FourierDecayAlt_P_LieBracketMultiplication_uw_inv
import Theorems.hex_cc.hex_c9.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_z_mem
import Theorems.hex_08.hex_bb.Thm_Formalism_FourierDecayAlt_P_MAx3_F_z_mem
import Theorems.hex_ff.hex_9f.Thm_Formalism_FourierDecayAlt_P_MatrixMultiplicationContinuity_uw_inv
import Theorems.hex_35.hex_ec.Thm_Formalism_FourierDecayAlt_P_Mx8_z_mem
import Theorems.hex_5c.hex_03.Thm_Formalism_FourierDecayAlt_P_NFRO_zeta_muZ
import Theorems.hex_ab.hex_56.Thm_Formalism_FourierDecayAlt_P_NFRadRedA_decomp
import Theorems.hex_fa.hex_e2.Thm_Formalism_FourierDecayAlt_P_NFRadRedA_mem_domR
import Theorems.hex_20.hex_68.Thm_Formalism_FourierDecayAlt_P_NFRadRedA_zeta_muZ
import Theorems.hex_bb.hex_10.Thm_Formalism_FourierDecayAlt_P_NFRadRedS_uw_inv_mul
import Theorems.hex_a6.hex_38.Thm_Formalism_FourierDecayAlt_P_NFRadRedS_uw_mul_inv
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_15.hex_71.Thm_Formalism_FourierDecayAlt_P_NFx2_decomp
import Theorems.hex_1e.hex_ce.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_decomp
import Theorems.hex_c6.hex_13.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_X0
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_71.hex_2b.Thm_Formalism_FourierDecayAlt_P_S3x8_decomp
import Theorems.hex_f0.hex_ad.Thm_Formalism_FourierDecayAlt_P_TheSecStab_theSection_csec
import Theorems.hex_3b.hex_27.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_ZOp_comp
import Theorems.hex_17.hex_d2.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uw_inv
import Theorems.hex_67.hex_81.Thm_P2M_PI_MirrorSection__uw_inv_20d23c57ffe1
import Theorems.hex_52.hex_12.Thm_PI_StabSplit_Alg_decomp
import Theorems.hex_e6.hex_97.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_c1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField
open scoped ComplexConjugate Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.MC Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.MC.SR
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.MC.SR
theorem _root_.solution (hC : AtCSec) (hM : LineMove) {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
    (P : M.Par) (Bs : B.RealPlaceData P.k P.r Wp Wq) (hk : 2 ≤ P.k) (X : Q.ActualOps P.k P.r Bs.z Bs.z' Bs.π Bs.π')
    (d : Q.NFData P (Q.Pr (Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π'))) (hA : ActHyp P Bs X d)
    (l : ℕ) (hl : l ∈ Finset.Icc 1 (P.k - 1)) (S : ℂ → ((Wq →L[ℂ] Wp) →L[ℂ] (Wq →L[ℂ] Wp)))
    (hS : IsSSPt P Bs d l S) (Pr : M.Ty P → (Fin (2 * P.r + P.k + 1) → ℂ) → (Wp →L[ℂ] Wp))
    (hPr : PRho.PRhoSpec P Bs.z Bs.π Pr) (π : M.Ty P) (ζ : ℂ) (hζ : ζ ∈ Gauge.GC.Ann P)
    (Xf : Wq →L[ℂ] Wp) (hXf : Xf ∈ Line P Bs Pr π ζ) :
    ‖B.hsVec (S ζ Xf)‖ ^ 2 = M.Nrm P l π * ‖B.hsVec Xf‖ ^ 2 ∧
      ∀ ρ : M.Ty P, M.Up P l π ρ → S ζ Xf ∈ Line P Bs Pr ρ ζ := by
  have hpl : Q.IsPlace P Bs.z Bs.z' Bs.π Bs.π' := hA.1
  have hz := Bs.z_mem
  have hz' := Bs.z'_mem
  have hTz : Tz P.k P.r Bs.z * Tz P.k P.r Bs.z' = P.TT := Gauge.GC.tz_TT P Bs hpl
  have hcs0 := Formalism.FourierDecayAlt.P.TheSecStab.theSection_csec (k := P.k) (r := P.r) (by omega) Bs.z_mem Bs.z'_mem
    Bs.T_pos Bs.T'_pos
  set μ0 := TheSec.theSection P.k P.r Bs.z Bs.z' with hμ0
  let Bs0 : B.RealPlaceData P.k P.r Wp Wq := { Bs with μsec := μ0, sec := hcs0.1 }
  have hq : ((c1 P.r, ζ) : (Fin P.r → ℂ) × ℂ) ∈ NF.QR P.k P.r Bs.z Bs.z' :=
    ⟨constant_one_mem_nonvanishing P.r, by rw [hTz]; exact hζ⟩
  have hdom := Formalism.FourierDecayAlt.P.NFRadRedA.mem_domR hz hz' Bs.sec hq
  have hdom0 := Formalism.FourierDecayAlt.P.NFRadRedA.mem_domR hz hz' hcs0.1 hq
  obtain ⟨h, hh, h', hh', he⟩ := Formalism.FourierDecayAlt.P.NFRadRedA.decomp Bs.k_pos hz hz' Bs.T_pos Bs.T'_pos hcs0.1
    hdom.2.1 hdom.2.2
  rw [Formalism.FourierDecayAlt.P.NFRadRedA.zeta_muZ hz hz' Bs.sec hq.2] at he
  change NF.muZ P.k P.r Bs.μsec ζ = h * NF.muZ P.k P.r μ0 ζ * h' at he
  change ((c1 P.r, NF.muZ P.k P.r μ0 ζ) : (Fin P.r → ℂ) × Q.Mx P.k P.r) ∈ Q.DomR P.k P.r Bs.z Bs.z' at hdom0
  have hhi := LieBracketMultiplication.uw_inv hh
  have hh'i := LieBracketMultiplication.uw_inv hh'
  have hback : NF.muZ P.k P.r μ0 ζ = h⁻¹ * NF.muZ P.k P.r Bs.μsec ζ * h'⁻¹ := by
    rw [he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Formalism.FourierDecayAlt.P.NFRadRedS.uw_inv_mul hh, Matrix.one_mul,
      Matrix.mul_assoc, Formalism.FourierDecayAlt.P.NFRadRedS.uw_mul_inv hh', Matrix.mul_one]
  set X0 := (Bs.π h⁻¹).comp (Xf.comp (Bs.π' h'⁻¹)) with hX0def
  have hX0 : X0 ∈ Line P Bs0 Pr π ζ :=
    hM Wp Wq P Bs0 Bs.μsec Bs.sec hpl ζ hζ h⁻¹ hhi h'⁻¹ hh'i hback Pr hPr π Xf hXf
  obtain ⟨Φ, hΦ, hN, hL⟩ := hC Wp Wq P Bs0 hk hcs0 X d hA l hl Pr hPr π ζ hζ X0 hX0
  have hΦf : (Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) (c1 P.r) (NF.muZ P.k P.r Bs.μsec ζ) = Xf := by
    rw [he, Φ.2.2.2 (c1 P.r, NF.muZ P.k P.r μ0 ζ) hdom0 h hh h' hh']
    change (Bs.π h).comp (((Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) (c1 P.r) (NF.muZ P.k P.r Bs0.μsec ζ)).comp (Bs.π' h')) = Xf
    rw [hΦ, hX0def]
    exact conj_fwd Bs hh hh' Xf
  set Y0 := ((((d.SS l).1 Φ : Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π') : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) (c1 P.r)
    (NF.muZ P.k P.r μ0 ζ)) with hY0def
  have hSv : S ζ Xf = (Bs.π h).comp (Y0.comp (Bs.π' h')) := by
    rw [← hΦf, ← hS Φ (c1 P.r) (constant_one_mem_nonvanishing P.r) ζ hζ, he]
    exact ((d.SS l).1 Φ).2.2.2 (c1 P.r, NF.muZ P.k P.r μ0 ζ) hdom0 h hh h' hh'
  have hnX : ‖B.hsVec X0‖ = ‖B.hsVec Xf‖ := Formalism.FourierDecayAlt.P.CutBP.hsVec_norm_CinL Bs hhi hh' Xf
  have hnY : ‖B.hsVec Y0‖ = ‖B.hsVec (S ζ Xf)‖ := by
    have e : Y0 = Dx2.VV.CinL Bs h⁻¹ h' (S ζ Xf) := by
      rw [Dx2.VV.CinL_apply, hSv]
      exact (conj_back Bs hh hh' Y0).symm
    rw [e]
    exact Formalism.FourierDecayAlt.P.CutBP.hsVec_norm_CinL Bs hhi hh' _
  refine ⟨?_, fun ρ hUp => ?_⟩
  · rw [← hnY, ← hnX]
    exact hN
  · rw [hSv]
    exact hM Wp Wq P Bs μ0 hcs0.1 hpl ζ hζ h hh h' hh' he Pr hPr ρ Y0 (hL ρ hUp)
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.MC.SR
