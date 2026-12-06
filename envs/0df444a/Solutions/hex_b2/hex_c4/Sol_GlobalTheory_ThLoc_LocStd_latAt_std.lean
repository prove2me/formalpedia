-- Prove2me | solution 1 for GlobalTheory.ThLoc.LocStd.latAt_std
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:29:58.105355+00:00
-- url     : https://prove2.me/submissions/1e560fc3-ad5d-4310-b0b1-135c0d8f02c9

import Mathlib
import Definitions.hex_1e.hex_5c.Def_Formalism_LocalToGlobal_KernelLattices_KerStd
import Definitions.hex_3b.hex_91.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaZJetsThree
import Definitions.hex_85.hex_cc.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementIota
import Definitions.hex_42.hex_99.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_LocNormAmbOfOf
import Definitions.hex_35.hex_19.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_IsTorsionPointStandardCM
import Definitions.hex_0d.hex_85.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_SelfDualComap
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_74.hex_fe.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdOK
import Definitions.hex_73.hex_26.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_StdDataCmProof
import Definitions.hex_6a.hex_c9.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_MatrixFormFourfoldBlock
import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_70.hex_26.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_Th0CharMulOpUTh0HalfPeriodEq
import Definitions.hex_02.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalNormalisationIntertwinerPrimeIndexStatement
import Definitions.hex_9d.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CurveIdealBaseThetaVectorNormalisedEveryPlaceStatement
import Definitions.hex_39.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalNormalisationTensorPowersStatement
import Definitions.hex_e9.hex_05.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalNormalizationIntegralScalarStatement
import Definitions.hex_19.hex_10.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalisedThetaFamilyNormalisedAtStandardPrime
import Theorems.hex_ed.hex_65.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestC_chiFacUnit
import Theorems.hex_0e.hex_5b.Thm_Formalism_L2_Ker_Base_stdOK
import Theorems.hex_f5.hex_c9.Thm_Formalism_L2_Ker_Base_thMM_spec
import Theorems.hex_2b.hex_07.Thm_Formalism_L2_Ker_KS_Lat_eNat_laF
import Theorems.hex_bf.hex_fd.Thm_Formalism_L2_Ker_KS_Lat_isLat_laF
import Theorems.hex_aa.hex_e3.Thm_Formalism_L2_Ker_KS_Lat_odd_of_cmOK
import Theorems.hex_69.hex_8e.Thm_Formalism_L2_Ker_KS_Lat_posDef_hSc
import Theorems.hex_f4.hex_46.Thm_Formalism_L2_Ker_KS_Lat_sc_pos
import Theorems.hex_56.hex_3a.Thm_Formalism_L2_Ker_KS_Lat_selfDual_laF
import Theorems.hex_c1.hex_dc.Thm_Formalism_L2_Ker_KS_Lat_theta_laF
import Theorems.hex_57.hex_6e.Thm_Formalism_L2_Ker_KS_cmBase_isCm
import Theorems.hex_bd.hex_53.Thm_Formalism_L2_Ker_KS_eNat_reBase
import Theorems.hex_ac.hex_b8.Thm_Formalism_L2_Ker_KS_half_period_unique_CM
import Theorems.hex_af.hex_08.Thm_Formalism_L2_Ker_KS_locNorm_thF_of
import Theorems.hex_92.hex_c3.Thm_Formalism_L2_Ker_KS_selfDual_pb
import Theorems.hex_60.hex_0b.Thm_Formalism_L2_Ker_KS_th_pb
import Theorems.hex_b1.hex_7a.Thm_GlobalTheory_T_curveIdeal_baseThetaVector_normalised_every_place
import Theorems.hex_fc.hex_6d.Thm_GlobalTheory_T_localNormalisation_intertwiner_prime_index
import Theorems.hex_9a.hex_ab.Thm_GlobalTheory_T_localNormalisation_tensorPowers
import Theorems.hex_be.hex_59.Thm_GlobalTheory_T_localNormalization_integral_scalar
import Theorems.hex_7f.hex_1e.Thm_GlobalTheory_ThLoc_LocStd_alphaQ_reix
import Theorems.hex_e5.hex_7a.Thm_GlobalTheory_ThLoc_LocStd_hOne_reix
import Theorems.hex_2d.hex_0e.Thm_GlobalTheory_ThLoc_LocStd_locNorm_reix
import Theorems.hex_32.hex_48.Thm_GlobalTheory_ThLoc_LocStd_matH_reix
import Theorems.hex_3c.hex_65.Thm_GlobalTheory_ThLoc_LocStd_selfDual_lamM
import Theorems.hex_92.hex_4f.Thm_GlobalTheory_ThLoc_LocStd_stable_lamM
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open scoped BigOperators
open NumberField Formalism.BasicNotions Classical
namespace Formalism.L2.Ker.KS
open Formalism.MainNotions Formalism.L2.Col
open Formalism.L2.Th1.H (cmL CmOK kernel4 F0 stdLat alphaQ)
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
section Re
open Formalism.L2.Th1.F (cmTheta)
variable (B : Base D cc δ) (a₀ : ℕ) (b₀ c₀ : ℤ) (ha : 0 < a₀) (hd : 0 < D.host.d) (lam : ℂ) (hlam : lam ≠ 0)
end Re
end Formalism.L2.Ker.KS
end
end
section
noncomputable section
open scoped BigOperators
open NumberField Formalism.BasicNotions Classical
namespace Formalism.L2.Ker.KS
open Formalism.MainNotions Formalism.L2.Col
open Formalism.L2.Th1.H (cmL CmOK kernel4 F0 stdLat alphaQ)
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
section Re
open Formalism.L2.Th1.F (cmTheta)
variable (B : Base D cc δ) (a₀ : ℕ) (b₀ c₀ : ℤ) (ha : 0 < a₀) (hd : 0 < D.host.d) (lam : ℂ) (hlam : lam ≠ 0)
end Re
end Formalism.L2.Ker.KS
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Classical
open Formalism.L2.Th1.H (cmL CmOK matH IsIsom taylorMv)
open Formalism.L2.Th1.GD (LocNorm InMul frameM thetaLin)
open Formalism.L2.Th1.E (IntCurve curveL Unif)
noncomputable section
open scoped BigOperators ComplexConjugate
open GlobalTheory GlobalTheory.ThLoc GlobalTheory.ThLoc.LocStd
open Formalism.L2.Th1.H (Sesq IsSelfDual IsHerm dualLat altE Th alphaQ blk4 pow4 slice imgLat)
open Formalism.L2.Th1.F (cmTheta)
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
theorem solution : ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ), TaylorLogMetric.IsCurveIdeal D cc → TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ → ∀ (B : Base D cc δ) (χ : TaylorLogMetric.IdE D → ℂ), TaylorLogMetric.IsChi D χ → ∀ (X : Fields) (s : Seam D X), s.Ok → ∀ (a₀ : ℕ) (b₀ c₀ : ℤ) (ha : 0 < a₀) (hd : 0 < D.host.d) (lam : ℂ) (hlam : lam ≠ 0), CmOK a₀ b₀ c₀ D.host.d → (cmL a₀ b₀ D.host.d ha hd lam hlam).lattice.toAddSubgroup = TaylorLogMetric.lamOf D cc δ → ∀ (N N' : ℕ) (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)), TaylorLogMetric.admitted D N N' L L' → ∀ (p : ℕ) [Fact p.Prime] (ι : ℂ ≃+* ℂ_[p]), TaylorLogMetric.EqAt D p (StandardLatticesGL3.stdL D N) L → TaylorLogMetric.EqAt D p (StandardLatticesGL3.stdL D N') L' → GlobalTheory.ThLoc.LatAt a₀ b₀ c₀ D.host.d ha hd lam hlam (Formalism.L2.AlgTh.hSc X.Tau N N' (TaylorLogMetric.area (TaylorLogMetric.lamOf D cc δ))⁻¹) (s.laF B.tor L L') (fun z => B.eNat χ N N' L L' (s.flatV N N' z)) p ι := by
  intro D cc δ hcc hδ B χ hχ X s hok a₀ b₀ c₀ ha hd lam hlam hcm hl N N' L L' hA p _ ι hL hL'
  have hb : Odd b₀ := Formalism.L2.Ker.KS.Lat.odd_of_cmOK hcm
  set B' := Formalism.L2.Ker.KS.cmBase B a₀ b₀ c₀ ha hd lam hlam hcm hl with hB'

  have hω : (B.ω₀ - lam * a₀) / 2 ∈ (cmL a₀ b₀ D.host.d ha hd lam hlam).lattice := by
    have e : (1 - Complex.I * (Real.sqrt D.host.d : ℂ)) / 2 = 1 - cmTheta 1 D.host.d := by
      rw [Formalism.L2.Ker.KS.theta_val']; ring
    have h := Formalism.L2.Ker.KS.half_period_unique_CM a₀ b₀ c₀ D.host.d ha hd lam hlam hcm (B.ω₀ / 2)
      ((Formalism.L2.Ker.KS.mem_lam_iff a₀ b₀ ha hd lam hlam hl _).1 B.t0.1)
      (by rw [← Formalism.L2.Ker.KS.mem_lam_iff a₀ b₀ ha hd lam hlam hl, Formalism.L2.Ker.KS.theta_val']; exact B.t0.2.1)
      (by rw [← Formalism.L2.Ker.KS.mem_lam_iff a₀ b₀ ha hd lam hlam hl, ← e]; exact B.t0.2.2)
    have e2 : (B.ω₀ - lam * a₀) / 2 = B.ω₀ / 2 - lam * a₀ / 2 := by ring
    rw [e2]
    exact h
  have hE : B.eNat χ = B'.eNat χ := Formalism.L2.Ker.KS.eNat_reBase B _ hl _ _ hω χ
  have hT : B'.tor = B.tor := rfl

  have hH : ∀ x y, matH (hOne B'.L X.Tau) x y = matH (hOne B'.L D.what₂.Tau) (reixE s.iT x) (reixE s.iT y) :=
    matH_reix s.iT _ _ (hOne_reix s B'.L)
  have hSDM : IsSelfDual (matH (hOne B'.L X.Tau)) (Formalism.L2.Ker.KS.lamM' s B') :=
    Formalism.L2.Ker.KS.selfDual_pb (reixE s.iT) _ _ hH (selfDual_lamM B' hcc hδ)
  have hStM : ∀ x ∈ Formalism.L2.Ker.KS.lamM' s B', cmTheta b₀ D.host.d • x ∈ Formalism.L2.Ker.KS.lamM' s B' := by
    intro x hx
    show reixE s.iT (cmTheta b₀ D.host.d • x) ∈ B'.lamM
    rw [map_smul]
    exact stable_lamM B' b₀ hb _ hx
  have hThM : Formalism.L2.Ker.KS.thM' s B' ∈ Th (matH (hOne B'.L X.Tau))
      (alphaQ (Real.sqrt D.host.d / 2) (matH (hOne B'.L X.Tau))) (Formalism.L2.Ker.KS.lamM' s B') :=
    Formalism.L2.Ker.KS.th_pb (reixE s.iT) _ _ hH (fun x _ => alphaQ_reix s B'.L _ x)
      (B'.thMM_spec (B'.stdOK hcc hδ)).1
  have hMM0 := GlobalTheory.T.curveIdeal_baseThetaVector_normalised_every_place D cc δ hcc hδ B' a₀ b₀ c₀ ha hd lam hlam hcm
    (Formalism.L2.Ker.KS.cmBase_isCm B a₀ b₀ c₀ ha hd lam hlam hcm hl) p ι
  have hMM : LocNorm a₀ b₀ D.host.d ha hd lam hlam (hOne B'.L X.Tau) (Formalism.L2.Ker.KS.lamM' s B')
      (Formalism.L2.Ker.KS.thM' s B') p ι :=
    locNorm_reix s.iT a₀ b₀ c₀ D.host.d ha hd lam hlam hcm _ _ (hOne_reix s B'.L) _ (selfDual_lamM B' hcc hδ)
      (stable_lamM B' b₀ hb) _ p ι hMM0

  have hχu : ‖ι (Base.chiFac χ N N' L L')‖ ≤ 1 := by
    let lm : TaylorLogMetric.Qbar →+* ℂ_[p] := (ι : ℂ →+* ℂ_[p]).comp (TaylorLogMetric.Qbar).val.toRingHom
    obtain ⟨h1, h2⟩ := Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.chiFacUnit χ hχ p lm N N' L L' hA hL hL'
    have e : TaylorLogMetric.lamC lm (Base.chiFac χ N N' L L') = ι (Base.chiFac χ N N' L L') := by
      simp only [TaylorLogMetric.lamC, dif_pos h1]
      rfl
    rw [← e, h2]
  have key := Formalism.L2.Ker.KS.locNorm_thF_of s B' GlobalTheory.T.localNormalization_integral_scalar GlobalTheory.T.localNormalisation_tensorPowers GlobalTheory.T.localNormalisation_intertwiner_prime_index χ a₀ b₀ c₀ ha hd lam hlam p ι
    hcc hδ hcm hSDM hStM hThM hMM (Formalism.L2.Ker.KS.Lat.posDef_hSc (Formalism.L2.Ker.KS.Lat.sc_pos B) N N')
    (fun L L' h => Formalism.L2.Ker.KS.Lat.isLat_laF s B' hcc hδ h)
    (fun L L' h x hx => Formalism.L2.Ker.KS.Lat.theta_laF s B' hb hx) hA hL hL' hχu
  rw [← hE, hT] at key
  exact ⟨hcm, Formalism.L2.Ker.KS.Lat.selfDual_laF s B hcc hδ hA, fun x hx => Formalism.L2.Ker.KS.Lat.theta_laF s B hb hx,
    Formalism.L2.Ker.KS.Lat.eNat_laF s B hcc hδ χ hA, key⟩
