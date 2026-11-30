-- Prove2me | solution 1 for Formalism.L2.Th1.GD.TensStd_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:26:42.145178+00:00
-- url     : https://prove2.me/submissions/62ffc243-bd0a-4dbb-8867-dfb7a99b331b

import Definitions.hex_60.hex_2a.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementD
import Definitions.hex_0c.hex_90.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_KJoint
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_1e.hex_b5.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated
import Definitions.hex_e1.hex_22.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_LocNormFreeProof
import Theorems.hex_ec.hex_c9.Thm_Formalism_L2_Th1_GD_thetaU_one
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_35.hex_ed.Thm_Formalism_L2_Th1_C_WeierstrassCurveSeries_logPair
import Theorems.hex_10.hex_ec.Thm_Formalism_L2_Th1_E_AnaSys_Rd_id
import Theorems.hex_3e.hex_cf.Thm_Formalism_L2_Th1_E_AnaSys_cc_phL
import Theorems.hex_e3.hex_fe.Thm_Formalism_L2_Th1_E_Tor_cc_phL
import Theorems.hex_3d.hex_1c.Thm_Formalism_L2_Th1_F_TaylorWp_T_id
import Theorems.hex_64.hex_15.Thm_Formalism_L2_Th1_H_CmData_stdData_cm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_de.hex_2c.Thm_Formalism_L2_Th1_H_quadraticSemicharacters_fact
import Theorems.hex_7f.hex_40.Thm_Formalism_L2_Th1_Top_KJ_phC_eq
import Theorems.hex_c0.hex_ce.Thm_PI_UnitaryGroupMassFormula_UnimodLocStd_smulHom_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
attribute [local simp] PI.UnitaryGroupMassFormula.UnimodLocStd.smulHom_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.GD
open Formalism.L2.Th1.H (cmL CmOK matH stdH stdLat blk4 pow4 imgLat relIdx IsIsom IsSelfDual Th alphaQ kernel4 TransInt
  opU taylorMv)
open Formalism.L2.Th1.Top (IsLatH phC)
open Formalism.L2.Th1.E (IntCurve curveL)
open Formalism.L2.Th1.A (logSer expSer)
open Formalism.G (unitBall)
namespace Formalism.L2.Th1.GD
theorem _root_.solution (hZ : ShapeToZ) (hT : TransIntC) : TensStd := by
  intro a₀ b₀ c₀ dK ha hdK lam hlam hok n _ _ h Λ hsd hst θ hθ p _ hp ι hW g₁ ε hiso hnd hrel hε htens t N hN hpN ht
  have hω : (cmL a₀ b₀ dK ha hdK lam hlam).ω₁ = lam * a₀ := by
    first
      | rfl
      | simp [cmL, Formalism.L2.Th1.F.scalePair, Formalism.L2.Th1.F.cmPair]
      | (simp [cmL, Formalism.L2.Th1.F.scalePair, Formalism.L2.Th1.F.cmPair]; ring)
  have hmem : lam * (a₀ : ℂ) ∈ (cmL a₀ b₀ dK ha hdK lam hlam).lattice :=
    hω ▸ PeriodPair.ω₁_mem_lattice _
  have hnot : lam * (a₀ : ℂ) / 2 ∉ (cmL a₀ b₀ dK ha hdK lam hlam).lattice :=
    hω ▸ PeriodPair.ω₁_div_two_notMem_lattice _
  have hi1 : relIdx (stdLat (cmL a₀ b₀ dK ha hdK lam hlam) (Fin 4 × n))
      (imgLat (g₁ : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) (pow4 Λ)) ≠ 0 := by
    intro h0
    exact hnd (h0 ▸ dvd_zero p)
  have hstd := Formalism.L2.Th1.H.CmData.stdData_cm a₀ b₀ c₀ dK ha hdK lam hlam hok.1 hok.2.1 hok.2.2.1 h Λ g₁
    hiso hsd hst hi1 hrel
  have hTI := hT p (cmL a₀ b₀ dK ha hdK lam hlam) ι hp hW (lam * a₀) hmem hnot
  have hcc : PowerSeries.constantCoeff (phC p (cmL a₀ b₀ dK ha hdK lam hlam) ι) = 0 := by
    rw [Formalism.L2.Th1.Top.KJ.phC_eq]
    exact Formalism.L2.Th1.E.Tor.cc_phL p _ ι
  have hK := Formalism.L2.Th1.H.quadraticSemicharacters_fact p (cmL a₀ b₀ dK ha hdK lam hlam) ι (lam * a₀) _ _ _
    (Formalism.L2.Th1.C.WeierstrassCurveSeries.logPair _) hcc hTI n h Λ _ _ g₁ hstd hnd ε hε θ hθ htens t N hN hpN ht
    ℂ_[p] (RingHom.id _) (fun w w' => ι (g₁.symm (Pi.single w' 1) w)) 1 (by
      intro a i w
      simp [Matrix.one_apply])
  rw [thetaU_one] at hK
  exact hZ ℂ_[p] _ _ _ (Formalism.L2.Th1.C.WeierstrassCurveSeries.logPair _) hcc n _ _ hK
end Formalism.L2.Th1.GD
