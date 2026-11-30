-- Prove2me | solution 1 for GlobalTheory.RealWeil.theta_of_sm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:29:10.744058+00:00
-- url     : https://prove2.me/submissions/0cc1a211-dbeb-4f7a-9dc4-9f9ea3199c9f

import Mathlib
import Definitions.hex_5a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralNormSqEqToL2
import Definitions.hex_bb.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulEqZeroOfInf
import Definitions.hex_0e.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergSmoothOfWeakDerivativeClosedSetStatement
import Definitions.hex_0f.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOscillatorActionUnitaryGroupHermitianStatement
import Definitions.hex_fa.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralEqOfNorms
import Theorems.hex_e1.hex_71.Thm_GlobalTheory_RealWeil_contDiff_phase
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_6f.hex_c1.Thm_GlobalTheory_FockCompare_smooth_iff_sm_and_real_lines
import Theorems.hex_ee.hex_c2.Thm_GlobalTheory_OrientedHeis_heisO_iota
import Theorems.hex_72.hex_25.Thm_GlobalTheory_RealWeil_IsHeis_continuous
import Theorems.hex_f9.hex_8e.Thm_GlobalTheory_RealWeil_coe_rhoV
import Theorems.hex_fe.hex_a9.Thm_GlobalTheory_RealWeil_ev_apply
import Theorems.hex_88.hex_78.Thm_GlobalTheory_RealWeil_unv_vecL
import Theorems.hex_c1.hex_61.Thm_GlobalTheory_WeilVacMove_contDiff_phase


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct Kronecker ContDiff ComplexOrder BoundedContinuousFunction
open GlobalTheory GlobalTheory.RealWeil
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockCompare GlobalTheory.OrientedHeis
variable {D : D7} {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ Formalism.L2.Theta.AE D} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
namespace GlobalTheory.RealWeil
theorem _root_.solution (h : Chart θ σ) (hψ : IsStdChar D ψ (-1)) (F : BB ψ S T)
    (hF : GlobalTheory.RealWeil.Sm (rhoV hψ σ S T) F)
    (hl : ∃ U : AddSubgroup (WO S T), IsOpen (U : Set (WO S T)) ∧
      ∀ u ∈ U, u.map (infPart D) = 0 → heisO ψ S T u F.1 = F.1) : IsThetaFunO ψ S T F.1 := by
  refine ⟨F.2, hl, F.1.continuous, ((smooth_iff_sm_and_real_lines D θ σ h T S).1 _).2 fun w => ?_⟩
  have h1 : ContDiff ℝ ∞ fun x : RW T S => ev _ _ w (rhoV hψ σ S T (vecL x) F) :=
    ((ev _ _ w).restrictScalars ℝ).contDiff.comp
      (ContDiff.comp hF (vecL (O := D.what₂.Tau) (m := T.rank) (n := S.rank)).contDiff)
  have h2 := (contDiff_phase (Real.pi * Complex.I) (piW θ T S w)).mul h1
  refine (congrArg (ContDiff ℝ ∞) (funext fun x => ?_)).mp h2
  rw [ev_apply, coe_rhoV]
  unfold iotaV
  rw [unv_vecL, heisO_iota h hψ, ← mul_assoc, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero, one_mul]
end GlobalTheory.RealWeil
