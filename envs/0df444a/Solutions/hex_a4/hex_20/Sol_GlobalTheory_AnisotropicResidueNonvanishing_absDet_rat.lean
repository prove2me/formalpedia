-- Prove2me | solution 1 for GlobalTheory.AnisotropicResidueNonvanishing.absDet_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T19:43:43.745497+00:00
-- url     : https://prove2.me/submissions/c56ffacf-70bd-42b9-aea5-db4e9f25422a

import Mathlib
import Definitions.hex_bb.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisensteinResidue_55541319c20c5c51
import Definitions.hex_bc.hex_ae.Def_Development_AbelianVarietyTheory_Counterexamples_AnisotropicRankZero_WittSphericalSectionLeftInvariantRationalParabol
import Theorems.hex_ca.hex_41.Thm_GlobalTheory_Doubling_absE_inclR
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_70.hex_31.Thm_GlobalTheory_MixModel_incA_injective
import Theorems.hex_3d.hex_89.Thm_GlobalTheory_MixModel_mem_GQ_iff
import Theorems.hex_a7.hex_42.Thm_GlobalTheory_MixModel_mem_ratMx
import Theorems.hex_fe.hex_0c.Thm_GlobalTheory_RegSW_mul_jX
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal TensorProduct Classical
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW GlobalTheory.RegSch
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AnisotropicResidueNonvanishing
variable {D : D7} {V V₀ : HSp D} {r : ℕ} (d : HypDec V V₀ r)
namespace GlobalTheory.AnisotropicResidueNonvanishing
theorem _root_.solution (q : stab d) (hq : (q : GA D V) ∈ GQ V) : absDet d q = 1 := by
  obtain ⟨γ, hγ⟩ := mem_ratMx.1 ((mem_GQ_iff _ _).1 hq)
  have hα : (onX d q).1 = rat (d.qX * γ * d.e) := by
    rw [eq_of_mul_jX d (mul_jX d q), ← hγ, rat_mul, rat_mul, Matrix.mul_assoc]
    rfl
  have hdet : ((Matrix.GeneralLinearGroup.det (onX d q) : (AE D)ˣ) : AE D)
      = incA D (d.qX * γ * d.e).det := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, hα, RingHom.map_det]
    rfl
  have hne : (d.qX * γ * d.e).det ≠ 0 := by
    intro h0
    have h1 : (1 : AE D) = 0 := by
      rw [← (Matrix.GeneralLinearGroup.det (onX d q)).mul_inv, hdet, h0, map_zero, zero_mul]
    exact one_ne_zero (incA_injective (D := D) (by rw [map_one, map_zero]; exact h1))
  have hu : Matrix.GeneralLinearGroup.det (onX d q)
      = Units.map (incA D).toMonoidHom (Units.mk0 _ hne) := Units.ext hdet
  show absA D (Matrix.GeneralLinearGroup.det (onX d q)) = 1
  rw [hu]
  exact absE_inclR _
end GlobalTheory.AnisotropicResidueNonvanishing
