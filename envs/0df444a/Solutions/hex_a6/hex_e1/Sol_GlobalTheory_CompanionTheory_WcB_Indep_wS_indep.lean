-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WcB.Indep.wS_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:03:44.161983+00:00
-- url     : https://prove2.me/submissions/a5e647af-c539-4764-8f3f-3ddf0366b0ae

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_57.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedBoundGL2
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_53.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSmoothCharCompNorm
import Definitions.hex_ed.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WcEqZero
import Definitions.hex_2d.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerMeasureIndependence
import Theorems.hex_59.hex_c6.Thm_GlobalTheory_CompanionTheory_WcB_Indep_rW_const_mul
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.DualHol
open GlobalTheory.CompanionTheory.WcB
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WcB GlobalTheory.CompanionTheory.WcB.Indep
namespace GlobalTheory.CompanionTheory.WcB.Indep
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [MeasurableSpace E] [BorelSpace E] [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E] [Fact (Module.finrank F E = 2)] (χ : AddChar F Circle) (σ : E ≃ₐ[F] E) (μ : Measure E) (lam : ℂ) (c : Eˣ →* ℂˣ) (Φ : E → ℂ), Φ ∈ GL2LocalData.SBc F E c → ∀ (g : GL (Fin 2) F) (t t' : Eˣ), Algebra.norm F (t : E) = Algebra.norm F (t' : E) → wS χ σ μ lam c Φ g t = wS χ σ μ lam c Φ g t' := by
  intro F _ _ _ _ _ _ E _ _ _ _ _ _ _ _ _ _ _ χ σ μ lam c Φ hΦ g t t' hN
  have hu : Algebra.norm F ((t' * t⁻¹ : Eˣ) : E) = 1 := by
    have h1 : Algebra.norm F ((t' * t⁻¹ : Eˣ) : E) * Algebra.norm F (t : E) = Algebra.norm F (t : E) := by
      rw [← map_mul, ← Units.val_mul, inv_mul_cancel_right, hN]
    have h2 : Algebra.norm F (t : E) ≠ 0 := ((t.isUnit).map (Algebra.norm F : E →* F)).ne_zero
    exact mul_right_cancel₀ h2 (h1.trans (one_mul _).symm)
  have hf : (fun x => Φ (x * (t' : E))) = fun x => (((c (t' * t⁻¹))⁻¹ : ℂˣ) : ℂ) * Φ (x * (t : E)) := by
    funext x
    rw [← hΦ.2.2 _ hu (x * (t : E))]
    congr 1
    rw [mul_assoc, ← Units.val_mul, mul_comm t, inv_mul_cancel_right]
  have hc : ((c t' : ℂˣ) : ℂ) = ((c t : ℂˣ) : ℂ) * ((c (t' * t⁻¹) : ℂˣ) : ℂ) := by
    rw [← Units.val_mul, ← map_mul, mul_comm t, inv_mul_cancel_right]
  have hk : ((c (t' * t⁻¹) : ℂˣ) : ℂ) * (((c (t' * t⁻¹))⁻¹ : ℂˣ) : ℂ) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  unfold wS
  rw [hf, rW_const_mul, hc]
  linear_combination (-((c t : ℂˣ) : ℂ) * (((modulus (g.val).det : ℝ) : ℂ) ^ (1 / 2 : ℂ)) *
    GL2LocalData.rW χ σ μ lam (g.val 0 0 / (g.val).det) (g.val 0 1) (g.val 1 0 / (g.val).det) (g.val 1 1)
      (fun x => Φ (x * (t : E))) 1) * hk
end GlobalTheory.CompanionTheory.WcB.Indep
