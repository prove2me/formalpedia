-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WinertRn.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:04:50.531178+00:00
-- url     : https://prove2.me/submissions/738e5121-7f6b-45c3-a0d7-ddd38d78a676

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_4d.hex_0d.Def_GroundTheory_AutomorphicForms_MacdonaldWhittaker
import Definitions.hex_35.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerRightUnipotentFormula
import Theorems.hex_1e.hex_b2.Thm_GlobalTheory_CompanionTheory_WinertRn_det_mul_right_unipotent
import Theorems.hex_b6.hex_6e.Thm_GlobalTheory_CompanionTheory_WinertRn_mul_right_unipotent_upper_left
import Theorems.hex_6e.hex_bd.Thm_GlobalTheory_CompanionTheory_WinertRn_mul_right_unipotent_lower_left
import Theorems.hex_15.hex_e5.Thm_GlobalTheory_CompanionTheory_WinertRn_mul_right_unipotent_upper_right
import Theorems.hex_11.hex_98.Thm_GlobalTheory_CompanionTheory_WinertRn_mul_right_unipotent_lower_right
import Theorems.hex_cf.hex_3d.Thm_GlobalTheory_CompanionTheory_WinertRn_rW_shift
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 GlobalTheory.CompanionTheory.SphTheta
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WinertRn
variable {F : Type} [Field F]
namespace GlobalTheory.CompanionTheory.WinertRn
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [MeasurableSpace E] [BorelSpace E] [Algebra F E] [ValuativeExtension F E], Module.finrank F E = 2 → ∀ (χ : AddChar F Circle) (σ : E ≃ₐ[F] E) (μ : Measure E) (lam : ℂ) (c : Eˣ →* ℂˣ) (Φ : E → ℂ) (x : F) (g : GL (Fin 2) F), GL2LocalData.Wc χ σ μ lam c Φ (g * uni2 x) = GL2LocalData.Wc χ σ μ lam c (fun z => (χ (x * Algebra.norm F z) : ℂ) * Φ z) g := by
  intro F _ _ _ _ _ _ E _ _ _ _ _ _ _ _ hE χ σ μ lam c Φ x g
  unfold GL2LocalData.Wc
  rw [det_mul_right_unipotent, mul_right_unipotent_upper_left, mul_right_unipotent_lower_left, mul_right_unipotent_upper_right, mul_right_unipotent_lower_right]
  split_ifs with h
  · have hΔ : (g.val).det ≠ 0 := by
      have := g.isUnit.map (Matrix.detMonoidHom (n := Fin 2) (R := F))
      exact this.ne_zero
    rw [rW_shift hE χ σ μ lam Φ x _ _ _ _ _ hΔ (h.choose : E) h.choose_spec]
  · rfl
end GlobalTheory.CompanionTheory.WinertRn
