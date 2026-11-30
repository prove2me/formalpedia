-- Prove2me | solution 1 for PositivityTheory.Xgf.exists_local_basis_cm_order
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:23:21.85551+00:00
-- url     : https://prove2.me/submissions/c6b5fee2-7fd6-4e51-944e-c1e747958d29

import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_9a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IntegersOfCmFieldConjStructure
import Definitions.hex_1e.hex_ea.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_DOkBasis
import Theorems.hex_28.hex_01.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Fl_exists_local_basis_cm_order_locBasis__481601ef23ff
import Theorems.hex_cf.hex_4f.Thm_GlobalTheory_CM_OK_isDedekindDomain_and_projective
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_b2.hex_b2.Thm_GlobalTheory_Forms_coe_levelEquiv
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.Forms.coe_levelEquiv
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgf
namespace PositivityTheory.Xgf
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (ℓ : ℕ), ℓ.Prime → ∃ (f : ℕ) (b : Fin f → 𝓞 E), 2 * f = Module.finrank ℚ E ∧ IsLocBasis (Algebra.adjoin ℤ {H.w0}) ℓ b := by
  classical
  intro E _ _ _ H ℓ hℓ
  obtain ⟨hD, hrep, -, -, hrank, hproj⟩ := CM.OK_isDedekindDomain_and_projective E H
  haveI := hD
  haveI := (hproj (𝓞 E) (Module.Finite.self (𝓞 E)) inferInstance).1
  haveI : Module.Finite ℤ (CM.OK H) := by
    refine ⟨⟨({1, CM.wK H} : Finset (CM.OK H)), ?_⟩⟩
    rw [eq_top_iff]
    intro a _
    obtain ⟨⟨m1, m2⟩, hm, -⟩ := hrep a
    rw [hm]
    refine add_mem ?_ ?_
    · rw [← zsmul_one]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · rw [← zsmul_eq_mul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  obtain ⟨b, hb⟩ := GlobalTheory.CompanionTheory.Ar.Fl.exists_local_basis_cm_order.locBasis' (CM.OK H) ℓ hℓ (M := 𝓞 E)
  exact ⟨_, b, hrank, hb⟩
end PositivityTheory.Xgf
