-- Prove2me | solution 1 for GlobalTheory.RowSatakeBound.rpow_neg_le_norm_of_component
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T15:43:16.392458+00:00
-- url     : https://prove2.me/submissions/9c29582d-7c67-40a8-88f4-ae76e458cc6a

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_50.hex_3b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Tjcosets
import Definitions.hex_42.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeSplitOne
import Definitions.hex_b0.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FiniteResidueFieldPadicInt
import Definitions.hex_4d.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SatakeBoundOfIsometricSphericalGLStatement
import Definitions.hex_a0.hex_17.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_SmallRowEigenvalues
import Definitions.hex_fb.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RpowNegLeNormOfComponent
import Theorems.hex_3c.hex_3c.Thm_GlobalTheory_RowSatakeBound_IsUnitarySatake_norm_le
import Theorems.hex_c4.hex_95.Thm_GlobalTheory_RowSatakeBound_IsUnitarySatakeAt_norm_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RowSatakeBound
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions.N GlobalTheory.LatHecke
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)
namespace GlobalTheory.RowSatakeBound
theorem _root_.solution (h : UnitarySphericalComponent N A)
    (i : N.Loc) (σ : what₂.FT) (hσ : what₂.isot (N.j i) σ ≠ ⊥) (w : PlE H) (hw : IsSplitPl H w)
    (hu : A.unr (A.locW i σ w)) (α : ℂ) (hα : α ∈ A.frobEig (A.locW i σ w)) :
    ((normV w : ℕ) : ℝ) ^ (-(((R.r : ℝ) - 1) / 2)) ≤ ‖α‖ := by
  have h1 := (h i σ hσ w hw hu).1.norm_le α⁻¹ (Multiset.mem_map_of_mem _ hα)
  have h0 : α ≠ 0 := fun e => A.frobEig_ne_zero _ hu (e ▸ hα)
  rw [norm_inv] at h1
  rw [Real.rpow_neg (Nat.cast_nonneg _)]
  exact inv_le_of_inv_le₀ (norm_pos_iff.2 h0) h1
end GlobalTheory.RowSatakeBound
