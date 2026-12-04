-- Prove2me | solution 1 for GlobalTheory.OneRep.Repr.twR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:56:24.811971+00:00
-- url     : https://prove2.me/submissions/f48cacdd-2216-42e4-be79-08b782364e11

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_70.hex_78.Def_Formalism_LocalToGlobal_PlaceMapInjectivity_MapPlInjective
import Definitions.hex_39.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousChiDet
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.L2.Host
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
open GlobalTheory GlobalTheory.OneRep
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
  (μ : Measure (GA E a)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (χ : HChar E)
variable {μ χ}
open GlobalTheory.OneRep.Repr
variable {F F' : L2 (latticeGL E a) μ} {φ φ' : GA E a → ℂ}
namespace GlobalTheory.OneRep.Repr
theorem _root_.solution (h : Repr μ χ F φ) (k : GA E a) : Repr μ χ (twR μ χ k F) fun g => φ (g * k) := by
  filter_upwards [ae_quotMeasure_iff.1 (Lp.coeFn_smul (((chiDet a χ k)⁻¹ : ℂˣ) : ℂ) (R (latticeGL E a) μ k F)),
    lift_R k F, (measurePreserving_mul_right μ k).quasiMeasurePreserving.ae h] with g e1 e2 e3
  refine e1.trans ?_
  change _ * lift _ (R (latticeGL E a) μ k F) g = _
  rw [e2, e3, map_mul, Units.val_mul, Units.val_inv_eq_inv_val]
  field_simp
end GlobalTheory.OneRep.Repr
