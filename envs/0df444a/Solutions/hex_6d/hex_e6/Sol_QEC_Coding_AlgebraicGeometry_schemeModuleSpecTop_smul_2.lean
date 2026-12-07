-- Prove2me | solution 2 for QEC.Coding.AlgebraicGeometry.schemeModuleSpecTop_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:05:37.86112+00:00
-- url     : https://prove2.me/submissions/22be7ad3-5615-4334-8dbd-6d14ad3c0a5c

import Definitions.hex_38.hex_b2.Def_QEC_Coding_AlgebraicGeometry_Differentials_SchemeRestrictionCoherence
import Definitions.hex_c8.hex_96.Def_QEC_Coding_AlgebraicGeometry_Differentials_AffineDifferentials
import Definitions.hex_95.hex_2e.Def_QEC_Coding_AlgebraicGeometry_Differentials_AffineRestriction
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry
open CategoryTheory _root_.AlgebraicGeometry Opposite
open scoped _root_.AlgebraicGeometry
noncomputable section
universe u
theorem solution (A : CommRingCat.{u}) (M : (Spec A).Modules)
    (a : A) (s : Γ(M, ⊤)) : a • s = (Scheme.ΓSpecIso A).inv a • s := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
