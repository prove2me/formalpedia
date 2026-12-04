-- Prove2me | solution 1 for GlobalTheory.LocM.Bdy.IsReading.pos_max
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:29:28.735129+00:00
-- url     : https://prove2.me/submissions/54ec79d2-5668-4878-920c-0178c6e76727

import Mathlib
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_b4.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_BetaAtAddLeftAndDiagEqTwoOrder
import Definitions.hex_13.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsGoodIntegral
import Definitions.hex_60.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRangeOfCls
import Theorems.hex_68.hex_8b.Thm_GlobalTheory_LocM_Bdy_cls_eq_iff
import Theorems.hex_e7.hex_b7.Thm_GlobalTheory_LocM_Bdy_toK_mul
import Theorems.hex_43.hex_6e.Thm_GlobalTheory_LocM_Bdy_psiCls_eq
import Theorems.hex_09.hex_6c.Thm_GlobalTheory_LocM_Bdy_tauCls_self
import Theorems.hex_49.hex_34.Thm_GlobalTheory_LocM_Bdy_IsReading_cls
import Theorems.hex_78.hex_0d.Thm_GlobalTheory_BetaAdd_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_d0.hex_03.Thm_GlobalTheory_PsiCoordLocal_main
import Theorems.hex_f7.hex_2e.Thm_GlobalTheory_PsiZero_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.Bdy
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
variable (Dg : DegData R (maximalIdeal R))
variable {Dg}
namespace GlobalTheory.LocM.Bdy
namespace IsReading
theorem _root_.solution [CharZero R] [IsIntegrallyClosed R] {O : Type} [Ring O] [StarRing O] [Module O Dg.toPre.X] {t}
    (h : IsReading Dg O t) {a : Dg.toPre.X} (ha : a ≠ 0) :
    ∃ r ∈ maximalIdeal R, algebraMap R (FractionRing R) r = t a a := by
  obtain ⟨r, hr, h0, hm, -⟩ := (GlobalTheory.PsiCoordLocal.main R Dg inferInstance a).1
  have e : (t a a : Cls R) = toK (r * r) (mul_ne_zero h0 h0) := by
    rw [h.cls, tauCls_self, psiCls_eq Dg hr, toK_mul h0 h0, sq]; rfl
  obtain ⟨u, hu⟩ := cls_eq_iff.1 e.symm
  exact ⟨r * r * u, Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (hm ha)), (map_mul _ _ _).trans hu⟩
end IsReading
end GlobalTheory.LocM.Bdy
