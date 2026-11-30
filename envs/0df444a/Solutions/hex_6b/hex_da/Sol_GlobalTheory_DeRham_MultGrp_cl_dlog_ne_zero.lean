-- Prove2me | solution 1 for GlobalTheory.DeRham.MultGrp.cl_dlog_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:08:20.840185+00:00
-- url     : https://prove2.me/submissions/af74dcdb-e727-474a-a54f-58f236004dfc

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Definitions.hex_37.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DpExpEqSumRangeOfVanish
import Definitions.hex_e8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration
import Definitions.hex_23.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormPrimNeZero
import Theorems.hex_d1.hex_9c.Thm_GlobalTheory_DeRham_MultGrp_eulerSec_single
import Theorems.hex_f2.hex_c7.Thm_GlobalTheory_DeRham_MultGrp_eulerSec_spec
import Theorems.hex_b1.hex_01.Thm_GlobalTheory_Cris_dpExp_sqDP
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
  GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.Diag MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DeRham GlobalTheory.DeRham.MultGrp
variable {R : Type} [CommRing R]
namespace GlobalTheory.DeRham.MultGrp
theorem _root_.solution [Nontrivial R] : Form.cl _ (dlog R) ≠ 0 := by
  intro h
  obtain ⟨g, hg⟩ := H1.mk_eq_zero.1 h
  let B := AddMonoidAlgebra R (ULift.{0} ℤ)
  let w : Over.mk (spMap (algebraMap R B)) ⟶ Gm (Sp R) := ofVal _ (AddMonoidAlgebra.of R _)
  have hx : w.left ≫ gmStr R = spMap (algebraMap R B) := pt_w w
  let t : B := AddMonoidAlgebra.single (ULift.up 1) 1
  have ht : coordVal w.left = t := charVal_ofVal _ _
  let E := SqExt.ofModule R B B
  have hπ : ∀ b, E.π (eulerSec R b) = b := fun b ↦ (eulerSec_spec b).1
  have c0 : unitLift (Thick.triv B _ hx) = t := (π_unitLift (Thick.triv B _ hx)).trans ht
  have e1 := congrFun (congrFun (congrFun hg _) _) (E.secHom hx E.i E.π_i)
  have e2 := congrFun (congrFun (congrFun hg _) _) (E.secHom hx (eulerSec R) hπ)
  have m1 := dlogVal_mem (E.secHom hx E.i E.π_i)
  have m2 := dlogVal_mem (E.secHom hx (eulerSec R) hπ)
  have k1 := exp_dlogVal (E.secHom hx E.i E.π_i)
  have k2 := exp_dlogVal (E.secHom hx (eulerSec R) hπ)
  rw [c0] at k1 k2
  have key : ∀ (G a₁ a₂ v : TrivSqZeroExt B B) (p : B), a₁.fst = 0 → a₂.fst = 0 →
      G - TrivSqZeroExt.inl p = a₁ → G - eulerSec R p = a₂ → (1 + a₁) * TrivSqZeroExt.inl t = v →
      (1 + a₂) * eulerSec R t = v → (eulerSec R p).snd = 1 := by
    intro G a₁ a₂ v p m1 m2 e1 e2 k1 k2
    have f1 := congrArg TrivSqZeroExt.snd e1
    have f2 := congrArg TrivSqZeroExt.snd e2
    have f3 := congrArg TrivSqZeroExt.snd (k1.trans k2.symm)
    have s1 : (eulerSec R t).fst = t := (eulerSec_spec t).1
    have s2 : (eulerSec R t).snd = t := by simpa using (eulerSec_single (ULift.up 1) (1 : R)).2
    simp [m1, m2, s1, s2] at f1 f2 f3
    refine (ht ▸ isUnit_coordVal w.left).mul_right_cancel ?_
    linear_combination t * f1 - t * f2 + f3
  have f3 := key _ _ _ _ _ m1 m2 e1 e2 ((dpExp_sqDP E.sq m1).symm ▸ k1) ((dpExp_sqDP E.sq m2).symm ▸ k2)
  have := (eulerSec_spec (g (Thick.triv B _ hx))).2
  rw [f3] at this
  simp [AddMonoidAlgebra.one_def] at this
end GlobalTheory.DeRham.MultGrp
