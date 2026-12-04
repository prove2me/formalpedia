-- Prove2me | solution 1 for GlobalTheory.RowsOrb.Uniq.gam_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T20:41:44.63206+00:00
-- url     : https://prove2.me/submissions/7d62931a-a8b3-42a9-acde-58575a05cf25

import Mathlib
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HbApply
import Definitions.hex_63.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowsEqOfStabilizerConjugateLattices
import Theorems.hex_4c.hex_90.Thm_GlobalTheory_RowsOrb_Uniq_P_apply
import Theorems.hex_a5.hex_bc.Thm_GlobalTheory_RowsOrb_Uniq_dual_symm
import Theorems.hex_17.hex_6d.Thm_GlobalTheory_RowsOrb_Uniq_P_mem
import Theorems.hex_c3.hex_3d.Thm_GlobalTheory_RowsOrb_Uniq_P_iso
import Theorems.hex_6d.hex_5e.Thm_GlobalTheory_RowsOrb_Uniq_pi_apply
import Theorems.hex_50.hex_3e.Thm_GlobalTheory_RowsOrb_Uniq_pi_mem
import Theorems.hex_9e.hex_d6.Thm_GlobalTheory_RowsOrb_Uniq_decomp_pair
import Theorems.hex_c4.hex_f3.Thm_GlobalTheory_RowsOrb_Uniq_gam_apply
import Theorems.hex_58.hex_3c.Thm_GlobalTheory_RowsOrb_Uniq_cod_val
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RowsOrb GlobalTheory.RowsOrb.Uniq
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
  {h : V →ₗ⋆[K] V →ₗ[K] K} {r : ℕ} {e fY f1 f2 : Fin r → V} {W : Submodule K V}
namespace GlobalTheory.RowsOrb.Uniq
theorem _root_.solution (hh : ∀ x y, star (h x y) = h y x) (hee : ∀ a b, h (e a) (e b) = 0)
    (hW : ∀ v ∈ W, ∀ a, h (e a) v = 0)
    (hff1 : ∀ a b, h (f1 a) (f1 b) = 0) (hd1 : ∀ a b, h (e a) (f1 b) = if a = b then 1 else 0)
    (hff2 : ∀ a b, h (f2 a) (f2 b) = 0) (hd2 : ∀ a b, h (e a) (f2 b) = if a = b then 1 else 0)
    (hcod : ∀ v, P h e fY (pi h e f1 v) ∈ W) (g : W ≃ₗ[K] W) (hg : ∀ x y : W, h (g x : V) (g y : V) = h x y)
    (x y : V) : h (gam h e fY f1 f2 W hcod g x) (gam h e fY f1 f2 W hcod g y) = h x y := by
  have hd1' := dual_symm hh hd1
  have hd2' := dual_symm hh hd2
  have hWm : ∀ v, ∀ a, h (e a) (P h e f2 (g (LinearMap.codRestrict W (P h e fY ∘ₗ pi h e f1) hcod v) : V)) = 0 ∧
      h (f2 a) (P h e f2 (g (LinearMap.codRestrict W (P h e fY ∘ₗ pi h e f1) hcod v) : V)) = 0 :=
    fun v a => P_mem hee hd2' (hW _ (g _).2) a
  rw [gam_apply, gam_apply, decomp_pair hh hee hff2 hd2 (hWm x) (hWm y)]
  have hx : ∀ v, v = ∑ a, h (f1 a) v • e a + ∑ a, h (e a) v • f1 a + pi h e f1 v := by
    intro v; rw [pi_apply]; abel
  have hpi := pi_mem hee hff1 hd1 hd1'
  conv_rhs => rw [hx x, hx y]
  rw [decomp_pair hh hee hff1 hd1 (hpi x) (hpi y)]
  congr 1
  rw [P_apply, P_apply, P_iso hh hee (hW _ (g _).2) (hW _ (g _).2), hg, cod_val, cod_val, P_apply, P_apply,
    P_iso hh hee (fun a => (hpi x a).1) (fun a => (hpi y a).1)]
end GlobalTheory.RowsOrb.Uniq
