-- Prove2me | solution 1 for LateralTheory.E.ChernCocycleFaceDegeneracyIdentities.local_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T00:44:14.890923+00:00
-- url     : https://prove2.me/submissions/8d86bb82-8623-4bac-b086-df67e64ba518

import Definitions.hex_89.hex_cc.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassEvaluation
import Definitions.hex_60.hex_f0.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassCocycleThird
import Theorems.hex_38.hex_23.Thm_LateralTheory_E_ChernCocycleFaceDegeneracyIdentities_f0s0
import Theorems.hex_eb.hex_e7.Thm_LateralTheory_E_ChernCocycleFaceDegeneracyIdentities_line_mul
import Theorems.hex_82.hex_37.Thm_LateralTheory_E_ChernCocycleFaceDegeneracyIdentities_f0s1
import Theorems.hex_b5.hex_1b.Thm_LateralTheory_E_ChernCocycleFaceDegeneracyIdentities_f1s1
import Theorems.hex_02.hex_31.Thm_LateralTheory_E_ChernCocycleFaceDegeneracyIdentities_f1s0
import Theorems.hex_dc.hex_60.Thm_LateralTheory_E_ChernCocycleFaceDegeneracyIdentities_f2s0
import Theorems.hex_93.hex_db.Thm_LateralTheory_E_ChernCocycleFaceDegeneracyIdentities_f2s1
import Theorems.hex_03.hex_29.Thm_LateralTheory_E_ChernCocycleFaceDegeneracyIdentities_f3s0
import Theorems.hex_72.hex_25.Thm_LateralTheory_E_ChernCocycleFaceDegeneracyIdentities_f3s1
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_8a.hex_7b.Thm_LateralTheory_E_ChernClassEvaluation_evDelta_pf
import Theorems.hex_f3.hex_cb.Thm_LateralTheory_EtaleFoundations_FirstChernUniqueness_res_zero_neg
import Theorems.hex_8f.hex_75.Thm_LateralTheory_EtaleFoundations_FirstChernUniqueness_sec_sub
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.ChernCocycleFaceDegeneracyIdentities
namespace LateralTheory.E.ChernCocycleFaceDegeneracyIdentities
theorem _root_.solution (q : ℕ) [NeZero q] {E : Spc} (L : E ⟶ ofCat (glCat 1))
    (α : Cochain ((chains (ZMod q)).obj E) (res _ (tw q 1)) 2) (hC : LateralTheory.EtaleFoundations.IsEtaleKummerChernClassCochainOfLineBundle q L α) {V : Scheme.{0}}
    (x : Sx E 3 V) (a b c : (Γ(V, ⊤))ˣ) (ha : a ^ q = lineUnit L (x.sub 0 1 (by omega)))
    (hb : b ^ q = lineUnit L (x.sub 1 1 (by omega))) (hc : c ^ q = lineUnit L (x.sub 2 1 (by omega))) :
    ev (δ 2 3 α) 3 0 (by simp) V x = 0 := by
  have hd := (LateralTheory.E.ChernClassEvaluation.evDelta_pf (ZMod q) (I := res _ (tw q 1)) (n := 2) (m := 3) (by norm_num) α V).2
    2 (-1) 0 (by norm_num) (by norm_num) x
  refine hd.trans ?_
  have h0 : ev α 3 (-1) (by norm_num) V x = 0 :=
    LateralTheory.EtaleFoundations.FirstChernUniqueness.sec_sub (LateralTheory.EtaleFoundations.FirstChernUniqueness.res_zero_neg q (-1) (by norm_num)) V _ _
  have v0 := hC.2.2 V (x.face 0) b c (by rw [f0s0]; exact hb) (by rw [f0s1]; exact hc)
  have v1 := hC.2.2 V (x.face 1) (a * b) c (by rw [f1s0, line_mul, f3s0, f3s1, mul_pow, ha, hb]) (by rw [f1s1]; exact hc)
  have v2 := hC.2.2 V (x.face 2) a (b * c) (by rw [f2s0]; exact ha) (by rw [f2s1, line_mul, f0s0, f0s1, mul_pow, hb, hc])
  have v3 := hC.2.2 V (x.face 3) a b (by rw [f3s0]; exact ha) (by rw [f3s1]; exact hb)
  rw [Fin.sum_univ_four]
  erw [h0, v0, v1, v2, v3]
  rw [mul_assoc]
  simp only [Sec.map, map_zero, zero_add]
  convert smul_zero (Int.negOnePow 3) using 2
  simp
  abel
end LateralTheory.E.ChernCocycleFaceDegeneracyIdentities
