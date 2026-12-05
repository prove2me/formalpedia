-- Prove2me | solution 1 for Formalism.L2.G.Model.mem_nablaLTw_letter
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:35:41.842415+00:00
-- url     : https://prove2.me/submissions/8d6792dc-9d50-4811-a95a-04e85970f02a

import Definitions.hex_5b.hex_c5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_PolynomialThetaProduct
import Definitions.hex_cd.hex_53.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_MemNablaLTwLetter
import Theorems.hex_ed.hex_68.Thm_Formalism_GradedWeylDivisibility_nablaLTwMem
import Theorems.hex_c9.hex_1a.Thm_Formalism_GradedWeylDivisibility_rowActMul
import Theorems.hex_18.hex_d9.Thm_Formalism_L2_G_Model_Aa_inv_mul
import Theorems.hex_11.hex_74.Thm_Formalism_L2_G_Model_fl_rowAct_one
import Theorems.hex_bd.hex_ea.Thm_Formalism_L2_G_Model_lin_Hd
import Theorems.hex_ad.hex_71.Thm_Formalism_L2_G_Model_lin_comp__ad7196
import Theorems.hex_ec.hex_9e.Thm_Formalism_L2_G_Model_lin_one__ec9ef7
import Theorems.hex_d6.hex_04.Thm_Formalism_L2_G_Model_map_Hd
import Theorems.hex_90.hex_19.Thm_Formalism_L2_G_Model_map_theta
import Theorems.hex_c4.hex_c5.Thm_Formalism_L2_G_Model_nuOf_letterWt
import Theorems.hex_c2.hex_e6.Thm_Formalism_L2_G_Model_theta_Hd
import Theorems.hex_fc.hex_f4.Thm_Formalism_L2_G_Model_twist_theta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
theorem solution (O Kf : Type) [CommRing O] [IsDomain O] [Field Kf] [Algebra O Kf] (m : ℕ) (hm : 1 ≤ m)
    (d : ℕ) (vec : Bool) (g : Matrix (Fin (m + 1)) (Fin (m + 1)) Kf) (hg : IsUnit g.det)
    (x : MvPolynomial (Fin (m + 1) × Fin (m + 1)) Kf) :
    x ∈ nablaLTw O Kf m (letterWt m d vec) g ↔
      ∃ P ∈ Hd O (m + 1) d, x = theta Kf m vec (lin (Aa vec g⁻¹) (map (algebraMap O Kf) P)) := by
  have hgi : IsUnit (g⁻¹).det := by rw [Matrix.det_nonsing_inv]; exact hg.ringInverse
  have hν : (fun t => (letterWt m d vec t - letterWt m d vec (Fin.last m)).toNat) = nuL m d vec :=
    nuOf_letterWt m hm d vec
  rw [nablaLTwMem O Kf m _ g hg, hν, ← theta_Hd O m hm d vec]
  set e : ℤ := letterWt m d vec (Fin.last m) with he
  constructor
  · rintro ⟨_, ⟨P, hP, rfl⟩, hx⟩
    refine ⟨P, hP, ?_⟩
    have hx' : map (algebraMap O Kf) (theta O m vec P) = g.det ^ e • rowAct Kf g x := hx
    rw [map_theta] at hx'
    rw [← twist_theta Kf m hm d vec g⁻¹ hgi _ (map_Hd _ P hP), hx', map_smul, smul_smul, ← he]
    have h1 : rowAct Kf g⁻¹ (rowAct Kf g x) = x := by
      have := congrArg (fun f => f x) (rowActMul Kf (m + 1) (m + 1) g⁻¹ g)
      simp only [AlgHom.comp_apply] at this
      rw [this, Matrix.mul_nonsing_inv g hg, fl_rowAct_one]
    rw [h1, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', inv_zpow, inv_mul_cancel₀ (zpow_ne_zero _ hg.ne_zero),
      one_smul]
  · rintro ⟨P, hP, rfl⟩
    refine ⟨theta O m vec P, ⟨P, hP, rfl⟩, ?_⟩
    show map (algebraMap O Kf) (theta O m vec P) = _
    rw [he, twist_theta Kf m hm d vec g hg _ (lin_Hd _ _ (map_Hd _ P hP)), lin_comp, Aa_inv_mul vec g hg, lin_one,
      map_theta]
