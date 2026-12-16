-- Prove2me | solution 1 for GlobalTheory.PadicRootNorm.eq_of_card_filter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T05:33:10.403956+00:00
-- url     : https://prove2.me/submissions/15e8d767-b6e4-4206-80b7-9a736bc3441a

import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_20.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfNormProdAevalEq
import Theorems.hex_b2.hex_e5.Thm_GlobalTheory_PadicRootNorm_monic_eq_one_of_no_root
import Theorems.hex_ae.hex_97.Thm_GlobalTheory_PadicRootNorm_exists_root_minpoly_eq_of_card_eq
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_6d.hex_f1.Thm_GlobalTheory_DvrModel_isIntegral
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_3d.hex_ae.Thm_GlobalTheory_IsAffineQuotient_isIntegral
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_80.hex_53.Thm_GlobalTheory_Retract_isIntegral
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PadicRootNorm
open Polynomial Filter Topology
variable {l : ℕ} [Fact l.Prime]
open Classical
namespace GlobalTheory.PadicRootNorm
theorem _root_.solution (n : ℕ) : ∀ P Q : ℚ_[l][X], P.natDegree = n → P.Monic → Q.Monic →
    (∀ a : PadicAlgCl l, ((P.aroots (PadicAlgCl l)).filter fun b => aeval b (minpoly ℚ_[l] a) = 0).card =
      ((Q.aroots (PadicAlgCl l)).filter fun b => aeval b (minpoly ℚ_[l] a) = 0).card) → P = Q := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro P Q hn hP hQ hc
  by_cases hr : ∃ a : PadicAlgCl l, a ∈ P.aroots (PadicAlgCl l)
  · obtain ⟨a, ha⟩ := hr
    have hint : IsIntegral ℚ_[l] a := Algebra.IsIntegral.isIntegral a
    obtain ⟨b, hbQ, hab⟩ := exists_root_minpoly_eq_of_card_eq P Q hQ.ne_zero hc a ha
    have hMQ : minpoly ℚ_[l] a ∣ Q := by rw [hab]; exact minpoly.dvd _ _ (mem_aroots.1 hbQ).2
    have hMP : minpoly ℚ_[l] a ∣ P := minpoly.dvd _ _ (mem_aroots.1 ha).2
    have hM : (minpoly ℚ_[l] a).Monic := minpoly.monic hint
    have hMpos := minpoly.natDegree_pos hint
    obtain ⟨P', rfl⟩ := hMP
    obtain ⟨Q', rfl⟩ := hMQ
    have hP' := hM.of_mul_monic_left hP
    have hQ' := hM.of_mul_monic_left hQ
    have hdeg : (minpoly ℚ_[l] a * P').natDegree = (minpoly ℚ_[l] a).natDegree + P'.natDegree :=
      hM.natDegree_mul hP'
    rw [ih P'.natDegree (by omega) P' Q' rfl hP' hQ' ?_]
    intro b
    have h := hc b
    rw [aroots_mul hP.ne_zero, aroots_mul hQ.ne_zero, Multiset.filter_add, Multiset.filter_add,
      Multiset.card_add, Multiset.card_add] at h
    omega
  · push_neg at hr
    have hr' : ∀ b : PadicAlgCl l, b ∉ Q.aroots (PadicAlgCl l) := by
      intro b hb
      obtain ⟨a, haP, hab⟩ := exists_root_minpoly_eq_of_card_eq Q P hP.ne_zero (fun c => (hc c).symm) b hb
      have hint : IsIntegral ℚ_[l] b := Algebra.IsIntegral.isIntegral b
      exact hr a haP
    rw [monic_eq_one_of_no_root hP hr, monic_eq_one_of_no_root hQ hr']
end GlobalTheory.PadicRootNorm
