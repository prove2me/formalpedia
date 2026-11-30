-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SerreGen_generated_nonneg_09be8f80b591
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:31:32.467582+00:00
-- url     : https://prove2.me/submissions/ab7a64d6-d3ae-48b2-812b-39b0f1d271b1

import Mathlib
import Definitions.hex_f9.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AmpleSt
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_5c.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSerreGen
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_56.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_cechD_const_cb3bf71dc68f
import Theorems.hex_79.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_isMultiHomog_monomial_12fabbdf9bde
import Theorems.hex_63.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_isMultiHomog_one_f1be184c786e
import Theorems.hex_5d.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_mem_cechZc_zero_d5ff15cc778a
import Theorems.hex_c3.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_mk_mem_locPart_d3ad6ec39814
import Theorems.hex_f3.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_isMultiHomog_one_62c28c716664
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SerreGen
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)] {V : Ideal (MRingOver S ι)}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SerreGen
theorem _root_.solution (d : K → ℕ) : KH.GeneratedV S V (fun k => (d k : ℤ)) := by
  classical
  intro I
  let c : ∀ k, ι k := fun k => (I.2.1 k).choose
  have hc : ∀ k, c k ∈ I.1 k := fun k => (I.2.1 k).choose_spec
  let p : MRingOver S ι := monomial (chartExp c d) 1
  have hph : IsMultiHomog p d := by
    refine GenTwistGenerated.isMultiHomog_monomial _ _ _ fun k => ?_
    simp [chartExp]
  have hpm : p ∈ KH.cellMon S I.1 := by
    change monomial (chartExp c d) 1 ∈ _
    rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul]
    refine Submonoid.prod_mem _ fun q hq => Submonoid.pow_mem _ (Submonoid.subset_closure ?_) _
    have hq' : q.2 = c q.1 := by
      by_contra h
      simp [chartExp, h] at hq
    obtain ⟨k, i⟩ := q
    simp only at hq'
    subst hq'
    exact ⟨k, c k, hc k, rfl⟩
  have hpq : Ideal.Quotient.mk V p ∈ KH.quotPart S V (fun k => (d k : ℤ)) :=
    Submodule.subset_span ⟨p, ⟨fun k => Int.natCast_nonneg (d k), by simpa using hph⟩, rfl⟩
  have h1q : (1 : MRingOver S ι ⧸ V) ∈ KH.quotPart S V 0 :=
    Submodule.subset_span ⟨1, ⟨fun _ => le_rfl, GenTwistGenerated.isMultiHomog_one _ fun _ => rfl⟩, map_one _⟩
  refine ⟨1, fun _ _ => LocalizedModule.mk (Ideal.Quotient.mk V p) 1,
    fun _ => LocalizedModule.mk 1 ⟨p, hpm⟩,
    fun _ => GenTwistGenerated.mem_cechZc_zero (fun J => ?_) (GenTwistGenerated.cechD_const _),
    fun _ => ?_, ?_⟩
  · refine GenTwistGenerated.mk_mem_locPart _ _ 0 (GenTwistGenerated.isMultiHomog_one _ fun _ => rfl) ?_
    convert hpq using 2
    funext k
    simp
  · refine GenTwistGenerated.mk_mem_locPart _ _ d hph ?_
    convert h1q using 2
    funext k
    simp
  · have e : Ideal.Quotient.mk V p = (⟨p, hpm⟩ : KH.cellMon S I.1) • (1 : MRingOver S ι ⧸ V) :=
      ((Algebra.smul_def p (1 : MRingOver S ι ⧸ V)).trans (mul_one _)).symm
    refine (Fin.sum_univ_one _).trans ?_
    refine LocalizedModule.mk_mul_mk.trans ?_
    calc LocalizedModule.mk (1 * Ideal.Quotient.mk V p) (⟨p, hpm⟩ * 1)
        = LocalizedModule.mk ((⟨p, hpm⟩ : KH.cellMon S I.1) • (1 : MRingOver S ι ⧸ V)) ⟨p, hpm⟩ := by
          rw [one_mul, mul_one, e]
      _ = LocalizedModule.mk 1 1 := LocalizedModule.mk_cancel _ _
      _ = 1 := OreLocalization.one_def.symm
end GroundTheory.Heights₂.Heights.HilbertSamuel.SerreGen
