-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ampleV_point_4243db018c0e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:53:41.710055+00:00
-- url     : https://prove2.me/submissions/a821e936-8893-4921-9da7-9a2b437a7365

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_46.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Reading
import Definitions.hex_ed.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftModel
import Theorems.hex_20.hex_47.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_cechC_one_subsingleton_d39e1fac166f
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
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
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
theorem _root_.solution (S : Type) [CommRing S] :
    KH.AmpleV S (⊥ : Ideal (MRingOver S PtIdx)) (fun _ => 1) := by
  classical
  have hX : IsMultiHomog (ι := PtIdx) (X ⟨(), 0⟩ : MRingOver S PtIdx) (fun _ => 1) := by
    intro m hm k
    rw [mem_support_iff, coeff_X] at hm
    split_ifs at hm with h
    · subst h
      simp [Finsupp.single_apply]
    · exact absurd rfl hm
  have h1 : IsMultiHomog (ι := PtIdx) (1 : MRingOver S PtIdx) (fun _ => 0) := by
    intro m hm k
    rw [mem_support_iff, coeff_one] at hm
    split_ifs at hm with h
    · subst h
      simp
    · exact absurd rfl hm
  refine ⟨1, le_rfl, ?_, fun e => ⟨0, fun c _ => ?_⟩⟩
  · intro I
    obtain ⟨i, hi⟩ := I.2.1 ()
    have hi0 : i = 0 := Subsingleton.elim (α := Fin 1) i 0
    subst hi0
    have hmon : (X ⟨(), 0⟩ : MRingOver S PtIdx) ∈ KH.cellMon S I.1 :=
      Submonoid.subset_closure ⟨(), 0, hi, rfl⟩
    refine ⟨1, fun _ _ => LocalizedModule.mk (Ideal.Quotient.mk ⊥ (X ⟨(), 0⟩)) 1,
      fun _ => LocalizedModule.mk 1 ⟨X ⟨(), 0⟩, hmon⟩, fun _ => ⟨?_, ?_⟩, fun _ => ?_, ?_⟩
    · intro J _
      refine Submodule.subset_span ⟨Ideal.Quotient.mk ⊥ (X ⟨(), 0⟩), 1, 0, ?_, ?_, rfl⟩
      · exact h1
      · refine Submodule.subset_span ⟨X ⟨(), 0⟩, ⟨fun _ => by simp, ?_⟩, rfl⟩
        intro m hm k
        have := hX m hm k
        simpa using this
    · have := cechC_one_subsingleton S (MRingOver S PtIdx ⧸ (⊥ : Ideal (MRingOver S PtIdx)))
      exact LinearMap.mem_ker.mpr (Subsingleton.elim _ _)
    · refine Submodule.subset_span ⟨1, ⟨X ⟨(), 0⟩, hmon⟩, fun _ => 1, hX, ?_, rfl⟩
      refine Submodule.subset_span ⟨1, ⟨fun _ => by simp, ?_⟩, map_one _⟩
      intro m hm k
      have := h1 m hm k
      simpa using this
    · rw [Fin.sum_univ_one, LocalizedModule.mk_mul_mk, one_mul, mul_one]
      have hq : (Ideal.Quotient.mk ⊥ (X ⟨(), 0⟩) : MRingOver S PtIdx ⧸ (⊥ : Ideal (MRingOver S PtIdx))) =
          (⟨X ⟨(), 0⟩, hmon⟩ : KH.cellMon S I.1) • (1 : MRingOver S PtIdx ⧸ (⊥ : Ideal (MRingOver S PtIdx))) := by
        rw [Submonoid.smul_def, Algebra.smul_def, mul_one]
        rfl
      rw [hq, LocalizedModule.mk_cancel]
      exact OreLocalization.one_def.symm
  · have := cechC_one_subsingleton S (MRingOver S PtIdx ⧸ (⊥ : Ideal (MRingOver S PtIdx)))
    refine ⟨fun a b => ?_⟩
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    rw [Subsingleton.elim a b]
end GroundTheory.Heights₂.Heights.HilbertSamuel
