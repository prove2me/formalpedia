-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_exists_linearIndependent_of_generates_e760c5f9ca63
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:55:50.433216+00:00
-- url     : https://prove2.me/submissions/eff77227-6464-46d0-beee-f18ebdc2bafd

import Mathlib
import Definitions.hex_cc.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNefFibresAmple
import Definitions.hex_b5.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNefAmpleFibre
import Definitions.hex_ed.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftModel
import Definitions.hex_e2.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsSmoothMetricOfIsSmoothHerm
import Definitions.hex_69.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ExistsLinearIndependentOfGenerates
import Theorems.hex_31.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_isMultiHomog_aeval_linear_c23a477bf07d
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1
noncomputable section
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω]
omit [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
theorem _root_.solution (y : (Σ k, ι k) → Ω) (n : K → ℤ) {ι' : Type} [Fintype ι']
    (x' : ι' → Ω) (hmem : ∀ j, x' j ∈ chartLat y n 1) (hgen : KH.GeneratesOn y n x')
    (hbir : Birational (fun p : Σ _ : Unit, ι' => x' p.2)) :
    ∃ (ι'' : Type) (_ : Fintype ι'') (x'' : ι'' → Ω), (∀ j, x'' j ∈ chartLat y n 1) ∧
      LinearIndependent ℤ x'' ∧ KH.GeneratesOn y n x'' ∧ Birational (fun p : Σ _ : Unit, ι'' => x'' p.2) := by
  classical
  let L : Submodule ℤ Ω := Submodule.span ℤ (Set.range x')
  have : Module.Finite ℤ L := Module.Finite.span_of_finite ℤ (Set.finite_range x')
  let b := Module.Free.chooseBasis ℤ L
  let x'' : Module.Free.ChooseBasisIndex ℤ L → Ω := fun i => (b i : Ω)
  have hL : L ≤ (chartLat y n 1).toIntSubmodule :=
    Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hmem j)
  let cf : ι' → Module.Free.ChooseBasisIndex ℤ L → ℤ :=
    fun j => b.repr ⟨x' j, Submodule.subset_span ⟨j, rfl⟩⟩
  have hexp : ∀ j, x' j = ∑ i, (cf j i : Ω) * x'' i := by
    intro j
    have h := congrArg Subtype.val (b.sum_repr ⟨x' j, Submodule.subset_span ⟨j, rfl⟩⟩)
    rw [Submodule.coe_sum] at h
    refine h.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [Submodule.coe_smul, zsmul_eq_mul]
  refine ⟨_, inferInstance, x'', fun i => hL (b i).2, b.linearIndependent.map' L.subtype L.ker_subtype,
    fun c hc => ?_, fun s => ?_⟩
  · obtain ⟨u, hu, hsum⟩ := hgen c hc
    refine ⟨fun i => ∑ j, (cf j i : Ω) * u j, fun i => ?_, ?_⟩
    · exact Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _) (hu j)
    · rw [← hsum]
      calc ∑ i, (∑ j, (cf j i : Ω) * u j) * (x'' i * ∏ k, y ⟨k, c k⟩ ^ (-n k))
          = ∑ j, u j * ((∑ i, (cf j i : Ω) * x'' i) * ∏ k, y ⟨k, c k⟩ ^ (-n k)) := by
            simp only [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ j, u j * (x' j * ∏ k, y ⟨k, c k⟩ ^ (-n k)) :=
            Finset.sum_congr rfl fun j _ => by rw [← hexp j]
  · obtain ⟨d, g, h, hg, hh, hh0, hgh⟩ := hbir s
    let σ : MRing (fun _ : Unit => ι') →ₐ[ℤ] MRing (fun _ : Unit => Module.Free.ChooseBasisIndex ℤ L) :=
      aeval fun p => ∑ i, C (cf p.2 i) * X ⟨(), i⟩
    have hev : ∀ f, aeval (fun p : Σ _ : Unit, Module.Free.ChooseBasisIndex ℤ L => x'' p.2) (σ f) =
        aeval (fun p : Σ _ : Unit, ι' => x' p.2) f := by
      intro f
      rw [← AlgHom.comp_apply, comp_aeval]
      congr 2
      funext p
      simp [hexp p.2]
    refine ⟨d, σ g, σ h, isMultiHomog_aeval_linear cf hg, isMultiHomog_aeval_linear cf hh, ?_, ?_⟩
    · rw [hev]; exact hh0
    · rw [hev, hev]; exact hgh
end GroundTheory.Heights₂.Heights.HilbertSamuel
