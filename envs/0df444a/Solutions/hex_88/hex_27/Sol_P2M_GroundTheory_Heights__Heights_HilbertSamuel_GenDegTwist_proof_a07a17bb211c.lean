-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenDegTwist_proof_a07a17bb211c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:28:46.845261+00:00
-- url     : https://prove2.me/submissions/8654c164-926b-485e-9eab-3eee9bb47360

import Mathlib
import Definitions.hex_02.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPerturb
import Definitions.hex_6c.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenericFibreVar
import Definitions.hex_57.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGeneratedOne
import Definitions.hex_68.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGeneratedMixedNonneg
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_0f.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PDivPrincipalDegree
import Definitions.hex_99.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenDegTwist
import Theorems.hex_1a.hex_a4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_intNumMultilinear_apply_ef5521722e0e
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_f8.hex_08.Thm_P2M_GroundTheory_Heights__Heights_Bridge_isMultiProjPrime_iff_45652a79ccb6
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_fb.hex_64.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_relDim_of_ringKrullDim_eq_d98df862f27b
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
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1
noncomputable section
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace GenDegTwist
theorem _root_.solution (hFib : GenOnFibres.Statement) (hVar : GenericFibreVar.Statement)
    (hOne : GeneratedOne.Statement) (hNonneg : GeneratedMixedNonneg.Statement) :
    GenDegTwist.Statement := by
  intro K _ ι _ Ω _ y D a n w p q hV hw hgw hpos hq
  let _ : LinearOrder K := LinearOrder.lift' (Fintype.equivFin K) (Fintype.equivFin K).injective
  let _ : ∀ k, LinearOrder (ι k) := fun k =>
    LinearOrder.lift' (Fintype.equivFin (ι k)) (Fintype.equivFin (ι k)).injective
  have hGa := (hFib K ι Ω y a n w hw hgw).1
  have hPV := hVar K ι Ω y D hV
  have hP := (Bridge.isMultiProjPrime_iff _).mpr hPV.1
  have hd : FieldNumbers.relDim (KH.genIdeal y) = D := by
    rw [FieldNumbers.relDim_of_ringKrullDim_eq _ _ hPV.2]
    simp only [Nat.cast_add, add_sub_cancel_right]
    rfl
  set f := intNumMultilinear (KH.genIdeal y) D hP.multiHomog hP.relevant hd with hf
  have hg : ∀ b, genDeg (mCoordIdeal y) D b = f (fun _ => b) := fun b => by
    rw [hf, intNumMultilinear_apply, genDeg]
    congr
  have key : ∀ s : Finset (Fin D), 0 ≤ f (s.piecewise (fun _ => a) fun _ _ => 1) := by
    intro s
    have := hNonneg ℚ K ι (KH.genIdeal y) D (s.piecewise (fun _ => a) fun _ _ => 1) hPV fun i => by
      by_cases hi : i ∈ s
      · simpa [Finset.piecewise, hi] using hGa
      · simpa [Finset.piecewise, hi] using hOne ℚ K ι (KH.genIdeal y)
    rw [hf, intNumMultilinear_apply]
    convert this
  rw [hg] at hpos ⊢
  have hsplit : (fun _ : Fin D => (q : ℤ) • a + fun _ => (p : ℤ)) =
      (fun _ : Fin D => (q : ℤ) • a) + fun _ : Fin D => (p : ℤ) • fun _ : K => (1 : ℤ) := by
    funext i k
    simp
  rw [hsplit, f.map_add_univ]
  refine Finset.sum_pos' (fun s _ => ?_) ⟨Finset.univ, Finset.mem_univ _, ?_⟩
  · have hs : s.piecewise (fun _ : Fin D => (q : ℤ) • a) (fun _ => (p : ℤ) • fun _ : K => (1 : ℤ)) =
        fun i => (if i ∈ s then (q : ℤ) else p) • s.piecewise (fun _ => a) (fun _ _ => 1) i := by
      funext i
      by_cases hi : i ∈ s <;> simp [hi]
    rw [hs, f.map_smul_univ]
    exact smul_nonneg (Finset.prod_nonneg fun i _ => by split_ifs <;> positivity) (key s)
  · rw [Finset.piecewise_univ, show (fun _ : Fin D => (q : ℤ) • a) = fun i => (q : ℤ) • (fun _ : Fin D => a) i
      from rfl, f.map_smul_univ]
    exact smul_pos (Finset.prod_pos fun _ _ => by exact_mod_cast hq) hpos
end GenDegTwist
end GroundTheory.Heights₂.Heights.HilbertSamuel
