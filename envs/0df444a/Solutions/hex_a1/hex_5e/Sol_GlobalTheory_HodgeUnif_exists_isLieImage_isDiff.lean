-- Prove2me | solution 1 for GlobalTheory.HodgeUnif.exists_isLieImage_isDiff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:50:19.729234+00:00
-- url     : https://prove2.me/submissions/be24cddd-f6aa-4dc9-b991-bf47e1a1daab

import Mathlib
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_52.hex_87.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsValLineLogNormAtIffEmbedding
import Definitions.hex_85.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsDiffSumSmulOfIsLieComb
import Definitions.hex_fe.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCombinationInHodgeFiltration
import Theorems.hex_a3.hex_18.Thm_GlobalTheory_HodgeUnif_isDiff_mul
import Theorems.hex_c8.hex_89.Thm_GlobalTheory_HodgeUnif_isDiff_smul
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_7a.hex_f1.Thm_GlobalTheory_ArchMetricCompare_isDiff_zero
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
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
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham
noncomputable section
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HodgeUnif
variable {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} {g : ℕ}
namespace GlobalTheory.HodgeUnif
theorem _root_.solution (hA : IsAbelianScheme A) (u : HolUnif A L g) (P : u.Λ →+ HdR A)
    (hP : ∀ x : u.Λ, ∃ v, IsLieImage (P x) v ∧ u.IsDiff x v) (c : u.Λ →₀ ℂ) :
    ∃ v, IsLieImage (c.sum fun x r ↦ r • P x) v ∧ u.IsDiff (c.sum fun x r ↦ r • (x : Fin g → ℂ)) v := by
  induction c using Finsupp.induction with
  | zero =>
    refine ⟨1, by simpa using isLieImage_one_iff.2 (zero_mem (Fil A)), ?_⟩
    simpa [Hom.one_def] using GlobalTheory.ArchMetricCompare.isDiff_zero u
  | single_add a b f _ _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    obtain ⟨v₀, hv₀, hd₀⟩ := hP a
    refine ⟨(GlobalTheory.GrpTangent.epsScale b ≫ v₀) * v, ?_, ?_⟩
    · rw [Finsupp.sum_add_index' (h := fun x r ↦ r • P x) (fun _ ↦ zero_smul ℂ _)
        (fun _ _ _ ↦ add_smul _ _ _), Finsupp.sum_single_index (h := fun x r ↦ r • P x) (zero_smul ℂ _)]
      exact (hv₀.smul b).add hv
    · rw [Finsupp.sum_add_index' (h := fun (x : u.Λ) (r : ℂ) ↦ r • (x : Fin g → ℂ)) (fun _ ↦ zero_smul ℂ _)
        (fun _ _ _ ↦ add_smul _ _ _),
        Finsupp.sum_single_index (h := fun (x : u.Λ) (r : ℂ) ↦ r • (x : Fin g → ℂ)) (zero_smul ℂ _)]
      exact isDiff_mul hA u (hv₀.smul b).1 hv.1 (isDiff_smul hA u hv₀.1 hd₀ b) hd
end GlobalTheory.HodgeUnif
