-- Prove2me | solution 1 for PositivityTheory.KB.TwAG.at_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:54:16.254469+00:00
-- url     : https://prove2.me/submissions/f1948862-89d6-4107-892c-5827436fe26e

import Definitions.hex_e5.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PStab
import Definitions.hex_6e.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_SimplexCompact
import Definitions.hex_b7.hex_62.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_WhittakerSmoothForms_PosDefOfSphere
import Definitions.hex_3f.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SmoothCompositionIdentity_ContDiffAtComp
import Definitions.hex_74.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SmoothCompositionIdentity_MatOne
import Theorems.hex_46.hex_7c.Thm_PositivityTheory_KB_TwAG_mat_one
import Theorems.hex_99.hex_dd.Thm_PositivityTheory_KB_TwAG_core
import Theorems.hex_a9.hex_7d.Thm_PositivityTheory_KB_TwAG_exists_clm
import Theorems.hex_11.hex_c1.Thm_PositivityTheory_KB_WhittakerCocycle_pos_open_convex


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL Topology Filter
open scoped ContDiff
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.TwAG
open BlockInvariants
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
open ComplexOrder
namespace PositivityTheory.KB.TwAG
theorem _root_.solution {q : ℕ} (o : Form (HS L N) q) (ho : ∀ g, FInv o g) :
    ContDiffAt ℝ ∞ o (one L N).1 ∧ extDeriv o (one L N).1 = 0 := by
  obtain ⟨B, hB⟩ := exists_clm (b3 (L := L) (N := N))
  have hm : ∀ a b Y w, mat (B a b Y) w = (2 : ℝ)⁻¹ • (mat a w * mat Y w * mat b w + mat b w * mat Y w * mat a w) :=
    fun a b Y w => by rw [hB]; rfl
  refine core B _ ?_ (fun x y => HS_ext fun w => ?_) (fun y => HS_ext fun w => ?_) o ?_
  · refine ContinuousLinearMap.ext fun Y => HS_ext fun w => ?_
    rw [hm, mat_one, Matrix.mul_one, Matrix.one_mul]
    change _ = mat Y w
    module
  · simp only [mat_add, hm, mat_one, Matrix.mul_one, Matrix.one_mul]; module
  · simp only [mat_add, mat_smul, hm, mat_one, Matrix.mul_one, Matrix.one_mul]; module
  · filter_upwards [(PositivityTheory.KB.WhittakerCocycle.pos_open_convex L N).1.mem_nhds (one L N).2] with x hx
    let g : Gp L N := fun w => (hx w).isUnit.unit⁻¹
    have e : B x x = actL g := ContinuousLinearMap.ext fun Y => HS_ext fun w => by
      have h1 : (((g w)⁻¹ : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) = mat x w := by
        simp only [g, inv_inv]; exact IsUnit.unit_spec _
      rw [hm, mat_actL, h1, (mat_herm x w).eq]
      module
    rw [e]
    exact ho g _ (one L N).2
end PositivityTheory.KB.TwAG
