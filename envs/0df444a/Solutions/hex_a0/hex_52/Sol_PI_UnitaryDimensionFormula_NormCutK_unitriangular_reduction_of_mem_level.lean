-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.NormCutK.unitriangular_reduction_of_mem_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T07:23:14.508483+00:00
-- url     : https://prove2.me/submissions/c8c14a81-a8d2-4b0f-9937-4f0658e57132

import Mathlib
import Definitions.hex_31.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IsUnitDetLeviM
import Definitions.hex_33.hex_79.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_UnitriangularReductionOfMemLevel
import Theorems.hex_f5.hex_14.Thm_PI_UnitaryDimensionFormula_NormCutK_res_of_Z_delta
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_4b.hex_d4.Thm_PI_UnitaryDimensionFormula_NormCutK_dual_beta_reference_congruence
import Theorems.hex_d0.hex_c8.Thm_PI_UnitaryDimensionFormula_NormCutK_levi_coe
import Theorems.hex_da.hex_59.Thm_PI_UnitaryDimensionFormula_NormCutK_resT_of_mem
import Theorems.hex_28.hex_bf.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_K_mv
import Theorems.hex_d9.hex_d7.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_Mb_Q
import Theorems.hex_d9.hex_1a.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_Mo_mono
import Theorems.hex_25.hex_71.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_hA_int
import Theorems.hex_54.hex_d6.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_hA_sub_right
import Theorems.hex_90.hex_7d.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_lt_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate TensorProduct
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix Formalism.L2.SG.TermOp Formalism.L2.SG.HidaSetting
  PI.UnitaryDimensionFormula.unitaryCongruence
open PI PI.UnitaryDimensionFormula PI.UnitaryDimensionFormula.NormCutK
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} (TR : TypedRed X)
namespace PI.UnitaryDimensionFormula.NormCutK
theorem _root_.solution {x : X.B.I.Gf} (hx : Good X x) (hk : x ∈ X.K2) (v : TR.Pl) :
    Formalism.L2.SG.GGMirabolic.IsUni D.R.k (levi TR x v) := by
  obtain ⟨hK, -, -, hc3⟩ := hk
  have hbwd : ∀ i, X.bwd i ∈ X.B.I.Lf := fun i => (X.vectorsInLattice.2.2 i).2
  have hbb : ∀ i j : Fin D.R.k, i ≠ j → ZMod' X.B.I X.B.g (hA X.B.I (X.bwd i) (X.bw j)) := by
    intro i j hij
    have h := X.bw_dual i j
    rwa [if_neg hij, sub_zero] at h
  have key : ∀ i j : Fin D.R.k, j ≤ i → leviM TR x v i j = if i = j then 1 else 0 := by
    intro i j hji
    have hmv : X.B.I.fmat x *ᵥ X.bw j ∈ X.B.I.Lf := K_mv X.B.I hK (X.vectorsInLattice.2.2 j).1
    have hc : hA X.B.I (X.bwd i) (X.B.I.fmat x *ᵥ X.bw j) ∈ IntAf X.B.I.F X.B.I.E :=
      hA_int X.B.I (hbwd i) hmv
    have hsub : Mo X.B.I X.B.g (Set.range X.e0 ∪ X.bw '' {l | l.1 < j.1}) ≤ Qs X.B.I X.B.g (X.bwd i) :=
      le_trans (Mo_mono X.B.I (Set.union_subset_union_right _
          (Set.image_mono (lt_sub (Fin.le_iff_val_le_val.mp hji)))))
        (Mb_Q X.B.I X.B.g X.e0 X.bw X.bwd hbwd (fun i a => dual_beta_reference_congruence i a) hbb i)
    have h2 : ZMod' X.B.I X.B.g (hA X.B.I (X.bwd i) ((X.B.I.fmat x - 1) *ᵥ X.bw j)) := hsub (hc3 j)
    have hZ : ZMod' X.B.I X.B.g (hA X.B.I (X.bwd i) (X.B.I.fmat x *ᵥ X.bw j) - if i = j then X.ew else 0) := by
      have e : hA X.B.I (X.bwd i) (X.B.I.fmat x *ᵥ X.bw j) - (if i = j then X.ew else 0) =
          (hA X.B.I (X.bwd i) (X.bw j) - if i = j then X.ew else 0) +
            hA X.B.I (X.bwd i) ((X.B.I.fmat x - 1) *ᵥ X.bw j) := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, hA_sub_right]
        ring
      rw [e]
      exact Z_add X.B.I X.B.g (X.bw_dual i j) h2
    show resT TR v (hA X.B.I (X.bwd i) (X.B.I.fmat x *ᵥ X.bw j)) = _
    rw [resT_of_mem TR v hc]
    exact res_of_Z_delta TR v hc (i = j) hZ
  show (∀ i : Fin D.R.k, ((levi TR x v : GL (Fin D.R.k) (TR.Fq v)) : Matrix (Fin D.R.k) (Fin D.R.k) (TR.Fq v)) i i = 1) ∧
    ∀ i j : Fin D.R.k, j < i →
      ((levi TR x v : GL (Fin D.R.k) (TR.Fq v)) : Matrix (Fin D.R.k) (Fin D.R.k) (TR.Fq v)) i j = 0
  rw [levi_coe TR hx v]
  exact ⟨fun i => by rw [key i i le_rfl, if_pos rfl],
    fun i j hji => by rw [key i j hji.le, if_neg (ne_of_lt hji).symm]⟩
end PI.UnitaryDimensionFormula.NormCutK
