-- Prove2me | solution 1 for GlobalTheory.Hk3.SplitMatch.exists_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T18:04:25.806794+00:00
-- url     : https://prove2.me/submissions/d39a2363-a342-4e0a-908f-84f3afbaca81

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalLabelOperatorsOnHyperspecialFixedVectorStatement
import Definitions.hex_ba.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardInversePrimeRepsIntegralRightMulHecke
import Definitions.hex_a5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAnti
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_b1.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ElementaryDivisorsInvHeckeElementSplitPlace
import Definitions.hex_9c.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DivisorsAtInvDualLabelAndStabilizerMulStatement
import Definitions.hex_d6.hex_67.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaVacuumHeckeIdentitySplitPlace
import Theorems.hex_16.hex_f9.Thm_GlobalTheory_Hk3_SplitMatch_sphOp_of
import Theorems.hex_5f.hex_21.Thm_GlobalTheory_Hk3_SplitMatch_splitLab_pairwise
import Theorems.hex_e1.hex_74.Thm_GlobalTheory_Hk3_SplitMatch_dual_splitLab_pairwise
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_76.hex_36.Thm_GlobalTheory_SplitDivisors_divAt_inv_of_isHeckeElt
import Theorems.hex_cb.hex_aa.Thm_GlobalTheory_SplitHeckeLabel_splitLab_pairwise
import Theorems.hex_94.hex_fa.Thm_GlobalTheory_SplitHecke_Stab_suppAt_inv
import Theorems.hex_33.hex_ba.Thm_GlobalTheory_SplitHecke_suppAt_inv
import Theorems.hex_4c.hex_60.Thm_GlobalTheory_SplitPlace_split_local
import Theorems.hex_bf.hex_0d.Thm_GlobalTheory_SplitPlace_suppAt_inv
import Theorems.hex_cb.hex_59.Thm_GlobalTheory_T_divisorsAt_inv_dualLabel_and_stabilizer_mul
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.Hk3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.SplitMatch
open Formalism.L2.NTheta
variable {D : D7}
namespace GlobalTheory.Hk3.SplitMatch
theorem _root_.solution {P : Pl D.host.E} {e : AE D} (he : IsIdemAt e P) {ϖ : 𝓞 D.host.E} (h1 : ϖ ∈ P.asIdeal)
    (h2 : ϖ ∉ P.asIdeal ^ 2) (V : HSp D) : ∃ (α : ℕ → GA D V) (R R' : ℕ → Finset (GA D V)),
      (∀ j, j ≤ V.rank → IsHeckeElt V e (ϖ : D.host.E) j (α j) ∧ (∀ γ ∈ R j, SuppAt e V γ) ∧
        IsCosetRep V (locPart V (KsphC V ∅) e) (α j) (R j)) ∧
      (∀ j, j ≤ V.rank → IsHeckeElt V e (ϖ : D.host.E) j (α j) ∧ (∀ γ ∈ R' j, SuppAt e V γ) ∧
        IsCosetRep V (locPart V (KsphC V ∅) e) (α j)⁻¹ (R' j)) ∧
      (∀ j, j ≤ V.rank → SphOp V P (dualLab (splitLab V.rank j)) (R j)) ∧
      ∀ j, j ≤ V.rank → SphOp V P (splitLab V.rank j) (R' j) := by
  obtain ⟨-, hrep, hH⟩ := GlobalTheory.SplitPlace.split_local V P e he
  have h0 : (ϖ : D.host.E) ≠ 0 := fun h => h2 (by
    rw [show ϖ = 0 from Subtype.ext h]; exact zero_mem _)
  choose! α hα using (hH ϖ h1 h2).1
  choose! ρ hρ using hrep
  have hD := fun j hj => GlobalTheory.SplitDivisors.divAt_inv_of_isHeckeElt V P e ϖ j (α j) he h1 h2 hj (hα j hj)
  have s := fun j hj => (hα j hj).2.1
  have s' := fun j hj => GlobalTheory.SplitHecke.suppAt_inv (s j hj)
  refine ⟨α, fun j => ρ (α j), fun j => ρ (α j)⁻¹, fun j hj => ⟨hα j hj, hρ _ (s j hj)⟩,
    fun j hj => ⟨hα j hj, hρ _ (s' j hj)⟩, fun j hj => ?_, fun j hj => ?_⟩
  · refine sphOp_of he h1 h2 (dual_splitLab_pairwise _ _) (s j hj) ?_ (hρ _ (s j hj)).1 (hρ _ (s j hj)).2
    have := (GlobalTheory.T.divisorsAt_inv_dualLabel_and_stabilizer_mul V e _ _ _ he.1.1 h0 (hD j hj)).1
    rwa [inv_inv] at this
  · exact sphOp_of he h1 h2 (splitLab_pairwise _ _) (s' j hj) (hD j hj) (hρ _ (s' j hj)).1 (hρ _ (s' j hj)).2
end GlobalTheory.Hk3.SplitMatch
