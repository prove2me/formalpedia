-- Prove2me | solution 1 for GlobalTheory.FinTypesRows.minf_adm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:51:06.19448+00:00
-- url     : https://prove2.me/submissions/65078c14-f142-4937-ac25-cf0297f8f952

import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_3c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFiniteClass
import Definitions.hex_d4.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RePosOfIsMultIP
import Definitions.hex_be.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffSetIntegralNat
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_93.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PostOnMemGoodPart
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_cd.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealisationPrincipalLevelEqCoreLevelOpen
import Definitions.hex_8b.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryCongruenceConjContainsCongruenceStatement
import Definitions.hex_17.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCongruenceLevelMapsIntoLatticeCongruenceStatement
import Definitions.hex_7a.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrincipalCongruenceLevelContainedStatement
import Definitions.hex_fb.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLatticeCongruenceInLevelCharacterOneStatement
import Definitions.hex_af.hex_08.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchurPairingInvariantUnderStandardGroupStatement
import Definitions.hex_67.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothAdmissibleUnitaryMemSupIsotypicPartsStatement
import Definitions.hex_e1.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelVectorSumOfIsotypicPiecesStatement
import Definitions.hex_53.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowFiniteTypesIsotypicPartsSpanOrthogonal
import Theorems.hex_7d.hex_67.Thm_GlobalTheory_FinTypesRows_mult_of_minf
import Theorems.hex_1a.hex_f1.Thm_Formalism_IndefR_principalLevelFrame_actM_apply
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
open GlobalTheory GlobalTheory.FinTypesRows
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} {θ : InfFam D} {M : DSModel V S} {n : ℕ}
variable (μ : Measure (GA D V)) (𝓕 : Set (GA D V))
namespace GlobalTheory.FinTypesRows
theorem _root_.solution (P : principalLevelFrame.RowPsi V n) (hH : HCAll D) (hV : V.SigOK) (hθ : IsInfFam θ)
    (hU : ∀ N : ℕ, 0 < N → ∃ U : Subgroup (GA D V), IsOpen (U : Set (GA D V)) ∧ ∀ k ∈ U, k ∈ GfC V → k ∈ principalLevelFrame.levN P N)
    (N : ℕ) (hN : 0 < N) :
    FiniteDimensional ℂ ↥(Submodule.span ℂ {x | x ∈ principalLevelFrame.Minf θ P M ∧
      ∀ κ, Formalism.L2.NG.Cong D.host.E n N κ → principalLevelFrame.actM P M κ x = x}) := by
  have hfd : FiniteDimensional ℂ (Mult θ M (principalLevelFrame.levN P N) (fun _ => 1)) := by
    obtain ⟨U, hUo, hUk⟩ := hU N hN
    exact hH V hV S θ M _ _ hθ ⟨U, hUo, fun k hk hkf => ⟨hUk k hk hkf, rfl⟩⟩
  have hle : Submodule.span ℂ {x | x ∈ principalLevelFrame.Minf θ P M ∧
      ∀ κ, Formalism.L2.NG.Cong D.host.E n N κ → principalLevelFrame.actM P M κ x = x} ≤ Mult θ M (principalLevelFrame.levN P N) (fun _ => 1) := by
    refine Submodule.span_le.2 ?_
    rintro x ⟨hx, hfix⟩
    refine mult_of_minf P hx fun v k hk g => ?_
    obtain ⟨κ, hκ, rfl⟩ := hk
    have := congrFun (congrArg (fun T : MMap M => T v) (hfix κ hκ)) g
    rw [principalLevelFrame.actM_apply] at this
    rw [this, one_mul]
  exact Submodule.finiteDimensional_of_le hle
end GlobalTheory.FinTypesRows
