-- Prove2me | solution 1 for GlobalTheory.FinPl.SetCut.grp_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T06:06:47.04679+00:00
-- url     : https://prove2.me/submissions/34f8adc5-e8ac-4d71-b46d-ba94a0b2adee

import Mathlib
import Definitions.hex_11.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HzUnit
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_18.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OneSubIdemQMulSelf
import Definitions.hex_11.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousIdempotentCutIsClosedScaledKernelStatement
import Definitions.hex_c3.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryIdempotentCutMemFourierJacobiBesselGroupStatement
import Definitions.hex_87.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsCompactOpenLatticeStabilizerAtPlacesStatement
import Definitions.hex_8a.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InLatticeStabilizerAtPlacesIffPlaceSetProdStatement
import Definitions.hex_61.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryFiniteAdelicGroupSplitFinitePlaceSet
import Theorems.hex_4a.hex_2e.Thm_GlobalTheory_FinPl_SetCut_grpAt_le_grpOff
import Theorems.hex_f8.hex_e3.Thm_GlobalTheory_FinPl_SetCut_GfC_inf_grpOff
import Theorems.hex_2f.hex_6d.Thm_GlobalTheory_FinPl_SetCut_comm_Q
import Theorems.hex_bf.hex_c1.Thm_GlobalTheory_FinPl_SetCut_isClosed_of_idem
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_bc.hex_58.Thm_GlobalTheory_FinPl_SetCut_idemQ_mul_self
import Theorems.hex_56.hex_20.Thm_GlobalTheory_FinPl_SetCut_mem_idAt_Q_iff
import Theorems.hex_60.hex_ea.Thm_GlobalTheory_FinPl_SetCut_mem_idAt_Qc_iff
import Theorems.hex_9a.hex_e0.Thm_GlobalTheory_FinPl_SetCut_one_sub_idemQ_mul_self
import Theorems.hex_49.hex_3b.Thm_GlobalTheory_T_exists_compactOpen_latticeStabilizerAtPlaces
import Theorems.hex_bd.hex_b1.Thm_GlobalTheory_T_inLatticeStabilizerAtPlaces_iff_placeSet_prod
import Theorems.hex_eb.hex_0d.Thm_GlobalTheory_T_unitaryIdempotentCut_mem_fourierJacobi_besselGroup
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.FinPl
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.SetCut
variable {D : D7}
namespace GlobalTheory.FinPl.SetCut
theorem _root_.solution : ∀ (D : D7) (V : HSp D) (Q : Finset (Pl D)), IsClosed (grpAt V (· ∈ Q) : Set (GA D V)) ∧ IsClosed (grpAt V (· ∉ Q) : Set (GA D V)) ∧ grpAt V (· ∈ Q) ≤ GfC V ∧ grpAt V (· ∉ Q) ≤ GfC V ∧ (∀ a ∈ grpAt V (· ∈ Q), ∀ b ∈ grpAt V (· ∉ Q), a * b = b * a) ∧ (∃ e : (grpAt V (· ∈ Q) × grpAt V (· ∉ Q)) ≃ₜ GfC V, ∀ p, (e p : GA D V) = p.1 * p.2) ∧ (∀ P P' : Pl D → Prop, (∀ p, P p → ¬ P' p) → grpAt V P ≤ grpOff V P') ∧ (∀ P : Pl D → Prop, GfC V ⊓ grpOff V P = grpAt V fun p => ¬ P p) ∧ (∀ (L : Lat V), IsSelfDualC V L → ∀ P : Pl D → Prop, (∃ K : Subgroup (GA D V), (∀ g, g ∈ K ↔ InK V L P g) ∧ IsCompact (K : Set (GA D V)) ∧ IsOpen ((K.subgroupOf (grpAt V P) : Subgroup _) : Set (grpAt V P))) ∧ ∀ κ, InK V L P κ ↔ ∃ a b, InK V L (fun p => P p ∧ p ∈ Q) a ∧ InK V L (fun p => P p ∧ p ∉ Q) b ∧ κ = a * b) ∧ ∀ (V₀ : HSp D) (ρ : ℕ) (d : HypDec V V₀ ρ), (∀ a ∈ grpAt V (· ∈ Q), ∀ b ∈ grpAt V (· ∉ Q), a * b ∈ jacGrp d → a ∈ jacGrp d ∧ b ∈ jacGrp d) ∧ ∀ (A L : HSp D) (o : OrthDec V₀ A L), ∀ a ∈ grpAt V (· ∈ Q), ∀ b ∈ grpAt V (· ∉ Q), a * b ∈ besGrp d o → a ∈ besGrp d o ∧ b ∈ besGrp d o := by
  intro D V Q
  refine ⟨isClosed_of_idem V _ _ (mem_idAt_Q_iff Q), isClosed_of_idem V _ _ (mem_idAt_Qc_iff Q), grpAt_le_GfC V _,
    grpAt_le_GfC V _, fun a ha b hb => comm_Q V Q ha hb, ⟨splitHomeo V Q, fun _ => rfl⟩, grpAt_le_grpOff V,
    GfC_inf_grpOff V, fun L hL P => ⟨GlobalTheory.T.exists_compactOpen_latticeStabilizerAtPlaces D V L hL P, GlobalTheory.T.inLatticeStabilizerAtPlaces_iff_placeSet_prod D V L P Q⟩, fun V₀ ρ d => ⟨?_, ?_⟩⟩
  · intro a ha b hb h
    exact ⟨cutG_left V Q ha hb ▸ (GlobalTheory.T.unitaryIdempotentCut_mem_fourierJacobi_besselGroup D V V₀ ρ d _ (idemQ_mul_self Q)).1 _ h,
      cutG_right V Q ha hb ▸ (GlobalTheory.T.unitaryIdempotentCut_mem_fourierJacobi_besselGroup D V V₀ ρ d _ (one_sub_idemQ_mul_self Q)).1 _ h⟩
  · intro A L o a ha b hb h
    exact ⟨cutG_left V Q ha hb ▸ (GlobalTheory.T.unitaryIdempotentCut_mem_fourierJacobi_besselGroup D V V₀ ρ d _ (idemQ_mul_self Q)).2 A L o _ h,
      cutG_right V Q ha hb ▸ (GlobalTheory.T.unitaryIdempotentCut_mem_fourierJacobi_besselGroup D V V₀ ρ d _ (one_sub_idemQ_mul_self Q)).2 A L o _ h⟩
end GlobalTheory.FinPl.SetCut
