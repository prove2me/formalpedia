-- Prove2me | solution 1 for GlobalTheory.Reidx.inSupp_of_near
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T20:17:48.097702+00:00
-- url     : https://prove2.me/submissions/c671dfd0-908c-45f2-84c7-2f6bb2dfc8b7

import Mathlib
import Definitions.hex_b7.hex_17.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsLevMeas
import Definitions.hex_91.hex_94.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TransferOn
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_d5.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalTwistDatumRenumberRowsColumns
import Theorems.hex_51.hex_92.Thm_GlobalTheory_Reidx_det_sub_lt
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto GlobalTheory.ChainTw
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (SplitProj IsProjAt IsIdemOf LiftsChar rdA grpCo frCo gAt)
open GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection (Blocks parahoric datum)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (phiQ linOm)
open ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.Reidx
open GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {A D D' : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D']
namespace GlobalTheory.Reidx
theorem _root_.solution {x y : Matrix (A ⊕ D) (A ⊕ D') k} (hx : InSupp x)
    (h : ∀ i j, valuation k (y i j - x i j) < 1) : InSupp y ∧
      valuation k (y.toBlocks₁₁.det - x.toBlocks₁₁.det) < 1 := by
  have hent : ∀ i j, y i j ∈ 𝒪[k] := fun i j => by
    have e : y i j = (y i j - x i j) + x i j := by ring
    rw [Valuation.mem_integer_iff, e]
    exact Valuation.map_add_le _ (h i j).le ((Valuation.mem_integer_iff _ _).1 (hx.1 i j))
  have hd : valuation k (y.toBlocks₁₁.det - x.toBlocks₁₁.det) < 1 :=
    det_sub_lt _ _ (fun i j => hent _ _) (fun i j => hx.1 _ _) (fun i j => h _ _)
  refine ⟨⟨hent, ?_, fun i j => ?_⟩, hd⟩
  · have e : y.toBlocks₁₁.det = x.toBlocks₁₁.det + (y.toBlocks₁₁.det - x.toBlocks₁₁.det) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [hx.2.1]; exact hd), hx.2.1]
  · have e : y (.inr i) (.inl j) = (y (.inr i) (.inl j) - x (.inr i) (.inl j)) + x (.inr i) (.inl j) := by ring
    rw [e]
    exact Valuation.map_add_lt _ (h _ _) (hx.2.2 i j)
end GlobalTheory.Reidx
