-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Nil.Fib1.isLat_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:28:07.507026+00:00
-- url     : https://prove2.me/submissions/a7f64634-d06f-4a90-bf59-51bd455ef50b

import Definitions.hex_08.hex_8d.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_IntegralPartFibres_Zpart
import Definitions.hex_61.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzLocallyConstantSupport
import Definitions.hex_fb.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormalizedAbsCharacterization
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_bc.hex_26.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_LocallyCompactAEf
import Definitions.hex_5f.hex_76.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_IntegralPartFibres_ContinuousLinearMat
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_a8.hex_01.Thm_Formalism_PairingDivisionLocalBalance_GeV_int
import Theorems.hex_41.hex_8a.Thm_Formalism_PairingDivisionLocalBalance_GeV_sub
import Theorems.hex_2e.hex_52.Thm_GlobalTheory_Chamber_IsOrth_sub
import Theorems.hex_32.hex_b3.Thm_GlobalTheory_FinWeil_IsHeis_ne_zero
import Theorems.hex_d8.hex_bd.Thm_GlobalTheory_HasQExpansion_sub
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_4b.hex_76.Thm_GlobalTheory_NbVec_IntE_sub
import Theorems.hex_b4.hex_e7.Thm_GlobalTheory_SplitHecke_IntM_sub
import Theorems.hex_54.hex_87.Thm_P2M_Formalism_L2_PjFree_regular__int_f20b464cd2c4
import Theorems.hex_4f.hex_b3.Thm_P2M_Formalism_L2_Pj_regular__int_b2f6c2b2cf1a
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub
import Theorems.hex_9c.hex_a4.Thm_UpperTheory_MUQ_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open Matrix GroundTheory.Automorphic.Whittaker GlobalTheory.SplitWeil MeasureTheory Filter Topology
open scoped Pointwise ENNReal NNReal
namespace PositivityTheory.RgUd.TP.Nil.Fib1
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
private theorem mem_smul_addSubgroup_iff' (c : k) (L : AddSubgroup (Matrix (Fin n) (Fin n) k)) (x : Matrix (Fin n) (Fin n) k) :
    x ∈ c • L ↔ ∃ y ∈ L, c • y = x := Iff.rfl
section Coord
variable (Z : Subalgebra k (Matrix (Fin n) (Fin n) k))
end Coord
section Index
end Index
end PositivityTheory.RgUd.TP.Nil.Fib1
end
end

set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic.Whittaker GlobalTheory.SplitWeil MeasureTheory Filter Topology
open scoped Pointwise ENNReal NNReal
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil PositivityTheory.RgUd.TP.Nil.Fib1
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace PositivityTheory.RgUd.TP.Nil.Fib1
theorem _root_.solution {Z : Subalgebra k (Matrix (Fin n) (Fin n) k)} {L : AddSubgroup (Matrix (Fin n) (Fin n) k)}
    (hL : IsLat Z L) (t : kˣ) : IsLat Z ((t : k) • L) := by
  have ht : (t : k) ≠ 0 := t.ne_zero
  obtain ⟨U, hUo, hU0, hUL⟩ := hL.nhd
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := (mem_smul_addSubgroup_iff' _ _ _).mp hx
    exact Z.smul_mem (hL.sub hy) _
  · have h : (((t : k) • L : AddSubgroup _) : Set (Matrix (Fin n) (Fin n) k)) = (fun y => (t : k) • y) '' (L : Set _) := by
      ext x
      exact mem_smul_addSubgroup_iff' _ _ _
    rw [h]
    exact hL.cpt.image (continuous_const_smul _)
  · refine ⟨(t : k) • U, hUo.smul₀ ht, ⟨0, hU0, smul_zero _⟩, ?_⟩
    rintro x ⟨⟨u, hu, rfl⟩, hx⟩
    have huZ : u ∈ Z := by
      have h1 := Z.smul_mem hx (t : k)⁻¹
      rwa [inv_smul_smul₀ ht] at h1
    exact (mem_smul_addSubgroup_iff' _ _ _).mpr ⟨u, hUL ⟨hu, huZ⟩, rfl⟩
  · intro a ha x hx
    obtain ⟨y, hy, rfl⟩ := (mem_smul_addSubgroup_iff' _ _ _).mp hx
    exact (mem_smul_addSubgroup_iff' _ _ _).mpr ⟨a • y, hL.int a ha y hy, smul_comm _ _ _⟩
end PositivityTheory.RgUd.TP.Nil.Fib1
