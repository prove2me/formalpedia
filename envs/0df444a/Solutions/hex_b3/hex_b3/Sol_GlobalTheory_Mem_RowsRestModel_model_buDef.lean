-- Prove2me | solution 1 for GlobalTheory.Mem.RowsRestModel.model_buDef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:11:33.948185+00:00
-- url     : https://prove2.me/submissions/5a8ace1e-5ba9-42c4-b2c0-0a94eb3624a8

import Mathlib
import Definitions.hex_89.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RowsRestWordColumnUnitBaseTuple
import Definitions.hex_89.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMemberFormsNonempty
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_13.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ModelLamPDef
import Theorems.hex_7d.hex_40.Thm_GlobalTheory_Mem_RowsRestModel_trunc_self
import Theorems.hex_63.hex_41.Thm_GlobalTheory_Mem_RowsRestModel_trunc_trunc
import Theorems.hex_77.hex_65.Thm_GlobalTheory_Mem_RowsRestModel_mdim_self
import Theorems.hex_09.hex_d6.Thm_GlobalTheory_Mem_RowsRestModel_congr_symm_eq
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.RowsRestModel
open Formalism.BasicNotions NumberField
variable {B : Base}
namespace GlobalTheory.Mem.RowsRestModel
theorem _root_.solution {C : Cols B} {d : C.Tup → ℕ} (h : Fits C d) (n₀ a : ℕ) :
    Rows.BuDef (model h (d C.mu0) n₀ a).what₂ := by
  have hd : ∀ j (x : Eu (mdim (d C.mu0) (d C.mu0) j)),
      (model h (d C.mu0) n₀ a).what₂.downTo C.mu0 j x = trunc _ (d C.mu0) x := by
    intro j
    induction j with
    | zero => exact fun x => (trunc_self _ x).symm
    | succ j ih =>
      intro x
      exact (ih (trunc _ _ x)).trans (trunc_trunc ((mdim_self _ _).trans (mdim_self _ _).symm) x)
  intro u φ F _
  have hi : (model h (d C.mu0) n₀ a).what₂.iota C.mu0 F = F := by
    refine (hd B.R.m _).trans ?_
    erw [congr_symm_eq (mdim_m B.R (d C.mu0) (d C.mu0)) F]
    exact (trunc_trunc (mdim_self _ _).symm _).trans (trunc_self _ _)
  erw [hi]
  refine ((model h (d C.mu0) n₀ a).perCol_base_eq_PtilCol u φ F).trans ?_
  show _ = (C.mem u).P.PtilCol _ ((h.mt0 u).some.symm (trunc _ _ F))
  erw [trunc_self]
  rfl
end GlobalTheory.Mem.RowsRestModel
