-- Prove2me | solution 1 for Formalism.MainNotions.DIV.HookProducts.AdmPtTw.Pt_integralT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:55:29.212167+00:00
-- url     : https://prove2.me/submissions/20e0494f-a3a9-4cdc-a69f-0e35541380fd

import Mathlib
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Definitions.hex_82.hex_14.Def_Formalism_LocalToGlobal_HilbertRowConditions_RowPin
import Definitions.hex_c1.hex_80.Def_Formalism_SharpRestriction_Divisibility_HookProducts_AdmPtTw
import Theorems.hex_39.hex_9d.Thm_Formalism_MainNotions_DIV_HookProducts_AdmPtTw_Pt_locT
import Theorems.hex_c5.hex_60.Thm_Formalism_BasicNotions_D7_inLoc_of_mem_locW
import Theorems.hex_6a.hex_13.Thm_Formalism_BasicNotions_MemberForms_PtL_spec
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_f9.hex_c5.Thm_Formalism_MainNotions_product_first_zeroth_parts_mem_of_forall_inLoc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Ker NumberField
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.HookProducts Formalism.MainNotions.DIV.HookProducts.AdmPtTw
variable {D : D7} {T : TwForms D} {u : D.what₂.Word} {μ : D.what₂.Tup}
namespace Formalism.MainNotions.DIV.HookProducts.AdmPtTw
theorem _root_.solution (P : PendTw D T u μ) (h4 : ∀ τ, Formalism.MainNotions.PrimeDegreeVariant.IsBr (Nm_succ D.R) (lamTr D u τ) (sgTr D u τ) (P.br τ))
    (hPF : ∀ φ ∈ (T.fm u μ).Fi D.R.m, PtT D u μ φ ∈ (T.fm u μ).ptC) (h : (T.fm u μ).PRat) :
    (T.fm u μ).PtilIntegral h := by
  intro x hx
  refine mem_of_forall_inLoc _ _ (fun p => ?_)
  obtain ⟨y, hy, hy'⟩ := Pt_locT P h4 hPF (D.plEq.symm p) x (Submodule.subset_span hx)
  have e : y = (T.fm u μ).PtL h x := (T.fm u μ).ptEmb_inj (by rw [hy', (T.fm u μ).PtL_spec h x]; rfl)
  have := D.inLoc_of_mem_locW (D.plEq.symm p) (T.fm u μ).ptLat.L y hy
  rwa [Equiv.apply_symm_apply, e] at this
end Formalism.MainNotions.DIV.HookProducts.AdmPtTw
