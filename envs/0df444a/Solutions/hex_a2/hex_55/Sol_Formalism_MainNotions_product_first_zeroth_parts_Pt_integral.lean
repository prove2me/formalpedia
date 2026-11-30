-- Prove2me | solution 1 for Formalism.MainNotions.product_first_zeroth_parts.Pt_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:42:44.041803+00:00
-- url     : https://prove2.me/submissions/40ac7d01-254a-4eaa-af48-a819b29d2577

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_31.hex_02.Def_Formalism_GL3MeanSquares_PrimeOrderRamificationResults
import Definitions.hex_a8.hex_3f.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_OrthSum
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_aa.hex_da.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Pc
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Theorems.hex_a4.hex_d0.Thm_Formalism_MainNotions_product_first_zeroth_parts_Pt_loc
import Theorems.hex_f9.hex_c5.Thm_Formalism_MainNotions_product_first_zeroth_parts_mem_of_forall_inLoc
import Theorems.hex_c5.hex_60.Thm_Formalism_BasicNotions_D7_inLoc_of_mem_locW
import Theorems.hex_6a.hex_13.Thm_Formalism_BasicNotions_MemberForms_PtL_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts
open Formalism.BasicNotions Classical NumberField
open Formalism.LogVandermondeBounds.product_first_zeroth_parts (pair opU opD nmV nmP trV trP opGs opGsStar opFF diaP diaV)
variable (D : D7) (u : D.what₂.Word)
attribute [instance] Unf.LcFin
variable {D u}
variable (D u)
variable {D u}
variable (D u)
variable {D u}
variable (D u)
variable {D u}
variable (D u)
attribute [instance] FreeT.XFin FreeT.act
variable {D u}
variable (D u)
variable {D u}
namespace Formalism.MainNotions.product_first_zeroth_parts
theorem _root_.solution (P : Pend D u) (h4 : ArchimedeanSignatureMatching P) (hPF : ∀ φ ∈ (D.fm u).Fi D.R.m, Pt D u φ ∈ (D.fm u).ptC)
    (h : (D.fm u).PRat) : (D.fm u).PtilIntegral h := by
  intro x hx
  refine mem_of_forall_inLoc _ _ (fun p => ?_)
  obtain ⟨y, hy, hy'⟩ := Pt_loc P h4 hPF (D.plEq.symm p) x (Submodule.subset_span hx)
  have e : y = (D.fm u).PtL h x := (D.fm u).ptEmb_inj (by rw [hy', (D.fm u).PtL_spec h x]; rfl)
  have := D.inLoc_of_mem_locW (D.plEq.symm p) (D.fm u).ptLat.L y hy
  rwa [Equiv.apply_symm_apply, e] at this
end Formalism.MainNotions.product_first_zeroth_parts
