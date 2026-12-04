-- Prove2me | solution 1 for Formalism.L2.Col.GSDBC.finiteDimensional
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:41:07.147059+00:00
-- url     : https://prove2.me/submissions/5f675d95-2f28-44c2-bfda-6d2f4ee67fcd

import Mathlib
import Definitions.hex_d4.hex_6a.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSLin
import Definitions.hex_c4.hex_e3.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSSplit
import Theorems.hex_3e.hex_6c.Thm_Formalism_L2_Col_GSDBC_lift_sum
import Theorems.hex_91.hex_66.Thm_Formalism_L2_Col_GSDBC_mem_span_lift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV
variable {K L : Type} [Field K] [NumberField K] [StarRing K] [Field L] [NumberField L] [StarRing L] {ι : K →+* L}
  {S : GSD K} {S' : GSD L} (b : GSDBC ι S S')
open Formalism.L2.Col.GSDBC
variable {b}
variable (b)
include b
namespace Formalism.L2.Col.GSDBC
theorem _root_.solution (F : CoefFrame ι) [FiniteDimensional K S.EqFun] : FiniteDimensional L S'.EqFun := by
  classical
  let B := Module.finBasis K S.EqFun
  have hsp : ⊤ ≤ Submodule.span L (Set.range fun i => b.lift (B i)) := by
    intro φ' _
    have h := mem_span_lift (b := b) (F := F) φ'
    refine Submodule.span_le.2 ?_ h
    rintro _ ⟨φ, rfl⟩
    rw [← B.sum_repr φ, lift_sum]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  exact ⟨⟨Finset.univ.image fun i => b.lift (B i), by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact eq_top_iff.2 hsp⟩⟩
end Formalism.L2.Col.GSDBC
