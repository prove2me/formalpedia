-- Prove2me | solution 1 for Formalism.L2.Col.GSD.Dua.jOf_mem_Fi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-09T17:38:14.666394+00:00
-- url     : https://prove2.me/submissions/6eb01d46-5f57-47ca-8bf3-06995d814133

import Definitions.hex_8c.hex_ea.Def_Formalism_LocalToGlobal_Columns_TiedValFi
import Definitions.hex_b3.hex_4e.Def_Formalism_LocalToGlobal_Columns_RecordInst
import Definitions.hex_ca.hex_6d.Def_Formalism_LocalToGlobal_Columns_TiedPer
import Theorems.hex_c9.hex_23.Thm_Formalism_L2_Col_GSD_Ev_tr_sharp
import Theorems.hex_88.hex_00.Thm_Formalism_L2_Col_GSD_Dua_semi_apply
import Theorems.hex_0d.hex_02.Thm_Formalism_L2_Col_GSD_Dua_jOf_mem
import Theorems.hex_c4.hex_17.Thm_Formalism_L2_Col_GSD_Ev_mem_Fi_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
open Formalism.L2.Col.GSD
variable {K : Type} [Field K] [NumberField K] [StarRing K]
open Formalism.L2.Col.GSD.Dua
variable {S S' : GSD K} (P : Dua S S') (σ : K →+* ℂ)
variable {σ} (E : S.Ev σ) {ι : Type} [Fintype ι]
namespace Formalism.L2.Col.GSD.Dua
theorem _root_.solution (h : S.Ok) (hG : IsUnit E.gram.det) (b : ι → S'.EqFun) (z : ι → ℂ) : P.jOf E b z ∈ E.Fi := by
  rw [E.mem_Fi_iff h]
  intro c
  refine ⟨P.jOf_mem E b z c, fun γ hγ => ?_⟩
  unfold jOf
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul]
  congr 1
  refine E.tr_sharp h hG γ _ fun x => ?_
  rw [semi_apply, semi_apply]
  congr 1
  have e1 := (b a).2 (P.eG γ) (P.eD (S.outSec.rep c))
  rw [← P.smul, MulAction.mem_stabilizer_iff.1 hγ] at e1
  conv_lhs => rw [e1]
  exact P.inv γ x _
end Formalism.L2.Col.GSD.Dua
