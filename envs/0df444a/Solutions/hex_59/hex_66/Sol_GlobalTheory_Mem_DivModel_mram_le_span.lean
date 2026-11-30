-- Prove2me | solution 1 for GlobalTheory.Mem.DivModel.mram_le_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:00:19.084129+00:00
-- url     : https://prove2.me/submissions/46682d09-36b6-401a-a666-914f2f83b4d2

import Mathlib
import Definitions.hex_0b.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NuInRange
import Definitions.hex_8c.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsDivStage
import Theorems.hex_3c.hex_5e.Thm_GlobalTheory_Mem_DivModel_ker_rational
import Theorems.hex_11.hex_43.Thm_GlobalTheory_Mem_DivModel_span_image_le
import Theorems.hex_75.hex_f0.Thm_GlobalTheory_Mem_DivModel_nm_rat
import Theorems.hex_d5.hex_fc.Thm_Formalism_BasicNotions_descend_spec
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.DivModel
open Formalism.BasicNotions NumberField IsDedekindDomain TensorProduct
variable {R : Ranks} {LL : Type} [Field LL] [NumberField LL] [StarRing LL] {embLL : LL →+* ℂ}
  {Pl : Rows.Places LL} {Tau : Type} [Fintype Tau] {hc : Tau → HCParam R}
  {C : ColumnChain R Tau hc} {A : ColumnsAtT R C} {P : PeriodMap R C}
  (M : MemberForms LL embLL Pl Tau hc C A P)
namespace GlobalTheory.Mem.DivModel
theorem _root_.solution : A.Mram ≤ Submodule.span ℂ (M.emb 0 '' (M.ramSub : Set (M.lat 0).V)) := by
  intro φ hφ
  have hsp : Submodule.span ℂ (Set.range (fun a => M.emb 0 ((M.lat 0).b a))) = A.Mu0 :=
    (M.emb_basis 0).2.trans M.Fi_zero
  have h := ker_rational embLL (M.emb 0) (M.lat 0).b (M.emb_basis 0).1 A.Nm
    (fun v => descend (M.emb 0) (M.emb 0) (M.emb_inj 0) (A.Nm v) (nm_rat M v))
    (fun v x => descend_spec _ _ _ _ _ x) φ (hsp ▸ hφ.1) (fun v => (Submodule.mem_iInf _).1 hφ.2 v)
  refine Submodule.span_mono (Set.image_mono fun x hx => ?_) h
  refine ⟨hsp ▸ span_image_le embLL (M.emb 0) (M.lat 0).b x, (Submodule.mem_iInf _).2 fun v => ?_⟩
  rw [LinearMap.mem_ker, ← descend_spec (M.emb 0) (M.emb 0) (M.emb_inj 0) (A.Nm v) (nm_rat M v), hx v, map_zero]
end GlobalTheory.Mem.DivModel
