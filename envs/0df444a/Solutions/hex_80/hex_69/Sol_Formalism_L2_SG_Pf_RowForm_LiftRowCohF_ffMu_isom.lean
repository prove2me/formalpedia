-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RowForm.LiftRowCohF.ffMu_isom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:30:28.859576+00:00
-- url     : https://prove2.me/submissions/8222b1ca-a6cb-4ece-a2f5-fb8fd607513d

import Mathlib
import Definitions.hex_02.hex_8e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_LiftRowCohT
import Definitions.hex_25.hex_14.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_LiftRowCohF
import Theorems.hex_cc.hex_6d.Thm_Formalism_L2_SG_Pf_RowForm_LiftRowCohF_ffP_mem
import Theorems.hex_db.hex_a4.Thm_Formalism_L2_SG_Pf_RowForm_LiftRowCohF_ff_hyp
import Theorems.hex_3b.hex_c7.Thm_Formalism_L2_SG_Pf_RowForm_LiftRowCohF_ff_split_eval
import Theorems.hex_2f.hex_05.Thm_Formalism_L2_SG_Pf_RowForm_LiftRowCohF_ffMu_eq
import Theorems.hex_59.hex_70.Thm_Formalism_L2_SG_Pf_RowForm_LiftRowCohF_ff_orth_part
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_df.hex_59.Thm_P2M_PI_DCRelEquiv_UnitaryGroupMassFormula_gmap_mul__68e6ad09550b
import Theorems.hex_a2.hex_b9.Thm_P2M_PI_UnitaryGroupMassFormula_BetaModX_gmap_mul__e9fd65a91f33
import Theorems.hex_b3.hex_9e.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_isom_app
import Theorems.hex_1d.hex_24.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_mem_orth_iff
import Theorems.hex_a9.hex_98.Thm_PI_SRW_mem_orth_iff
import Theorems.hex_eb.hex_f9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
  Formalism.L2.SG.Saturated
open PI.DCRelEquiv.UnitaryGroupMassFormula (mem_orth_iff isom_app gmap_mul')
open LiftRowCohT
open Formalism.L2.SG.Pf.RowForm.LiftRowCohF
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {e f : Fin r → S.V}
namespace Formalism.L2.SG.Pf.RowForm.LiftRowCohF
theorem _root_.solution {x g : Fin r → S.V} (hee : ∀ a b, S.hT (e a) (e b) = 0) (hff : ∀ a b, S.hT (f a) (f b) = 0)
    (hef : ∀ a b, S.hT (e a) (f b) = if a = b then 1 else 0)
    (hfe : ∀ a b, S.hT (f a) (e b) = if a = b then 1 else 0)
    (hxx : ∀ a b, S.hT (x a) (x b) = 0) (hgg : ∀ a b, S.hT (g a) (g b) = 0)
    (hxg : ∀ a b, S.hT (x a) (g b) = if a = b then 1 else 0) (hxH : ∀ a, x a ∈ ffH e f)
    (hgH : ∀ a, g a ∈ ffH e f) (v v' : S.V) :
    S.hT (ffMu e f x g v) (ffMu e f x g v') = S.hT v v' := by
  have heH : ∀ a, e a ∈ ffH e f := fun a => Submodule.subset_span (Or.inl ⟨a, rfl⟩)
  have hfH : ∀ a, f a ∈ ffH e f := fun a => Submodule.subset_span (Or.inr ⟨a, rfl⟩)
  have ho := ff_orth_part hee hff hef hfe v
  have ho' := ff_orth_part hee hff hef hfe v'
  have key : S.hT v v' = S.hT (v - ffP e f (ffC f v) (ffC e v)) (v' - ffP e f (ffC f v') (ffC e v')) +
      ∑ a, (starRingEnd E (ffC f v a) * ffC e v' a + starRingEnd E (ffC e v a) * ffC f v' a) := by
    conv_lhs => rw [← sub_add_cancel v (ffP e f (ffC f v) (ffC e v)),
      ← sub_add_cancel v' (ffP e f (ffC f v') (ffC e v'))]
    rw [ff_split_eval ho ho' (ffP_mem heH hfH _ _) (ffP_mem heH hfH _ _), ff_hyp hee hff hef]
  rw [ffMu_eq e f x g v, ffMu_eq e f x g v',
    ff_split_eval ho ho' (ffP_mem hxH hgH _ _) (ffP_mem hxH hgH _ _), ff_hyp hxx hgg hxg, key]
end Formalism.L2.SG.Pf.RowForm.LiftRowCohF
