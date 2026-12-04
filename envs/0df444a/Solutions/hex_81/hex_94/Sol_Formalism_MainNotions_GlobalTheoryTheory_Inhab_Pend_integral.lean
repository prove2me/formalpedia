-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.Inhab.Pend_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:23:08.002673+00:00
-- url     : https://prove2.me/submissions/a3b2dddb-d706-45ac-b1d6-e4e8e3e42f5d

import Mathlib
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_aa.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FormalGroupJets
import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_8a.hex_2d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LocalCountingBounds
import Definitions.hex_13.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_ZetaZeroFreeRegion
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_bc.hex_68.Def_Formalism_SharpRestriction_GlobalSchurBounds_KernelEntryData
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_ba.hex_52.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardIntegralLatticeExists
import Theorems.hex_79.hex_ab.Thm_Formalism_MainNotions_GlobalTheoryTheory_Inhab_emb_mem_Fi
import Theorems.hex_25.hex_68.Thm_Formalism_MainNotions_GlobalTheoryTheory_Inhab_blk_IntSpan
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_33.hex_8c.Thm_Formalism_MainNotions_product_first_zeroth_parts_delSq_wSh


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.MainNotions.GlobalTheoryTheory.Inhab
open Formalism.BasicNotions Formalism.MainNotions
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.GlobalTheoryTheory.Inhab
theorem _root_.solution {D : D7} {u : D.what₂.Word} (P : product_first_zeroth_parts.Pend D u) (h4 : product_first_zeroth_parts.ArchimedeanSignatureMatching P)
    (w : D.what₂.places.Pl) (x : ((D.fm u).lat D.R.m).V) (hx : x ∈ (D.fm u).S D.R.m w)
    (hC : product_first_zeroth_parts.Pt D u ((D.fm u).emb D.R.m x) ∈ (D.fm u).ptC) :
    ∃ y ∈ (D.fm u).SP w, (D.fm u).ptEmb y = product_first_zeroth_parts.Pt D u ((D.fm u).emb D.R.m x) := by
  refine (P.pt_co w _ hC).2 fun c => ?_
  rw [P.Pt_eq w _ (emb_mem_Fi D u D.R.m x) c]
  refine blk_IntSpan D w _ _ P.br (fun τ f hf => ?_) _ (P.lat_co w x hx c)
  have h := (h4 τ).1 f (by unfold product_first_zeroth_parts.lamTr; rw [product_first_zeroth_parts.delSq_wSh]; exact hf)
  unfold product_first_zeroth_parts.sgTr at h
  rwa [product_first_zeroth_parts.delSq_wSh] at h
end Formalism.MainNotions.GlobalTheoryTheory.Inhab
