-- Prove2me | solution 1 for Formalism.L2.G.Cmp.range_cmp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:34:51.172927+00:00
-- url     : https://prove2.me/submissions/014c7bf1-83ae-4879-bf04-3511be607cd5

import Definitions.hex_69.hex_e5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_OperatorsPreserveLattices
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_0f.hex_ae.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_YvRatOfValRat
import Theorems.hex_9a.hex_e8.Thm_Formalism_L2_G_Cmp_rat_mem
import Theorems.hex_d7.hex_c6.Thm_Formalism_L2_G_Cmp_evG_sep
import Theorems.hex_4f.hex_5f.Thm_Formalism_L2_G_Cmp_ratFn_iff
import Theorems.hex_1f.hex_d5.Thm_Formalism_L2_G_Cmp_cmp_mem_span
import Theorems.hex_fa.hex_66.Thm_Formalism_L2_G_Cmp_ValRat_all
import Theorems.hex_22.hex_86.Thm_Formalism_L2_G_Cmp_span_M_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.MainNotions.G Formalism.BasicNotions
variable {D : D7} (c : LatCmp D)
namespace Formalism.L2.G.Cmp
theorem _root_.solution (h : ValRat c) u (w : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w))
    (F : (D.gat u w hg).Fn) :
    (∃ x, c.cmp u w hg x = F) ↔
      F ∈ Submodule.span (D.gat u w hg).Kf ((D.gat u w hg).M : Set (D.gat u w hg).Fn) ∧
        RatFn (D.gat u w hg) (c.embW u w hg) F := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨cmp_mem_span c u w hg x, ValRat.all c h u w hg x⟩
  · rintro ⟨hF, hr⟩
    exact rat_mem (c.embW u w hg) (evG (D.gat u w hg)) (c.cmp u w hg) (evG_sep _) (c.cmp_smul u w hg)
      (fun x => (ratFn_iff _ _ _).1 (ValRat.all c h u w hg x)) (span_M_le c u w hg hF) ((ratFn_iff _ _ _).1 hr)
end Formalism.L2.G.Cmp
