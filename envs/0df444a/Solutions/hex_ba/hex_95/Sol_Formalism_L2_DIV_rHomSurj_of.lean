-- Prove2me | solution 1 for Formalism.L2.DIV.rHomSurj_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:28:58.761142+00:00
-- url     : https://prove2.me/submissions/e4d994c6-b1b9-4ed0-8e60-e8749f7d480c

import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_5e.hex_1a.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_LevelSubgroupFiniteAdelicStandard
import Definitions.hex_8e.hex_04.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stabstd
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_6a.hex_2c.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEasy
import Definitions.hex_53.hex_7d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEquiv
import Definitions.hex_17.hex_37.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stdform
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_3b.hex_a3.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsDual
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Theorems.hex_be.hex_17.Thm_Formalism_L2_DIV_rh_emb_mem_blkOf
import Theorems.hex_bd.hex_54.Thm_Formalism_L2_DIV_upper_left_block_embed
import Theorems.hex_dc.hex_b5.Thm_Formalism_L2_DIV_mem_parLev
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
namespace Formalism.L2.DIV
theorem _root_.solution (h : RedSurj) : RHomSurj := by
  classical
  intro F E _ _ _ _ _ _ hc LL _ n J L β D T hU hβ hg hq hT hdis y
  obtain ⟨x, hx, hred⟩ := h F E hc n J L β T hU hβ hT
    (fun PP => if hP : PP.1 ∈ D.Pg then rh_emb D.hr (y ⟨PP.1, hP⟩) else 1)
  have hred' : ∀ (PP : Pl E) (_ : PP ∈ T),
      redFn β PP x = if hP : PP ∈ D.Pg then rh_emb D.hr (y ⟨PP, hP⟩) else 1 := fun PP hP => hred ⟨PP, hP⟩
  have hpar : x ∈ parLev hc J β D := by
    refine mem_parLev.2 ⟨hx.1, hx.2, fun PP hP => ?_, fun PP hP => ?_⟩
    · rw [hred' PP (hg hP), dif_pos hP]
      exact rh_emb_mem_blkOf D.hr D.t _
    · have hn : PP ∉ D.Pg := Finset.disjoint_right.1 hdis hP
      rw [hred' PP (hq hP), dif_neg hn]
      exact Subgroup.one_mem _
  refine ⟨⟨x, hpar⟩, ?_⟩
  funext PP
  show upperLeftBlock D.hr (redFn β PP.1 x) = y PP
  rw [hred' PP.1 (hg PP.2), dif_pos PP.2]
  exact upper_left_block_embed D.hr _
end Formalism.L2.DIV
