-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.UnramifiedTrace.valSame_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:42:55.305551+00:00
-- url     : https://prove2.me/submissions/9a4b4845-9d36-4371-a46c-2cad16b3d21f

import Definitions.hex_aa.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_DUAllOfSameTe
import Definitions.hex_d6.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_MulLatticeOne
import Theorems.hex_04.hex_79.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedTrace_pt_agree1
import Theorems.hex_8d.hex_b8.Thm_Formalism_GrowthSums_KapPrime_u1
import Theorems.hex_0a.hex_72.Thm_Formalism_GrowthSums_KapPrime_u2
import Theorems.hex_98.hex_20.Thm_Formalism_GrowthSums_KapPrime_u3
import Theorems.hex_ef.hex_ca.Thm_Formalism_GrowthSums_KapPrime_u4
import Theorems.hex_1f.hex_dc.Thm_Formalism_GrowthSums_KapPrime_u5
import Theorems.hex_25.hex_46.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedTrace_comp_cmp
import Theorems.hex_6c.hex_1e.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedTrace_comp_of_moves
import Theorems.hex_0a.hex_18.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedTrace_dn_fwd
import Theorems.hex_1a.hex_8e.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedTrace_ptLat_holds
import Theorems.hex_c8.hex_2a.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedTrace_ptz_val
import Theorems.hex_5f.hex_70.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedTrace_val_of_mem
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.UnramifiedTrace
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0 NumberField IsDedekindDomain Matrix
  Formalism.UG
open scoped TensorProduct Classical
variable {D : D7} {u : D.what₂.Word}
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 400000
namespace Formalism.L2.GlobalTheoryTheory.UnramifiedTrace
theorem _root_.solution (T : Forms0 D u) : ValSame T := by
  intro v c G hG g η κ μ g' η' κ' μ' y hP hP'
  obtain ⟨_, γ, hD, z, γ1, κ1, hz1, hU, hpt⟩ := hP
  obtain ⟨_, γ', hD', z', γ1', κ1', hz1', hU', hpt'⟩ := hP'
  obtain ⟨u1, u2, u3, u4, u5, -⟩ := hU
  obtain ⟨u1', u2', u3', u4', u5', -⟩ := hU'
  have H1 := comp_of_moves T v c g γ η κ hD.1 hD.2.1 hD.2.2.1 hD.2.2.2.1 z γ1 μ κ1 u1 u2 u3 u4 u5
  have H3 := comp_of_moves T v c g' γ' η' κ' hD'.1 hD'.2.1 hD'.2.2.1 hD'.2.2.2.1 z' γ1' μ' κ1' u1' u2' u3' u4' u5'
  have hg1 := (ptz_val T hD z _ hpt).trans hz1
  have hg3 := (ptz_val T hD' z' _ hpt').trans hz1'
  obtain ⟨s1, hs1, hw1, hy1⟩ := hpt
  obtain ⟨s3, hs3, hw3, hy3⟩ := hpt'
  have hlat := le_antisymm (ptLat_holds T v c _ _ s1 s3 hw1 hw3 hs1 hs3 y hy1 hy3)
    (ptLat_holds T v c _ _ s3 s1 hw3 hw1 hs3 hs1 y hy3 hy1)
  have hm := comp_cmp T v c _ _ _ _ g g' _ _ (hcomp T η κ μ) (hcomp T η' κ' μ') _ _ H1 H3 hlat
    (dn_fwd T hD z.1 z.2) (pt_agree1 T v c _ s1 hw1 hs1 y hy1 g g' hg1 hg3)
  exact val_of_mem T v (T.cls0.y c) (hcomp T η' κ' μ') (hcomp T η κ μ) H3.1 H1.1 hm G hG
end Formalism.L2.GlobalTheoryTheory.UnramifiedTrace
