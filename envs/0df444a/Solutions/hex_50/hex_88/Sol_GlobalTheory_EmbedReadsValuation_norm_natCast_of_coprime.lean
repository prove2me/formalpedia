-- Prove2me | solution 1 for GlobalTheory.EmbedReadsValuation.norm_natCast_of_coprime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:30:08.75373+00:00
-- url     : https://prove2.me/submissions/8c732a82-f399-435b-a9f7-36720336faa5

import Mathlib
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_a9.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEmbeddingPadicComplexInt
import Definitions.hex_35.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicEmbeddingOfDvr
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Pj
open GlobalTheory GlobalTheory.EmbedReadsValuation
namespace GlobalTheory.EmbedReadsValuation
theorem _root_.solution (l : ℕ) [Fact l.Prime] {n : ℕ} (hn : Nat.Coprime n l) : ‖(n : ℂ_[l])‖ = 1 := by
  have h := PadicComplex.norm_extends' l (n : ℚ_[l])
  rw [(Padic.norm_natCast_eq_one_iff).2 hn.symm, map_natCast, PadicComplex.coe_natCast] at h
  exact h
end GlobalTheory.EmbedReadsValuation
