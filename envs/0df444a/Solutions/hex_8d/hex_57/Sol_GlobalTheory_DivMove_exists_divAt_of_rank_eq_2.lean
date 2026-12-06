-- Prove2me | solution 2 for GlobalTheory.DivMove.exists_divAt_of_rank_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T20:47:56.978991+00:00
-- url     : https://prove2.me/submissions/19fda5b9-3621-46a2-b4a3-2690a19410ce

import Mathlib
import Definitions.hex_f3.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisOfRegularForms
import Definitions.hex_de.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankWeightComponentEq
import Definitions.hex_6a.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalIsometry
import Definitions.hex_18.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabIffLoc
import Definitions.hex_d1.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivGOfLocalIsometry
import Definitions.hex_ea.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorSupportTransferRank
import Theorems.hex_76.hex_4d.Thm_GlobalTheory_DivMove_exists_place
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_ad.hex_f8.Thm_GlobalTheory_DivTransport_divG_of_local_isometry
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_8b.hex_0a.Thm_GlobalTheory_IsomTransport_transport
import Theorems.hex_26.hex_4a.Thm_GlobalTheory_LocalIsometryEqualRank_exists_local_isometry
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult Formalism.IndefR.Links GlobalTheory.SphPar
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.DivMove
namespace GlobalTheory.DivMove
theorem _root_.solution : ∀ {D : D7} (V V' : HSp D) (P : HeightOneSpectrum (𝓞 D.host.E)) (e f : Formalism.L2.Theta.AE D) (ϖ : D.host.E) (d : List ℤ) (α : GA D V), V'.rank = V.rank → IsPrimeIdem P e f → SuppF V f α → DivAt V e ϖ d α → ∃ α' : GA D V', SuppF V' f α' ∧ DivAt V' e ϖ d α' := by
  intro D V V' P e f ϖ d α hr hP hα hd
  obtain ⟨v, hf, hfe⟩ := exists_place hP
  obtain ⟨φ, ψ, h1, h2, hJ, hL⟩ := GlobalTheory.LocalIsometryEqualRank.exists_local_isometry D V V' hr v
  obtain ⟨α', hs, hm, -⟩ :=
    GlobalTheory.IsomTransport.transport D.host.F D.host.E D.sp.cm V V' v f φ ψ hf h1 h2 hL hJ α hα
  exact ⟨α', hs, hd.1.trans hr.symm,
    GlobalTheory.DivTransport.divG_of_local_isometry D.host.F D.host.E D.sp.cm V V' v f φ ψ hf h1 h2 hL hr e ϖ
      (fun i => d.getD i.1 0) α α' hfe hm hd.2⟩
end GlobalTheory.DivMove
