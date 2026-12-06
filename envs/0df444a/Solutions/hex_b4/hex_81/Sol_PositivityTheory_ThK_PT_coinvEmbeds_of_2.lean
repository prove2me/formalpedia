-- Prove2me | solution 2 for PositivityTheory.ThK.PT.coinvEmbeds_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:05:06.243237+00:00
-- url     : https://prove2.me/submissions/e1e1c10d-8f6f-4a88-9bac-6294e34faa4f

import Definitions.hex_21.hex_24.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_HypothesesAtTripleLoc
import Definitions.hex_ff.hex_29.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_ExistsEigenLift
import Definitions.hex_81.hex_98.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_HypothesesAtTriple
import Theorems.hex_bb.hex_8c.Thm_PositivityTheory_ThK_PT_augAt_eq
import Theorems.hex_12.hex_98.Thm_PositivityTheory_ThK_PT_sec_eq_zero_iff
import Theorems.hex_79.hex_bd.Thm_PositivityTheory_ThK_PT_isSplitPair
import Theorems.hex_af.hex_7b.Thm_PositivityTheory_ThK_PT_exists_loc
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_4d.hex_74.Thm_GlobalTheory_AmpleLocal_Sc_exists_loc
import Theorems.hex_0b.hex_76.Thm_GlobalTheory_AmpleLocal_exists_loc
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_27.hex_d3.Thm_GlobalTheory_SectionRingIso_exists_loc
import Theorems.hex_d6.hex_e0.Thm_PositivityTheory_ThK_PT_isField_Ev
import Theorems.hex_0e.hex_31.Thm_PositivityTheory_ThK_PT_isQuad_Ev
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThK
open scoped Matrix TensorProduct
open NumberField IsDedekindDomain Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.UG (IsInertAt)
open PositivityTheory.ThK.PT
attribute [local instance] GlobalTheory.LocalData.complRel
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
attribute [local instance] PositivityTheory.ThK.PT.locField
attribute [local instance] PositivityTheory.ThK.PT.charZeroFv
attribute [local instance] PositivityTheory.ThK.PT.invTwoFv
attribute [local instance] PositivityTheory.ThK.PT.modTopEv
variable {a a' : ℕ} {B : Base F E} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W} {v : Pl F}
  {w : HeightOneSpectrum (𝓞 E)}
namespace PositivityTheory.ThK.PT
theorem _root_.solution (p1 : CoinvHyp) (h1 : LocPairEx) (h2 : SiegelTransport) (h3 : LinearAct) : CoinvEmbeds := by
  intro F E _ _ _ _ _ σ B a a' G X om om' hT v w hw hv m Cy hL
  obtain ⟨ψv, χ, dv, omv, dv', omv', L, L', c1, c2, c3⟩ := exists_loc h1 hT hw hv
  have hσ := hT.base.cm
  refine ⟨fun l hl h0 φ hφ => ?_, fun l hl h0 φ hφ => ?_⟩
  · rw [augAt_eq L, ← sec_eq_zero_iff L l hφ]
    exact p1 _ _ _ ψv (isField_Ev hw) (isQuad_Ev hσ v) c1 c2 _ _ _ _ _ _ dv _ _ _ _ l c3
      (isSplitPair L h2 h3 hσ hw hT.geo.hV hT.geo.hW c1 c2 hT.chars.resβ rfl hL hl h0) φ hφ
  · rw [augAt_eq L', ← sec_eq_zero_iff L' l hφ]
    exact p1 _ _ _ ψv (isField_Ev hw) (isQuad_Ev hσ v) c1 c2 _ _ _ _ _ _ dv' _ _ _ _ l c3
      (isSplitPair L' h2 h3 hσ hw hT.geo.hV' hT.geo.hW c1 c2 hT.chars.resα rfl hL hl h0) φ hφ
end PositivityTheory.ThK.PT
