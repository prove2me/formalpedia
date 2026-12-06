-- Prove2me | solution 1 for PositivityTheory.ThK.PT.coinvEmbeds_of
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:35:15.862811+00:00
-- url     : https://prove2.me/submissions/422aa29d-ac96-42d4-9bf7-2a61392e942a

import Definitions.hex_21.hex_24.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_HypothesesAtTripleLoc
import Definitions.hex_ff.hex_29.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_ExistsEigenLift
import Definitions.hex_81.hex_98.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_HypothesesAtTriple
import Theorems.hex_bb.hex_8c.Thm_PositivityTheory_ThK_PT_augAt_eq
import Theorems.hex_af.hex_7b.Thm_PositivityTheory_ThK_PT_exists_loc
import Theorems.hex_d6.hex_e0.Thm_PositivityTheory_ThK_PT_isField_Ev
import Theorems.hex_0e.hex_31.Thm_PositivityTheory_ThK_PT_isQuad_Ev
import Theorems.hex_79.hex_bd.Thm_PositivityTheory_ThK_PT_isSplitPair
import Theorems.hex_12.hex_98.Thm_PositivityTheory_ThK_PT_sec_eq_zero_iff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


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
theorem solution (p1 : CoinvHyp) (h1 : LocPairEx) (h2 : SiegelTransport) (h3 : LinearAct) : CoinvEmbeds := by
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
