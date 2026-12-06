-- Prove2me | solution 2 for GlobalTheory.LowerBoundCompare.density_separated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:51:26.334583+00:00
-- url     : https://prove2.me/submissions/c6776755-d901-47f7-9383-ddf19d4789a6

import Mathlib
import Definitions.hex_c4.hex_32.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHLAM
import Definitions.hex_a3.hex_31.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FrameNormRestrictedDensity
import Definitions.hex_63.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConjCmHostRootNeSelf
import Definitions.hex_38.hex_17.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NotRestrDensityRescale
import Theorems.hex_4a.hex_66.Thm_GlobalTheory_LowerBoundCompare_supPTGe_rescale
import Theorems.hex_1e.hex_86.Thm_GlobalTheory_LowerBoundCompare_not_restrDensity_rescale
import Theorems.hex_76.hex_b8.Thm_GlobalTheory_LowerBoundCompare_exists_small_integer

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
open GlobalTheory GlobalTheory.LowerBoundCompare
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.T0 GlobalTheory.IndefiniteRowSideFullHecke.FrameNormRestrictedDensity
variable {D : D7} {T : Core D}
variable {j : ℕ}
namespace GlobalTheory.LowerBoundCompare
theorem _root_.solution (h : LawsCore T) (hG : GenFrEx (T.Q.Xo j) T.Q.c) (fn : FrameNorms T j)
    (yP : GenericFrames T j) (ka : WeightFamilies.Wt D j) (hn : ka.n ≠ 0) (v w : InfinitePlace T.Q.c.F) (hvw : w ≠ v)
    (H : SupPTGe h j hG fn yP ka) (Z : Comp (T.Q.Xo j) T.Q.c)
    (hle : ∀ (σ : T.Q.c.F →+* ℂ) (G : (recB h).Cusp j ka),
      genSup hG fn yP ka (G : T.R j) Z σ ≤ (recB h).supN j ka σ G)
    (F : (recB h).Cusp j ka) (hF : F ∈ (recB h).Mlat j ka) (hZ : evC hG Z (F : T.R j) ≠ 0) :
    ∃ fn' : FrameNorms T j, SupPTGe h j hG fn' yP ka ∧ ¬ RestrDensity h j hG fn' yP ka := by
  obtain ⟨a, ha, hw⟩ := exists_small_integer T.Q.c.F v w hvw
  exact ⟨rescale fn (a : T.Q.c.F), supPTGe_rescale h hG fn yP ka a ha H,
    not_restrDensity_rescale h hG fn yP ka hn _ _ hw Z (hle _) F hF hZ⟩
end GlobalTheory.LowerBoundCompare
