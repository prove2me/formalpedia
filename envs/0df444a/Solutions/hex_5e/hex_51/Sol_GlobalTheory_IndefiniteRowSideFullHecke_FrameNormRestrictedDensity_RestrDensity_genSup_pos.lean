-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.FrameNormRestrictedDensity.RestrDensity.genSup_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:07:00.426126+00:00
-- url     : https://prove2.me/submissions/a95ea910-6458-491a-93e3-7312b80f3cc5

import Mathlib
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_cc.hex_42.Def_Formalism_LocalToGlobal_ProjectiveLattices_XcLat
import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_a3.hex_31.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FrameNormRestrictedDensity
import Theorems.hex_9c.hex_83.Thm_Formalism_L2_Pj_evalAt_zero
import Theorems.hex_fa.hex_cd.Thm_Formalism_L2_Pj_supN_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.FrameNormRestrictedDensity
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {D : D7} {T : Core D}
namespace GlobalTheory.IndefiniteRowSideFullHecke.FrameNormRestrictedDensity
namespace RestrDensity
theorem _root_.solution {h : LawsCore T} {j : ℕ} {hG : GenFrEx (T.Q.Xo j) T.Q.c} {fn : FrameNorms T j}
    {yP : GenericFrames T j} {ka : WeightFamilies.Wt D j} (H : RestrDensity h j hG fn yP ka) (F : (recB h).Cusp j ka)
    (hF : F ∈ (recB h).Mlat j ka) (Z : Comp (T.Q.Xo j) T.Q.c) (hZ : evC hG Z F.1 ≠ 0) (σ : T.Q.c.F →+* ℂ) :
    0 < genSup hG fn yP ka F.1 Z σ := by
  obtain ⟨F', -, ⟨h1, -⟩, h2⟩ := H F hF Z hZ
  refine lt_of_lt_of_le (lt_of_le_of_ne ((recB h).supN_nonneg j ka σ F') fun h0 => hZ ?_) (h2 σ)
  have : F' = 0 := ((recB h).supN_eq_zero j ka σ F').1 h0.symm
  rw [← h1, this]
  exact evalAt_zero _ _ _
end RestrDensity
end GlobalTheory.IndefiniteRowSideFullHecke.FrameNormRestrictedDensity
