-- Prove2me | solution 1 for GlobalTheory.WeightLie.moveMat_diag_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T14:58:07.486358+00:00
-- url     : https://prove2.me/submissions/13174961-8640-4a63-b3a0-35308f1807c5

import Mathlib
import Definitions.hex_09.hex_c4.Def_Formalism_LocalToGlobal_ProjectiveLattices_PetersonNormSubspace
import Definitions.hex_ad.hex_7e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompOrd
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_52.hex_b6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PairUnfoldPfA
import Definitions.hex_c0.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CabsDiagEqOne
import Definitions.hex_c3.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameMulTriangularOrthonormal
import Definitions.hex_43.hex_01.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NormWcharEqNormBchar
import Theorems.hex_45.hex_5c.Thm_GlobalTheory_PerBor_moveMat_diag
import Theorems.hex_7b.hex_78.Thm_GlobalTheory_PerMove_bor_diag_ne
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Topology ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj
open scoped Matrix
open GlobalTheory GlobalTheory.WeightLie
open ReciprocityTheory.ChartRestriction.G GlobalTheory.FrameNormLie
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g : ℕ}
namespace GlobalTheory.WeightLie
theorem _root_.solution {Ψ : Finset (E →+* ℂ)} (q : ℕ) (idx : Fin g ≃ Ψ × Fin r) {b : Frame Ψ r}
    (hb : b ∈ Bor Ψ r) (j : Fin g) : PerBor.moveMat q idx b j j ≠ 0 := by
  rw [PerBor.moveMat_diag _ idx hb]
  split_ifs
  · exact PerMove.bor_diag_ne hb _ _
  · exact inv_ne_zero (PerMove.bor_diag_ne hb _ _)
end GlobalTheory.WeightLie
