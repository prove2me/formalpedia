-- Prove2me | solution 1 for GlobalTheory.BorelChar.borel_diagonal_negative
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:45:52.280224+00:00
-- url     : https://prove2.me/submissions/3312fcbe-896c-449c-ab02-e1c2dee628dd

import Mathlib
import Definitions.hex_49.hex_54.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameEx
import Definitions.hex_56.hex_96.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameExBor
import Definitions.hex_46.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_EvaluationLawsGenericFramesAtlasHold
import Definitions.hex_e9.hex_37.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NormDiagEqNormBdiag
import Definitions.hex_3b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ProdSplitConjugateEmbeddings
import Theorems.hex_28.hex_65.Thm_GlobalTheory_BorelChar_conjEmb_conjEmb_generic_regularity
import Theorems.hex_0a.hex_5e.Thm_Formalism_FrobeniusOrbits_Final_cmType
import Theorems.hex_3a.hex_23.Thm_GlobalTheory_FramePeriod_cmType
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_67.hex_ef.Thm_P2M_Formalism_L2_Pj_conjEmb_eq__26248f377665
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj
noncomputable section
open GlobalTheory GlobalTheory.BorelChar
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
  {l : Level H} {r : ℕ}
namespace GlobalTheory.BorelChar
theorem _root_.solution (X : Data E r) (b : Frame X.Ψ r) (τ' : E →+* ℂ) (h : τ' ∈ X.Ψ) (i : ℕ)
    (hi : X.p0 - 1 - i < r) :
    bdiag X b (conjEmb τ') i = (b ⟨τ', h⟩ ⟨X.p0 - 1 - i, hi⟩ ⟨X.p0 - 1 - i, hi⟩)⁻¹ := by
  have hn : conjEmb τ' ∉ X.Ψ := by
    rw [conjEmb_eq']
    exact (X.cmType τ').1 h
  have hc : conjEmb (conjEmb τ') ∈ X.Ψ := by
    rw [conjEmb_conjEmb_generic_regularity]
    exact h
  unfold bdiag
  rw [dif_neg hn, dif_pos hc, dif_pos hi]
  have : (⟨conjEmb (conjEmb τ'), hc⟩ : X.Ψ) = ⟨τ', h⟩ := Subtype.ext (conjEmb_conjEmb_generic_regularity τ')
  rw [this]
end GlobalTheory.BorelChar
