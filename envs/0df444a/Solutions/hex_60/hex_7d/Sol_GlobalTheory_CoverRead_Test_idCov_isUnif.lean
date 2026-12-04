-- Prove2me | solution 1 for GlobalTheory.CoverRead.Test.idCov_isUnif
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:21:25.692753+00:00
-- url     : https://prove2.me/submissions/1367a696-1c81-482a-90e3-dfa50d693fac

import Mathlib
import Definitions.hex_1c.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IntFormsSubset
import Definitions.hex_fd.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolSub0LeSpanRaw
import Definitions.hex_0a.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CuspSubsetBaseForms
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_e7.hex_be.Thm_GlobalTheory_RawSpan_idCover_isLev
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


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
open GlobalTheory GlobalTheory.CoverRead GlobalTheory.CoverRead.Test
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open scoped TensorProduct
variable {D : D7} {T : CoreJ D} {j : ℕ} {σ : T.Q.c.F →+* ℂ}
namespace GlobalTheory.CoverRead.Test
theorem _root_.solution (h : LawsJ T) (hj : Formalism.L2.Pj.InR D j) (hσ : GoodEmb T.Q.c σ) (nab : NabV (T.Q.Xo j) T.Q.c) :
    (idCov T j σ nab).IsUnif := by
  obtain ⟨hr, g, e, F, ik, φ, th, -, -, h1, h2⟩ := h.adPin j hj σ hσ
  obtain ⟨hr', hm⟩ := h.modelW j hj σ hσ
  obtain ⟨_, _, -, hd⟩ := h.dictU j hj σ hσ
  exact ⟨GlobalTheory.RawSpan.idCover_isLev nab 0, h.pins.2.1.2, RingHom.ext fun _ => rfl, h.unf j hj σ hσ, hd.2.2.2.1,
    hr, g, e, F, ik, φ, th, hm, h1, h2⟩
end GlobalTheory.CoverRead.Test
