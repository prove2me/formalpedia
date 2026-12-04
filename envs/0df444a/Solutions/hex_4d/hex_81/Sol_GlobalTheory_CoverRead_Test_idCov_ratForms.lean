-- Prove2me | solution 1 for GlobalTheory.CoverRead.Test.idCov_ratForms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:18:07.445425+00:00
-- url     : https://prove2.me/submissions/dbbb62b7-7523-48a5-bd4f-20ca37623c4e

import Mathlib
import Definitions.hex_1c.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IntFormsSubset
import Definitions.hex_fd.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolSub0LeSpanRaw
import Definitions.hex_0a.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CuspSubsetBaseForms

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
theorem _root_.solution (nab : NabV (T.Q.Xo j) T.Q.c) (a : (D.host.E →+* ℂ) × ℕ → ℕ) (n : ℕ) :
    (idCov T j σ nab).ratForms a n = baseForms T j σ a n := rfl
end GlobalTheory.CoverRead.Test
