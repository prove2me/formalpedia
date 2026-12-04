-- Prove2me | solution 1 for GlobalTheory.MaximalIdealDividingNorm.exists_maximal_above_of_dvd_norm_host
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T14:14:14.369776+00:00
-- url     : https://prove2.me/submissions/aaab60ad-271e-42b6-9f62-c2d751ca7066

import Mathlib
import Definitions.hex_2a.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLocalComponentUnitaryMatrix
import Definitions.hex_6d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryHeckeCharacterValues
import Definitions.hex_3f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetVecEq
import Definitions.hex_c0.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaximalAboveOfDvdNormHost
import Theorems.hex_5b.hex_9b.Thm_GlobalTheory_MaximalIdealDividingNorm_exists_maximal_above_of_dvd_norm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.MaximalIdealDividingNorm
namespace GlobalTheory.MaximalIdealDividingNorm
theorem _root_.solution (D : Formalism.BasicNotions.D7)
    (𝔪 : Ideal (𝓞 (Formalism.BasicNotions.D7.host D).E)) (_h𝔪 : 𝔪 ≠ ⊥)
    {p : ℕ} (hp : p.Prime) (hd : p ∣ Ideal.absNorm 𝔪) :
    ∃ P : Ideal (𝓞 (Formalism.BasicNotions.D7.host D).E),
      P.IsMaximal ∧ 𝔪 ≤ P ∧ (p : 𝓞 (Formalism.BasicNotions.D7.host D).E) ∈ P :=
  exists_maximal_above_of_dvd_norm 𝔪 hp hd
end GlobalTheory.MaximalIdealDividingNorm
