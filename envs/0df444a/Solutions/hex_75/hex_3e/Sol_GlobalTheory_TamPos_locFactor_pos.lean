-- Prove2me | solution 1 for GlobalTheory.TamPos.locFactor_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:28:05.661081+00:00
-- url     : https://prove2.me/submissions/3c36bede-1d53-4523-9b98-500d1ac8528d

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_97.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralMultipleInLieLattice
import Definitions.hex_c4.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieLatticeIntegralIndex
import Theorems.hex_f8.hex_78.Thm_GlobalTheory_TamPos_resOrder_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published
noncomputable section
open GlobalTheory GlobalTheory.TamPos
open ReciprocityTheory.ChartRestriction.G.FD
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.TamPos
theorem _root_.solution (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))) : 0 < locFactor E r v := by
  unfold locFactor
  refine div_pos (by exact_mod_cast resOrder_pos v) (pow_pos ?_ _)
  exact_mod_cast Nat.pos_of_ne_zero fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
end GlobalTheory.TamPos
