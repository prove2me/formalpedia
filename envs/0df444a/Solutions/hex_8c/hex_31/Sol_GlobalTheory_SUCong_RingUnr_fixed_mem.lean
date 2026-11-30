-- Prove2me | solution 1 for GlobalTheory.SUCong.RingUnr.fixed_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:03:57.399082+00:00
-- url     : https://prove2.me/submissions/5fdb6a18-f55e-4991-9255-a072a0d09e72

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_a3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulVecMemGenLatSmul
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_78.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMapEqZeroIff
import Definitions.hex_cb.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsSubConjNotMem
import Definitions.hex_0b.hex_ae.Def_GroundTheory_GlobalFields_LocalAtPlace
import Definitions.hex_09.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalRingGoodAtUniformizer
import Theorems.hex_43.hex_1e.Thm_GlobalTheory_SUCong_RingUnr_trace_mem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published GlobalTheory.SUCong
noncomputable section
open GlobalTheory GlobalTheory.SUCong GlobalTheory.SUCong.RingUnr
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} (v : HeightOneSpectrum (𝓞 F))
local notation "A" => Fv F v ⊗[F] E
local notation "O" => v.adicCompletionIntegers F
namespace GlobalTheory.SUCong.RingUnr
theorem _root_.solution (h : IsCMExt F E σ) {w : A} (hw : w ∈ intA (E := E) v)
    (hw1 : w + sigR (Fv F v) σ w = 1) {s : A} (hs : s ∈ intA (E := E) v) (hfix : sigR (Fv F v) σ s = s) :
    ∃ c ∈ O, s = algebraMap (Fv F v) A c := by
  obtain ⟨c, hc, e⟩ := trace_mem v h (mul_mem hs hw)
  refine ⟨c, hc, ?_⟩
  rw [← e, map_mul, hfix, ← mul_add, hw1, mul_one]
end GlobalTheory.SUCong.RingUnr
