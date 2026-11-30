-- Prove2me | solution 1 for GlobalTheory.TamCnt.LevelUp.inv_int_away
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:09:28.772968+00:00
-- url     : https://prove2.me/submissions/8a203161-95e2-4af9-b5d7-33ff597cf1e2

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_a3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulVecMemGenLatSmul
import Definitions.hex_ad.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocHomVal
import Definitions.hex_60.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNextCongruenceOfLocal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published
open GlobalTheory GlobalTheory.TamCnt GlobalTheory.TamCnt.LevelUp
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {M : ℕ}
namespace GlobalTheory.TamCnt.LevelUp
theorem _root_.solution {v w : HeightOneSpectrum (𝓞 F)} (h : w ≠ v) {t : F}
    (ht : t ∈ ((v.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)⁻¹)) :
    algebraMap F (Fv F w) t ∈ w.adicCompletionIntegers F := by
  have hne : ¬ v.asIdeal ≤ w.asIdeal := fun hle =>
    h (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top hle).symm)
  obtain ⟨p, hp, hpw⟩ := SetLike.not_le_iff_exists.1 hne
  have h0 : (v.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.2 v.ne_bot
  have h1 := (FractionalIdeal.mem_inv_iff h0).1 ht (algebraMap (𝓞 F) F p)
    (FractionalIdeal.mem_coeIdeal_of_mem _ hp)
  obtain ⟨d, hd⟩ := (FractionalIdeal.mem_one_iff _).1 h1
  have hv : w.valuation F (algebraMap (𝓞 F) F p) = 1 := by
    refine le_antisymm (w.valuation_le_one p) (not_lt.1 fun hlt => hpw ?_)
    exact (w.valuation_lt_one_iff_mem p).1 hlt
  have h2 : w.valuation F t ≤ 1 := by
    have := w.valuation_le_one (K := F) d
    change w.valuation F (algebraMap (𝓞 F) F d) ≤ 1 at this
    rwa [hd, map_mul, hv, mul_one] at this
  rw [HeightOneSpectrum.mem_adicCompletionIntegers]
  change Valued.v (t : w.adicCompletion F) ≤ 1
  rwa [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
end GlobalTheory.TamCnt.LevelUp
