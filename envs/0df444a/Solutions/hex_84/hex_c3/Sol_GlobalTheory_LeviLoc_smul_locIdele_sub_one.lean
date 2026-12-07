-- Prove2me | solution 1 for GlobalTheory.LeviLoc.smul_locIdele_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:18:22.007813+00:00
-- url     : https://prove2.me/submissions/9ce5516f-c265-4df4-8f21-440b7c856454

import Mathlib
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
import Definitions.hex_fb.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationOfMemNotMemSq
import Definitions.hex_32.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalThetaGoodPlaceLattice
import Theorems.hex_10.hex_e7.Thm_GlobalTheory_CMPrimeIdele_ev_mul
import Theorems.hex_dd.hex_f1.Thm_GlobalTheory_LFun_EulerTie_comp_finComp
import Theorems.hex_2c.hex_4c.Thm_GlobalTheory_LFun_EulerTie_finComp_locIdele_ne
import Theorems.hex_c5.hex_77.Thm_GlobalTheory_LFun_EulerTie_parts_locIdele
import Theorems.hex_57.hex_45.Thm_P2M_GlobalTheory_CMPrimeIdele_Comp_ext__3b99daa443cc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.LeviLoc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.LeviLoc
theorem _root_.solution {v : Pl F} {w : HeightOneSpectrum (𝓞 E)} (hw : w.under (𝓞 F) = v)
    (y : (w.adicCompletion E)ˣ) (u : AF F) (hu : evFin F v u = 0) :
    u • ((locIdele F w y : AE F E) - 1) = 0 := by
  subst hw
  rw [Algebra.smul_def]
  refine EulerTie.comp_finComp.ext' ?_ fun Q => ?_
  · rw [map_mul, map_sub, map_one, (EulerTie.parts_locIdele w y).1, sub_self, mul_zero, map_zero]
  · rw [GlobalTheory.CMPrimeIdele.ev_mul, map_zero]
    by_cases hQ : Q = w
    · subst hQ
      rw [EulerTie.comp_finComp.2.2.2.2]
      have : u.2 (Q.under (𝓞 F)) = 0 := hu
      rw [this, map_zero, zero_mul]; rfl
    · rw [map_sub, map_one]
      change _ * (EulerTie.finComp F E (locIdele F w y : AE F E) Q - 1) = _
      rw [EulerTie.finComp_locIdele_ne hQ, sub_self, mul_zero]; rfl
end GlobalTheory.LeviLoc
