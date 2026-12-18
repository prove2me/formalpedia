-- Prove2me | solution 1 for GlobalTheory.LevMuDet.prV_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-17T22:51:29.787755+00:00
-- url     : https://prove2.me/submissions/531a232b-38f0-41c3-8415-d4c3e437723e

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_94.hex_84.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_XiEntryInvariant
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
import Definitions.hex_df.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPowEqSpan
import Definitions.hex_b4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DetIntOfLevel
import Definitions.hex_f9.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MuCharacterDetLevelEqLocalTameProduct
import Theorems.hex_cb.hex_de.Thm_GlobalTheory_LevMuDet_ext_evP
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_9d.hex_32.Thm_Formalism_UG_P_afsplitIE_tmul
import Theorems.hex_c4.hex_e9.Thm_Formalism_UG_P_afsplitI_ne
import Theorems.hex_d2.hex_2d.Thm_Formalism_UG_P_afsplit_prV_eps
import Theorems.hex_b1.hex_15.Thm_GlobalTheory_Mem_ReadEx_afIso_one_tmul
import Theorems.hex_97.hex_af.Thm_GlobalTheory_Mem_ReadTwist_afIso_one_tmul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LevMuDet
open GlobalTheory.Mem.Col2 GlobalTheory.Mem.ReadEx GlobalTheory.Mem.LocTriv Formalism.L2.Host
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.LevMuDet
theorem _root_.solution {v : HeightOneSpectrum (𝓞 F)} {z : AfE F E}
    (h : ∀ P : HeightOneSpectrum (𝓞 E), P.under (𝓞 F) = v → evP F P z = 1) : Formalism.UG.prV (E := E) v z = 1 := by
  have e : Formalism.UG.P.afsplitEps E v * (z - 1) = 0 := ext_evP fun P => by
    rw [map_mul, map_zero]
    by_cases hP : P.under (𝓞 F) = v
    · rw [map_sub, h P hP, map_one, sub_self, mul_zero]
    · have h2 := afIso_one_tmul (E := E) (P := P) (k := (0 : F)) (a := Formalism.UG.P.afsplitI v 1)
        (by rw [Formalism.UG.P.afsplitI_ne v _ hP, map_zero])
      rw [map_zero, map_zero] at h2
      have h3 : evP F P (Formalism.UG.P.afsplitEps E v) = 0 := by
        rw [Formalism.UG.P.afsplitEps, show (1 : E ⊗[F] HeightOneSpectrum.adicCompletion F v) = 1 ⊗ₜ[F] 1 from rfl,
          Formalism.UG.P.afsplitIE_tmul]
        exact h2
      rw [h3, zero_mul]
  have e2 := congrArg (Formalism.UG.prV (E := E) v) e
  rwa [map_mul, Formalism.UG.P.afsplit_prV_eps, one_mul, map_zero, map_sub, map_one, sub_eq_zero] at e2
end GlobalTheory.LevMuDet
