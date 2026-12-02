-- Prove2me | solution 1 for Formalism.L2.DIV.lc_gp_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T10:17:46.673512+00:00
-- url     : https://prove2.me/submissions/69851ff5-131b-44f7-a1d3-e7dfa229d3ed

import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_5e.hex_1a.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_LevelSubgroupFiniteAdelicStandard
import Definitions.hex_8e.hex_04.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stabstd
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_6a.hex_2c.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEasy
import Definitions.hex_53.hex_7d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEquiv
import Definitions.hex_17.hex_37.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stdform
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_3b.hex_a3.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsDual
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Theorems.hex_ca.hex_02.Thm_Formalism_L2_DIV_lc_mem_conjPl
import Theorems.hex_ee.hex_e0.Thm_Formalism_L2_DIV_lc_mem_conjPl_sq
import Theorems.hex_17.hex_95.Thm_Formalism_L2_DIV_lc_norm
import Theorems.hex_7c.hex_11.Thm_Formalism_L2_DIV_lc_cases
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {gp : Fin 2 → ℕ} {pb : Fin 2 → 𝓞 E}
namespace Formalism.L2.DIV
theorem _root_.solution (h : IsTypeDatum gp pb) (i : Fin 2) (PP : Pl E) : (gp i : 𝓞 E) ∉ PP.asIdeal ^ 2 := by
  intro hsq
  have hP : (gp i : 𝓞 E) ∈ PP.asIdeal := Ideal.pow_le_self two_ne_zero hsq
  have := PP.isPrime
  rcases lc_cases h i PP hP with h1 | h1
  · rw [← lc_norm h i, mul_comm] at hsq
    rcases Ideal.IsPrime.mul_mem_pow PP.asIdeal hsq with h2 | h2
    · exact h.split i PP h1 _ (lc_starO_coe _) h2
    · exact h.unram i PP h1 h2
  · rw [← lc_norm h i] at hsq
    rcases Ideal.IsPrime.mul_mem_pow PP.asIdeal hsq with h2 | h2
    · refine h.split i (lc_conjPl PP) h1 _ (lc_starO_coe _) ?_
      rw [lc_mem_conjPl, lc_starO_starO]; exact h2
    · exact h.unram i (lc_conjPl PP) h1 ((lc_mem_conjPl_sq PP _).2 h2)
end Formalism.L2.DIV
