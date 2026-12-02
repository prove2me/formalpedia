-- Prove2me | solution 1 for Formalism.L2.DIV.lc_gp_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T10:35:30.10396+00:00
-- url     : https://prove2.me/submissions/7a21f7d2-4e12-4443-99ab-48bec7a33828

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
import Theorems.hex_6c.hex_48.Thm_Formalism_L2_DIV_lc_dvd_of_sqfree
import Theorems.hex_c9.hex_86.Thm_Formalism_L2_DIV_lc_gp_ne
import Theorems.hex_44.hex_c5.Thm_Formalism_L2_DIV_lc_gp_sq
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
theorem _root_.solution (h : IsTypeDatum gp pb) (i : Fin 2) (b : 𝓞 E)
    (hb : ∀ PP : Pl E, (gp i : 𝓞 E) ∈ PP.asIdeal → b ∈ PP.asIdeal) : (gp i : 𝓞 E) ∣ b := by
  have hbot : ∀ P : Ideal (𝓞 E), (gp i : 𝓞 E) ∈ P → P ≠ ⊥ := by
    intro P hP h0
    rw [h0, Ideal.mem_bot] at hP
    exact lc_gp_ne h i hP
  refine lc_dvd_of_sqfree _ b (lc_gp_ne h i) ?_ ?_
  · intro P hPp hP
    exact lc_gp_sq h i ⟨P, hPp, hbot P hP⟩
  · intro P hPp hP
    exact hb ⟨P, hPp, hbot P hP⟩ hP
end Formalism.L2.DIV
