-- Prove2me | solution 1 for Formalism.L2.Col.rll_exists_d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:05:25.659303+00:00
-- url     : https://prove2.me/submissions/ceca298f-c302-41d7-baeb-943b53c92721

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_18.hex_73.Def_Formalism_LocalToGlobal_Columns_RecLevelLoc
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
open Formalism.UG Formalism.UG.P
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E)) (H : Subgroup (GLG E n SG))
namespace Formalism.L2.Col
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) (hT : v ∉ plUnder F ST) :
    ∃ d : 𝓞 F, d ∉ v.asIdeal ∧ ∀ P ∈ ST, algebraMap (𝓞 F) (𝓞 E) d ∈ P.asIdeal := by
  classical
  induction ST using Finset.induction_on with
  | empty => exact ⟨1, (Ideal.ne_top_iff_one _).1 v.isPrime.ne_top, fun P hP => absurd hP (Finset.notMem_empty P)⟩
  | insert Q S _ ih =>
    obtain ⟨d, hd, hdS⟩ := ih (fun ⟨P, hP, hv⟩ => hT ⟨P, Finset.mem_insert_of_mem hP, hv⟩)
    have hne : Formalism.L2.DIV.underPl F Q ≠ v := by
      rintro rfl; exact hT ⟨Q, Finset.mem_insert_self _ _, rfl⟩
    obtain ⟨s, hs, hsv⟩ : ∃ s ∈ (Formalism.L2.DIV.underPl F Q).asIdeal, s ∉ v.asIdeal := by
      by_contra Hc
      push Not at Hc
      exact hne (HeightOneSpectrum.ext ((Formalism.L2.DIV.underPl F Q).isMaximal.eq_of_le v.isPrime.ne_top Hc))
    refine ⟨s * d, fun h => (v.isPrime.mem_or_mem h).elim hsv hd, fun P hP => ?_⟩
    rw [map_mul]
    rcases Finset.mem_insert.1 hP with rfl | hP
    · exact Ideal.mul_mem_right _ _ hs
    · exact Ideal.mul_mem_left _ _ (hdS P hP)
end Formalism.L2.Col
