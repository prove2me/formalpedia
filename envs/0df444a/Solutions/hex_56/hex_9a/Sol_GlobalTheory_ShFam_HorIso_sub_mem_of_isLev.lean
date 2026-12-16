-- Prove2me | solution 1 for GlobalTheory.ShFam.HorIso.sub_mem_of_isLev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:49:21.213012+00:00
-- url     : https://prove2.me/submissions/d2c9cc4a-7f55-4391-b694-c5bdf9a99af6

import Mathlib
import Definitions.hex_59.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PerValNeZero
import Definitions.hex_47.hex_a1.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_RelabBijective
import Definitions.hex_9e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HorizontalCoordinateLatticeIsometryDetOne
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_83.hex_3e.Thm_Formalism_MainNotions_G_IsCs_three_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_93.hex_95.Thm_GlobalTheory_QBox_SV_prod
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_ac.hex_b8.Thm_GlobalTheory_UT_PhiOrder_Rep_prod
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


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
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor
open scoped Matrix
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.HorIso
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.ShFam.HorIso
theorem _root_.solution (l : Level H) (Di : Datum H) (gm : Di.La ≃ₗ[𝓞 E] Di.La) (h : IsLev l Di gm) (v : Di.La) :
    gm v - v ∈ l.Mb • (⊤ : Submodule (𝓞 E) Di.La) := by
  haveI := Di.proj
  have key : ∀ t ∈ l.Mb * l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E), ∃ y ∈ l.Mb • (⊤ : Submodule (𝓞 E) Di.La),
      t • (gm v - v) = (l.M : 𝓞 E) • y := by
    intro t ht
    refine Submodule.mul_induction_on ht (fun a ha b hb => ?_) ?_
    · obtain ⟨e, he⟩ := h (b • v) (Submodule.smul_mem_smul hb Submodule.mem_top)
      refine ⟨a • e, Submodule.smul_mem_smul ha Submodule.mem_top, ?_⟩
      rw [mul_smul, smul_sub, ← map_smul, he, add_sub_cancel_left, smul_comm, Nat.cast_smul_eq_nsmul]
    · rintro a b ⟨y, hy, e⟩ ⟨y', hy', e'⟩
      exact ⟨y + y', add_mem hy hy', by rw [add_smul, e, e', smul_add]⟩
  obtain ⟨y, hy, e⟩ := key (l.M : 𝓞 E) (by rw [l.prod]; exact Ideal.subset_span rfl)
  have hM : (l.M : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.2 (by have := l.three_le; omega)
  rwa [smul_right_injective Di.La hM e]
end GlobalTheory.ShFam.HorIso
