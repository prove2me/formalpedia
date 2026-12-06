-- Prove2me | solution 2 for GlobalTheory.St.G.SplitPrime.exists_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T20:44:12.43958+00:00
-- url     : https://prove2.me/submissions/a739dc45-3c49-4944-a6ec-3bf1d2b425e2

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_50.hex_3b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Tjcosets
import Definitions.hex_03.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CmFieldSplitCompletelyPlaceStructure
import Theorems.hex_f3.hex_11.Thm_GlobalTheory_St_G_SplitPrime_ram_inertia_tower

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.SplitPrime
open Formalism.MainNotions.Gaps.LevGap Formalism.MainNotions.Gaps.LG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.St.G.SplitPrime
theorem _root_.solution (h2 : Module.finrank F E = 2) (p : ℕ) (hp : p.Prime) (hs : SplitsIn E p)
    (v : HeightOneSpectrum (𝓞 F)) (hv : (p : 𝓞 F) ∈ v.asIdeal) :
    ∃ w w' : v.asIdeal.primesOver (𝓞 E), w ≠ w' := by
  have hsum := Ideal.sum_ramification_inertia_eq_finrank v.asIdeal (𝓞 E)
  rw [← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 E) E, h2] at hsum
  have hcard : Fintype.card (v.asIdeal.primesOver (𝓞 E)) = 2 := by
    rw [Fintype.card_eq_sum_ones, ← hsum]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    have hq1 : q.1.IsPrime := q.2.1
    have hq2 : q.1.LiesOver v.asIdeal := q.2.2
    obtain ⟨-, he, hf⟩ := ram_inertia_tower (E := E) p hp hs v.asIdeal hv q.1
    rw [he, hf]
  exact Fintype.one_lt_card_iff.mp (by omega)
end GlobalTheory.St.G.SplitPrime
