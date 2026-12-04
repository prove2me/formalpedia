-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LevGap.exists_nat_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:01:39.913572+00:00
-- url     : https://prove2.me/submissions/accddbea-a8c1-48de-bf22-b9543b6e1d1a

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_a8.hex_19.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLat
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_ed.hex_8e.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stabfin
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_6f.hex_b3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapTop
import Theorems.hex_cb.hex_91.Thm_Formalism_UG_P_csGlob_single


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LevGap
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions
open scoped TensorProduct
open Formalism.MainNotions.Gaps.LG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n]
namespace Formalism.MainNotions.Gaps.LevGap
theorem _root_.solution (Λ : Submodule (𝓞 E) (n → E))
    (hspan : Submodule.span E (Λ : Set (n → E)) = ⊤) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ j, (N : E) • (Pi.single j 1 : n → E) ∈ Λ := by
  obtain ⟨m, hm0, hm⟩ := Formalism.UG.P.csGlob_single Λ hspan
  refine ⟨m.natAbs, Int.natAbs_ne_zero.2 hm0, fun j => ?_⟩
  have h1 : ((m.natAbs : ℕ) : E) • (Pi.single j 1 : n → E) = Pi.single j ((m.natAbs : ℤ) : E) := by
    rw [← Pi.single_smul', smul_eq_mul, mul_one, Int.cast_natCast]
  rw [h1]
  rcases Int.natAbs_eq m with h | h
  · rw [← h]; exact hm j
  · have h2 : ((m.natAbs : ℤ) : E) = -(m : E) := by
      have h3 : (m.natAbs : ℤ) = -m := by omega
      rw [h3, Int.cast_neg]
    rw [h2, Pi.single_neg]; exact neg_mem (hm j)
end Formalism.MainNotions.Gaps.LevGap
