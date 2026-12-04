-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LG.LbOf_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:07:23.524896+00:00
-- url     : https://prove2.me/submissions/2242af4f-0738-4d4a-a849-93ef0f177c8c

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_01.hex_9b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapSplit
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_9c.hex_68.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_MassIntegralIdx
import Definitions.hex_58.hex_5d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_MassIntegralRed
import Definitions.hex_d5.hex_a1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AdelstabL
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_b3.hex_c0.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelv
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_17.hex_37.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stdform
import Definitions.hex_ec.hex_df.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapStab

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LG
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.UG.P Formalism.BasicNotions Formalism.FrobeniusOrbits
open scoped TensorProduct
variable {E : Type} [Field E] [NumberField E]
namespace Formalism.MainNotions.Gaps.LG
theorem _root_.solution (k : ℕ) (pz : 𝓞 E) : ∀ x ∈ LbOf k pz, ∀ i, x i ∈ intOE E := by
  intro x hx
  refine Submodule.span_induction (p := fun x _ => ∀ i, x i ∈ intOE E) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨j, rfl⟩ i
    unfold lbVec
    by_cases hij : i = j
    · subst hij
      rw [Pi.single_eq_same]
      split_ifs
      · exact ⟨pz, rfl⟩
      · exact one_mem _
    · rw [Pi.single_eq_of_ne hij]; exact zero_mem _
  · intro i; exact zero_mem _
  · intro x y _ _ hx hy i; exact add_mem (hx i) (hy i)
  · intro s x _ hx i
    show s • x i ∈ intOE E
    rw [Algebra.smul_def]
    exact mul_mem ⟨s, rfl⟩ (hx i)
end Formalism.MainNotions.Gaps.LG
