-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.CC.WA.wac_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:18:02.436953+00:00
-- url     : https://prove2.me/submissions/db5fdca3-3420-4710-9af7-3d12df3fefbb

import Mathlib
import Definitions.hex_1c.hex_5e.Def_Formalism_SatakeDualWeyl_StatementC
import Definitions.hex_b3.hex_c0.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelv
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_c5.hex_de.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountConv
import Definitions.hex_bc.hex_f7.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountGenIn
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.CC Formalism.MainNotions.Gaps.CC.WA
open Formalism.UG Formalism.UG.P
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))
namespace Formalism.MainNotions.Gaps.CC.WA
theorem _root_.solution (s : E ⊗[F] v.adicCompletion F)
    (hs : s ∈ tensInt (F := F) (v.adicCompletion F) (intOE E)
      (v.adicCompletionIntegers F).toSubring) : (wacF v E).IsIntegralElem s := by
  refine Subring.closure_induction (p := fun s _ => (wacF v E).IsIntegralElem s)
    ?_ ?_ ?_ ?_ ?_ ?_ hs
  · rintro x (⟨⟨e, ⟨b, rfl⟩⟩, rfl⟩ | ⟨⟨y, hy⟩, rfl⟩)
    · have h1 : IsIntegral ℤ (inclE (F := F) (E := E) (v.adicCompletion F) (algebraMap (𝓞 E) E b)) :=
        map_isIntegral_int (inclE (F := F) (E := E) (v.adicCompletion F))
          (RingOfIntegers.isIntegral_coe b)
      have h2 : algebraMap ℤ (E ⊗[F] v.adicCompletion F) =
          (wacF v E).comp (Int.castRingHom (v.adicCompletionIntegers F)) := RingHom.ext_int _ _
      have h3 : ((wacF v E).comp (Int.castRingHom (v.adicCompletionIntegers F))).IsIntegralElem
          (inclE (F := F) (E := E) (v.adicCompletion F) (algebraMap (𝓞 E) E b)) := by
        rw [← h2]; exact h1
      exact RingHom.IsIntegralElem.of_comp h3
    · exact (wacF v E).isIntegralElem_map (x := ⟨y, hy⟩)
  · exact (wacF v E).isIntegralElem_zero
  · exact (wacF v E).isIntegralElem_one
  · intro x y _ _ hx hy; exact RingHom.IsIntegralElem.add _ hx hy
  · intro x _ hx; exact RingHom.IsIntegralElem.neg _ hx
  · intro x y _ _ hx hy; exact RingHom.IsIntegralElem.mul _ hx hy
end Formalism.MainNotions.Gaps.CC.WA
