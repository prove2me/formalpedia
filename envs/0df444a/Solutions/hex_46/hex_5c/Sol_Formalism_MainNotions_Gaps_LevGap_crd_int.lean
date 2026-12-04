-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LevGap.crd_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:15:35.171185+00:00
-- url     : https://prove2.me/submissions/6c8f1058-7723-4db9-b387-d79fda7fd74e

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_a8.hex_19.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLat
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_ed.hex_8e.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stabfin
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_6f.hex_b3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapTop
import Theorems.hex_70.hex_0a.Thm_Formalism_MainNotions_Gaps_LevGap_crd_tmul
import Theorems.hex_eb.hex_0a.Thm_Formalism_MainNotions_Gaps_LevGap_QD_of_mem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
variable {F E : Type} [Field F] [Field E] [NumberField E] [Algebra F E]
variable {R : Type} [CommRing R] [Algebra F R] (O : Subring R)
variable [NumberField F]
namespace Formalism.MainNotions.Gaps.LevGap
theorem _root_.solution (hO : ∀ t : 𝓞 F, algebraMap F R (algebraMap (𝓞 F) F t) ∈ O)
    {ι : Type} (b : Module.Basis ι F E) {m : ℕ} (β : Fin m → 𝓞 E)
    (hβ : Submodule.span ℤ (Set.range β) = ⊤) (N1 : F)
    (hN1 : ∀ j l, ∃ t : 𝓞 F, algebraMap (𝓞 F) F t = N1 * b.repr (algebraMap (𝓞 E) E (β j)) l)
    {s : E ⊗[F] R} (hs : s ∈ tensInt (F := F) R (intOE E) O) (l : ι) :
    algebraMap F R N1 * crd R b l s ∈ O := by
  obtain ⟨r, hr, rfl⟩ := QD_of_mem O β hβ hs
  rw [map_sum, Finset.mul_sum]
  refine sum_mem fun j _ => ?_
  obtain ⟨t, ht⟩ := hN1 j l
  rw [crd_tmul, Algebra.smul_def, ← mul_assoc, ← map_mul, ← ht]
  exact mul_mem (hO t) (hr j)
end Formalism.MainNotions.Gaps.LevGap
