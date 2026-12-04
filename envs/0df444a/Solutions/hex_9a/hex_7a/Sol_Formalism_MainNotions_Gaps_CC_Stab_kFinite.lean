-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.CC.Stab.kFinite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T21:24:28.678688+00:00
-- url     : https://prove2.me/submissions/f867d988-5aae-4a69-9804-781605b50bf0

import Definitions.hex_b5.hex_a9.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_ClassSet
import Definitions.hex_83.hex_16.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Bridge
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_08.hex_ef.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_RationalPointsLeHolds
import Definitions.hex_24.hex_f8.Def_Formalism_HermitianLattices_HermitianLatticesProofs_AutFinite
import Definitions.hex_40.hex_22.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_MassIntegralClass
import Definitions.hex_f8.hex_a3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountStmt
import Definitions.hex_bc.hex_f7.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountGenIn
import Definitions.hex_7e.hex_3b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountSurj
import Definitions.hex_8a.hex_46.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountStab
import Theorems.hex_c3.hex_22.Thm_Formalism_MainNotions_Gaps_CC_Stab_finite_stabAt
import Theorems.hex_c3.hex_50.Thm_Formalism_MainNotions_Gaps_CC_Stab_finite_classSet
import Theorems.hex_07.hex_31.Thm_Formalism_MainNotions_Gaps_CC_Stab_gram_stdForm
import Theorems.hex_4a.hex_38.Thm_Formalism_MainNotions_Gaps_CC_Surj_gram_stdForm
import Theorems.hex_58.hex_c9.Thm_Formalism_MainNotions_Gaps_MI_stdForm_def
import Theorems.hex_97.hex_f6.Thm_Formalism_MainNotions_Gaps_MI_stdForm_isSymm
import Theorems.hex_c0.hex_6e.Thm_P2M_Formalism_MainNotions_Gaps_MI_stdLat_isLattice__850047ddd9c3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.CC Formalism.MainNotions.Gaps.CC.Stab
open Formalism.UG Formalism.UG.CS
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n]
open Formalism.MainNotions.StandardLattice
variable {k : ℕ} [StarRing E] (σ : E →ₐ[F] E) (hσ : ∀ e, σ e = star e)
variable (hc : ∀ (φ : E →+* ℂ) (a : E), φ (star a) = starRingEnd ℂ (φ a))
include hσ hc
namespace Formalism.MainNotions.Gaps.CC.Stab
theorem _root_.solution (hIn : GenusIn σ (1 : Matrix (Fin k) (Fin k) E)) :
    KFinite σ (1 : Matrix (Fin k) (Fin k) E) := by
  have h1 := finite_classSet σ hσ (stdForm E k) (Formalism.MainNotions.Gaps.MI.stdForm_isSymm E k)
    (Formalism.MainNotions.Gaps.MI.stdForm_def E hc k) (stdLat E k) (Formalism.MainNotions.Gaps.MI.stdLat_isLattice' E k)
  have h2 := finite_stabAt σ hσ (stdForm E k) (Formalism.MainNotions.Gaps.MI.stdForm_isSymm E k)
    (Formalism.MainNotions.Gaps.MI.stdForm_def E hc k) (stdLat E k) (Formalism.MainNotions.Gaps.MI.stdLat_isLattice' E k)
  rw [gram_stdForm] at h1 h2
  exact ⟨h1 hIn, h2⟩
end Formalism.MainNotions.Gaps.CC.Stab
