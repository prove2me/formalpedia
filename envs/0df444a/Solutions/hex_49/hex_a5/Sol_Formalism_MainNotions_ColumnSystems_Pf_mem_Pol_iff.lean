-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.mem_Pol_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-09T20:37:11.800299+00:00
-- url     : https://prove2.me/submissions/1426e15d-6016-4e39-9c8a-a9301402a927

import Definitions.hex_c9.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MultidegAdd
import Definitions.hex_18.hex_52.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_PsiRes0Ne
import Definitions.hex_c4.hex_f3.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_IdentityLiftWeightedHomog
import Theorems.hex_74.hex_ac.Thm_Formalism_MainNotions_ColumnSystems_Pf_multideg_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt
variable {X : Loc}
variable {K : Type} [CommRing K]
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {d : X.TT × Bool → ℕ} {P : MvPolynomial (VarH X) K} :
    P ∈ Pol K (ι := X.TT × Bool) (X.m + 1) d ↔ ∀ l, IsWeightedHomogeneous (wL X l) P (d l) := by
  unfold Pol
  rw [MvPolynomial.mem_restrictSupport_iff]
  constructor
  · intro h l m hm
    rw [← multideg_eq]
    exact h (Finset.mem_coe.2 (MvPolynomial.mem_support_iff.2 hm)) l
  · intro h m hm l
    rw [multideg_eq]
    exact h l (MvPolynomial.mem_support_iff.1 (Finset.mem_coe.1 hm))
end Formalism.MainNotions.ColumnSystems.Pf
