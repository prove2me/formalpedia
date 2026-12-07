-- Prove2me | solution 1 for UpperTheory.Gal.TP.Sub.subtract_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:12:57.585549+00:00
-- url     : https://prove2.me/submissions/36e5c3a3-eb33-491b-a91a-c79ca8087d20

import Mathlib
import Definitions.hex_ee.hex_96.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_SplitLineSubtraction_RowDefOfOdd
import Definitions.hex_6d.hex_16.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_SplitLineSubtraction_SubtractOf
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_e2.hex_0e.Thm_GlobalTheory_LocGL_IsSpeh_tw
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.HeckeGal GlobalTheory.UnitaryBC
open Formalism.MainNotions.SumRepresentations.At (sumRep)
open GlobalTheory.TripleGal (rk1)
open UpperTheory.V.Af (FrobEig algSat RepIso tw)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory UpperTheory.Gal UpperTheory.Gal.TP UpperTheory.Gal.TP.Sub
namespace UpperTheory.Gal.TP.Sub
theorem _root_.solution (h1 : AtPlace) (h2 : SplitEx) (h3 : WeakIso) (h4 : ClConj) : Subtract := by
  intro E Ω _ _ _ _ _ _ l _ ι n hO hT U hU lam hl
  refine ⟨?_, fun r hr w hw B hB => ?_⟩
  · obtain ⟨w, hw⟩ := h2 E
    obtain ⟨r, hr, -⟩ := h1 E Ω l ι n hO hT U hU lam hl w hw
    exact ⟨r, hr⟩
  · obtain ⟨s, hs, hc⟩ := h1 E Ω l ι n hO hT U hU lam hl w hw
    exact h4 E Ω l ι n s r hs.1 (h3 E Ω l ι n U hU s r hs hr) w _ _ (hc B hB)
end UpperTheory.Gal.TP.Sub
