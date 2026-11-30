-- Prove2me | solution 1 for GlobalTheory.GrpTangent.isFinite_mulN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-24T22:44:53.609368+00:00
-- url     : https://prove2.me/submissions/605274f2-902e-458b-a138-cb3b63dafe00

import Mathlib
import Definitions.hex_d4.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasis
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Theorems.hex_24.hex_b1.Thm_GlobalTheory_TangentCrit_locallyQuasiFinite_of_formallyUnramified
import Theorems.hex_61.hex_ea.Thm_GlobalTheory_GrpTangent_etale_mulN

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.GrpTangent
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR epsScaleR IsTangent)
open ReciprocityTheory.ChartRestriction.G.Semi (mulN torsion IsAbelianScheme)
open scoped CategoryTheory.Obj
open TangentCrit
variable {S : Scheme.{0}} (G : Over S) [GrpObj G]
namespace GlobalTheory.GrpTangent
theorem _root_.solution [IsCommMonObj G] [Smooth G.hom] [IsProper G.hom] {n : ℕ}
    (hn : IsUnit (n : Γ(S, ⊤))) : IsFinite (mulN G n).left := by
  have := etale_mulN G hn
  have : IsProper ((mulN G n).left ≫ G.hom) := by rw [Over.w]; infer_instance
  have := IsProper.of_comp (mulN G n).left G.hom
  have := locallyQuasiFinite_of_formallyUnramified (mulN G n).left
  exact IsFinite.of_isProper_of_locallyQuasiFinite _
end GlobalTheory.GrpTangent
