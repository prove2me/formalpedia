-- Prove2me | solution 1 for UpperTheory.V.LDataCardLeFinrank.vFormula_of_classicalTheorems
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:06:11.897826+00:00
-- url     : https://prove2.me/submissions/a9082e1a-8525-4151-9b2d-443f0b897452

import Mathlib
import Definitions.hex_14.hex_be.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_NonemptyH0GlobalEquivGaloisImage
import Definitions.hex_91.hex_b1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_VFormula
import Definitions.hex_50.hex_9a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_Formula
import Theorems.hex_5e.hex_f5.Thm_GlobalTheory_TateLimit_finite_level
import Theorems.hex_e6.hex_0a.Thm_GlobalTheory_TateLimit_local_tate_duality_h2_limit
import Theorems.hex_db.hex_b7.Thm_GlobalTheory_TateLimit_ptCokerAt
import Theorems.hex_24.hex_bd.Thm_GlobalTheory_TateLimit_ptShaAt
import Theorems.hex_f8.hex_54.Thm_UpperTheory_V_LDataCardLeFinrank_length_H0_global_eq_nu
import Theorems.hex_81.hex_d8.Thm_UpperTheory_V_LDataCardLeFinrank_vFormula


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.GaloisCohomology
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.LDataCardLeFinrank
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] {l : ℕ} [Fact l.Prime]
namespace UpperTheory.V.LDataCardLeFinrank
theorem _root_.solution (hP : GlobalTheory.Published.PoitouTateDuality) (hF : LocalFinitenessK) (hT : LocalTateDualityK)
    (hc : PTCase F l) (D : LData F Ω l) (e : ℤ) :
    VLen D e + KStar.TotallyRealRoots.nuGal l F e.natAbs = shaLen D e + sumLocalH0TwistLength D e := by
  have hfl := fun r (hr : 0 < r) => GlobalTheory.TateLimit.finite_level D e hP hc r hr
  have hcok := GlobalTheory.TateLimit.ptCokerAt D e hF hT (fun r hr => (hfl r hr).1)
    (fun r hr => (hfl r hr).2.1) (hfl 1 one_pos).2.2
  have hsha := GlobalTheory.TateLimit.ptShaAt D e hF hT (fun r hr => (hfl r hr).1)
    (fun r hr => (hfl r hr).2.1) (hfl 1 one_pos).2.2
  have h := vFormula F Ω l D e hc hcok hsha (GlobalTheory.TateLimit.local_tate_duality_h2_limit hF hT D e)
  rwa [length_H0_global_eq_nu] at h
end UpperTheory.V.LDataCardLeFinrank
