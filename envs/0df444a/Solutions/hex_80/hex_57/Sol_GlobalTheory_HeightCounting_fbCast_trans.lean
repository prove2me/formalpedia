-- Prove2me | solution 1 for GlobalTheory.HeightCounting.fbCast_trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:56:12.139542+00:00
-- url     : https://prove2.me/submissions/5085cea1-4ef4-4f75-8c20-cecd897b4f97

import Mathlib
import Definitions.hex_d8.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlocksUnique
import Definitions.hex_50.hex_53.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LocAutHodgeTateWeightsLevelZeroDef
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RbarData
import Definitions.hex_88.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSemisimplificationMatrixRepSameCharpolyStatement
import Definitions.hex_ca.hex_57.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharpolyCoeffCongrSamePlaceStatement
import Definitions.hex_88.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenKerMapRep
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting
namespace GlobalTheory.HeightCounting
theorem _root_.solution {p q r : ℕ} (h1 : p = q) (h2 : q = r) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (x : Fb p hp) :
    fbCast h2 hq hr (fbCast h1 hp hq x) = fbCast (h1.trans h2) hp hr x := by
  subst h1; subst h2; rfl
end GlobalTheory.HeightCounting
