-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.wh_Xpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T00:59:42.600458+00:00
-- url     : https://prove2.me/submissions/b0ebd585-5ecc-4da5-8e2f-c61ea77bcaca

import Definitions.hex_c4.hex_f3.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_IdentityLiftWeightedHomog
import Definitions.hex_c5.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_NormalWeightCovectorZero
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_00.hex_c7.Thm_Formalism_MainNotions_ColumnSystems_Pf_IsFac_mul
import Theorems.hex_1a.hex_2a.Thm_Formalism_MainNotions_ColumnSystems_Pf_IsFac_pow
import Theorems.hex_6f.hex_81.Thm_Formalism_MainNotions_ColumnSystems_Pf_TCls_mul
import Theorems.hex_ef.hex_0d.Thm_Formalism_MainNotions_ColumnSystems_Pf_TCls_pow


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
variable {K : Type} [CommRing K] {σ : Type}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (wt : σ → ℕ) (v1 v2 : σ) (a : ℕ) :
    IsWeightedHomogeneous wt ((MvPolynomial.X v1 : MvPolynomial σ K) * MvPolynomial.X v2 ^ a) (wt v1 + a * wt v2) := by
  exact (isWeightedHomogeneous_X K wt v1).mul ((isWeightedHomogeneous_X K wt v2).pow a)
end Formalism.MainNotions.ColumnSystems.Pf
