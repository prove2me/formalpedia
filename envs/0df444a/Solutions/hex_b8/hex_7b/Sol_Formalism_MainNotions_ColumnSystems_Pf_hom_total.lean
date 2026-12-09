-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.hom_total
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-09T17:38:29.38149+00:00
-- url     : https://prove2.me/submissions/08c57cba-93b0-420e-b547-e661440bb41a

import Definitions.hex_3e.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TCoreDef
import Definitions.hex_ab.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PolBridge
import Definitions.hex_7c.hex_74.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_YcondFactor
import Theorems.hex_d7.hex_0d.Thm_Formalism_MainNotions_ColumnSystems_Pf_HomW_mul
import Theorems.hex_25.hex_cd.Thm_Formalism_MainNotions_ColumnSystems_Pf_HomW_pow
import Theorems.hex_a7.hex_10.Thm_Formalism_MainNotions_ColumnSystems_Pf_HomW_prod
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_00.hex_c7.Thm_Formalism_MainNotions_ColumnSystems_Pf_IsFac_mul
import Theorems.hex_6f.hex_81.Thm_Formalism_MainNotions_ColumnSystems_Pf_TCls_mul
import Theorems.hex_ef.hex_0d.Thm_Formalism_MainNotions_ColumnSystems_Pf_TCls_pow
import Theorems.hex_78.hex_a5.Thm_Formalism_MainNotions_ColumnSystems_Pf_TCls_prod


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
open Formalism.MainNotions.G MvPolynomial
variable {X : Loc} {O : Type} [CommRing O] [IsDomain O]
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (φ : MonH X →+ ℕ) {κ : Type} [Fintype κ] (sg : κ → RHH O X) (d : κ → ℕ) (h : ∀ a, HomW φ (d a) (sg a))
    {sgR : RHH O X} {dR : ℕ} (hR : HomW φ dR sgR) (mult u : κ → ℕ) (M : MonH X) :
    HomW φ (dR + ∑ a, (mult a - u a) * d a + φ M) (sgR * (∏ a, sg a ^ (mult a - u a)) * monomial M 1) :=
  (hR.mul (HomW.prod _ _ _ fun a _ => (h a).pow _)).mul (HomW.monomial φ M 1)
end Formalism.MainNotions.ColumnSystems.Pf
