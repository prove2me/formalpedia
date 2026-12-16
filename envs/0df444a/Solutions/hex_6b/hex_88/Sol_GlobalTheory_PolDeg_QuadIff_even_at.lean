-- Prove2me | solution 1 for GlobalTheory.PolDeg.QuadIff.even_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T11:16:25.344487+00:00
-- url     : https://prove2.me/submissions/aa4fb828-398a-40f7-851a-7b3c89d99908

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_ce.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EvenDefect
import Definitions.hex_87.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SecCmp
import Definitions.hex_f1.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RescalePsiEvenTauBimultIff
import Theorems.hex_a9.hex_7d.Thm_GlobalTheory_PolDeg_QuadIff_germU_injective
import Theorems.hex_03.hex_e8.Thm_GlobalTheory_PolDeg_QuadIff_even_iff
import Theorems.hex_02.hex_39.Thm_GlobalTheory_PolDeg_QuadIff_val_psi_rescale
import Theorems.hex_81.hex_8c.Thm_GlobalTheory_PolDeg_QuadIff_alg_even
import Theorems.hex_06.hex_c0.Thm_GlobalTheory_PrincipalIntegral_sym
import Theorems.hex_34.hex_38.Thm_GlobalTheory_TauValues_even_iff
import Theorems.hex_74.hex_97.Thm_GlobalTheory_ThetaFamily_IsFibreFrame_rescale
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PolDeg GlobalTheory.PolDeg.QuadIff
variable {R : Type} [CommRing R] [IsDomain R]
namespace GlobalTheory.PolDeg.QuadIff
theorem _root_.solution (D : DegPre R) (g : D.X → (FractionRing R)ˣ) (h : D.PsiEven) (χ : D.X) {z : (TK R).left} {J}
    (hJ : Good D.P.L z J) :
    val ((rescale D g).psi (-χ : D.X)) (𝟙 _) z J * val (LB.pullGen D.P.L _ _ D.sym (D.xK χ)) (𝟙 _) z J =
      val ((rescale D g).psi χ) (𝟙 _) z J ↔ g (-χ) = g χ := by
  rw [val_psi_rescale D g hJ, val_psi_rescale D g hJ, alg_even ((even_iff D).1 h χ z J hJ)]
  exact (germU_injective z).eq_iff
end GlobalTheory.PolDeg.QuadIff
