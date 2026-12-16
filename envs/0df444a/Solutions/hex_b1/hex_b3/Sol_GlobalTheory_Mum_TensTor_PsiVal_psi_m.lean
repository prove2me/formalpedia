-- Prove2me | solution 1 for GlobalTheory.Mum.TensTor.PsiVal.psi_m
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T08:41:34.058793+00:00
-- url     : https://prove2.me/submissions/6f8e4f4f-eb97-4504-8da3-42945e26822b

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_e7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensFacts
import Definitions.hex_7a.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorDataPsiValuesThroughBundleIso
import Theorems.hex_64.hex_4f.Thm_GlobalTheory_Mum_TensTor_PsiVal_toStk_vF
import Theorems.hex_06.hex_6a.Thm_GlobalTheory_Mum_TensTor_PsiVal_good_of
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_04.hex_ee.Thm_GlobalTheory_Ex_FamVal_toStk_vF
import Theorems.hex_8f.hex_08.Thm_GlobalTheory_Ex_GtValues_toStk_vF
import Theorems.hex_52.hex_c1.Thm_GlobalTheory_FitMatch_toStk_vF
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_e7.hex_c6.Thm_GlobalTheory_ThetaInValues_toStk_vF
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_56.hex_f2.Thm_P2M_GlobalTheory_ZH_TwSec___eq_b4188f5c84f4
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory.Ex GlobalTheory.Mum.TensTor
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.TensTor GlobalTheory.Mum.TensTor.PsiVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {R : Type} [CommRing R] [IsDomain R] {D D' : DegPre R} {r : ℕ} {W : Matrix (Fin r) (Fin r) ℤ}
  {F : Type} [Field F] [Algebra (FractionRing R) F] {N N' : NumD F}
namespace GlobalTheory.Mum.TensTor.PsiVal
theorem _root_.solution (ν : NumOf D F N) (z : Sp F) (χ : N.X) :
    Units.map (toStk z).toMonoidHom (N.ψ χ) = val (D.psi (ν.eX χ)) (jFK (R := R) F) z ν.J * val D.rig (jFK (R := R) F ≫ jK R) z ν.J := by
  apply Units.ext
  change toStk z (N.ψ χ : F) = _
  rw [ν.ψ_eq χ, map_mul, toStk_vF _ _ z _ (good_of ν z), toStk_vF _ _ z _ (good_of ν z)]
  rfl
end GlobalTheory.Mum.TensTor.PsiVal
