-- Prove2me | solution 1 for GlobalTheory.MumPull.exists_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T10:50:02.669574+00:00
-- url     : https://prove2.me/submissions/e0ed734e-2439-4aaa-9bc1-b2459e7e0538

import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_de.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsDegDataIsPullDeg
import Definitions.hex_26.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFiniteCubeInduction
import Definitions.hex_e2.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHoldStatement
import Definitions.hex_01.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDegenerationDataPullbackInjectiveLocalHom
import Theorems.hex_db.hex_73.Thm_GlobalTheory_MumPull_specOf_genericPoint
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_c3.hex_3f.Thm_GlobalTheory_PsiSpread_exists_psiOn
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_84.hex_86.Thm_GlobalTheory_T_all_six_abelian_scheme_laws_hold
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_1a.hex_f9.Thm_GlobalTheory_ZJ_TestNorm_IsLift_base
import Theorems.hex_ed.hex_12.Thm_GlobalTheory_exists_degData_isPullDeg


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
open GlobalTheory GlobalTheory.MumPull
namespace GlobalTheory.MumPull
theorem _root_.solution : ∀ (R R' : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [CommRing R'] [IsDomain R'] [IsLocalRing R'] (ρ : R →+* R'), Function.Injective ρ → IsLocalHom ρ → ∀ D : DegData R (maximalIdeal R), ∃ D' : DegData R' (maximalIdeal R'), Nonempty (IsPullDeg ρ D.toPre D'.toPre) := by
  intro R R' _ _ _ _ _ _ ρ hρ hloc D
  obtain ⟨L, -⟩ := GlobalTheory.T.all_six_abelian_scheme_laws_hold
  obtain ⟨W, hW, hψ⟩ := GlobalTheory.PsiSpread.exists_psiOn D.toPre D.tau_bimult
  have hη : (specOf ρ).base (genericPoint (Spec (CommRingCat.of R'))) ∈ W := by
    rw [specOf_genericPoint ρ hρ]; exact hW
  have hI : (maximalIdeal R).map ρ ≤ maximalIdeal R' :=
    ((IsLocalRing.local_hom_TFAE ρ).out 0 2).1 hloc
  obtain ⟨D', hD, -, -⟩ := GlobalTheory.exists_degData_isPullDeg L.polBaseChange L.globalFns R R' (maximalIdeal R)
    (maximalIdeal R') ρ hI D W hψ hη
  exact ⟨D', ⟨hD⟩⟩
end GlobalTheory.MumPull
