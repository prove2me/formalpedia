-- Prove2me | solution 1 for GlobalTheory.LevelDescent.exists_geomPt_specializes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T04:40:37.142597+00:00
-- url     : https://prove2.me/submissions/83dc7d21-4ee1-4b67-b111-f114b1e49894

import Mathlib
import Definitions.hex_3f.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SRelOneOneIff
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_29.hex_29.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsSymplecticOfTranslFixed
import Definitions.hex_98.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInclusionCyclotomicAwayRingFiniteEtale
import Definitions.hex_ed.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsNoetherianRingCompletedStalkSiegelFibrePower
import Definitions.hex_67.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SmoothOfRelativeDimensionOfGenerization
import Definitions.hex_c1.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelObjectPullbackExistsAndPrincipal
import Definitions.hex_ed.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeomPtSpecializes
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_cc.hex_af.Thm_GlobalTheory_FamGlue_exists_geomPt
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_FullSiegel_exists_geomPt
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_53.hex_cc.Thm_GlobalTheory_SiegelTypings_exists_geomPt
import Theorems.hex_3a.hex_de.Thm_GlobalTheory_ThetaCone_isPrime
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_8e.hex_bf.Thm_GlobalTheory_ZM_UnivProp_exists_geomPt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZM GlobalTheory.SiegLev GlobalTheory.SiegelTor
open scoped CategoryTheory.Obj
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelFamilyZetaUnit GlobalTheory.SiegelTypings
noncomputable section
open GlobalTheory GlobalTheory.LevelDescent
open GlobalTheory.SiegelPull GlobalTheory.CharZeroPts
namespace GlobalTheory.LevelDescent
theorem _root_.solution (R : Type) [CommRing R] (R₁ : Subring R) (p : Sp R₁) :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (z : Sp K ⟶ Sp R), ∀ u, (z ≫ spMap R₁.subtype) u ⤳ p := by
  haveI := p.isPrime
  obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal R₁)) (J := p.asIdeal) bot_le
  obtain ⟨P, hP, hPq⟩ :=
    Ideal.exists_comap_eq_of_mem_minimalPrimes_of_injective (f := R₁.subtype) Subtype.val_injective q hq
  obtain ⟨K, _, _, t, ht⟩ := GlobalTheory.SiegelTypings.exists_geomPt (S := Sp R) ⟨P, hP⟩
  refine ⟨K, inferInstance, inferInstance, t, fun u => ?_⟩
  have e : t u = ⟨P, hP⟩ := by
    obtain ⟨v, hv⟩ := ht
    rw [Subsingleton.elim u v, hv]
  rw [Scheme.Hom.comp_apply, e]
  refine (PrimeSpectrum.le_iff_specializes _ _).1 ?_
  show P.comap R₁.subtype ≤ p.asIdeal
  rw [hPq]
  exact hqp
end GlobalTheory.LevelDescent
