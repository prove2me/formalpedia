-- Prove2me | solution 1 for P2M_Formalism_MainNotions_UnusedSlot80_UnivC_inNL_mul__29199a05a916
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:19:32.725207+00:00
-- url     : https://prove2.me/submissions/a167f8f9-d393-4fa7-92a7-62b5ddd0824e

import Mathlib
import Definitions.hex_c4.hex_24.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfFrame
import Definitions.hex_5a.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_PsCoprimeOf
import Definitions.hex_5f.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorGeneralOfRingCondition
import Definitions.hex_89.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondComparisonInCoordinates
import Definitions.hex_32.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeMembershipPolynomialGamma
import Theorems.hex_a7.hex_62.Thm_P2M_Formalism_MainNotions_UnusedSlot80_UnivC_secIn_mul__9cbe7283ad61
import Theorems.hex_b8.hex_88.Thm_Formalism_MainNotions_UnusedSlot80_UnivC_inFr_lam_iff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_54.hex_e1.Thm_P2M_Formalism_MainNotions_UnusedSlot80_KL_inId_mul__e649ab873a46


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.UnivC
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80.KL
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
local notation "ιE" => algebraMap (LetA O n) W.EE
variable (T : LocLat G Qp LL O) (A : ArcP n) (a : ZMod n) (e : ℕ) {d : ℕ} (b : Fin d → W.DD T)
namespace Formalism.MainNotions.UnusedSlot80.UnivC
theorem _root_.solution {c : LetA O n} (hc : c ∈ W.AΔ) {f : Fin d → W.EE}
    (hf : InNL W T a e (abelian₂ W A a e) b f) : InNL W T a e (abelian₂ W A a e) b fun k => ιE c * f k := by
  obtain ⟨hf1, κ, hf2⟩ := hf
  refine ⟨fun k => ?_, κ, ?_⟩
  · exact (inFr_lam_iff W A a e _).2 (inId_mulι W ((inFr_lam_iff W A a e _).1 (hf1 k)) hc)
  · have := secIn_mulι W hc hf2
    convert this using 1
    funext k
    ring
end Formalism.MainNotions.UnusedSlot80.UnivC
