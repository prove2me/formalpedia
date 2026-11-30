-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln17.frobenius_pow_mem_pullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:42:58.661127+00:00
-- url     : https://prove2.me/submissions/1fb644fa-7921-4b5a-b505-1524682bdb16

import Mathlib
import Definitions.hex_52.hex_0a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcGamLiftCore
import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_ba.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_SmulPowDifferenceIdentity
import Theorems.hex_ab.hex_3d.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_Pp_gen
import Theorems.hex_64.hex_6b.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_Pp_ind
import Theorems.hex_e0.hex_21.Thm_P2M_Formalism_MainNotions_UnusedSlot80_PhiPowers__A_pow_mem_A__f49f42c0b392
import Theorems.hex_5c.hex_91.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2__pow_smul_3413c69221d1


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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln17
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Module Formalism.MainNotions.UnusedSlot80
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.N.Ln17
theorem _root_.solution (T : LocLat G Qp LL O) (c : ZMod n) (j k : ℕ) :
    ∀ y ∈ Pp W T c j, ((W.φD T) ^ k) y ∈ Pp W T c (k + j) := by
  refine Relay2.Pp_ind W T c j _ (by rw [map_zero]; exact (Pp W T c (k + j)).zero_mem)
    (fun x y hx hy => by rw [map_add]; exact (Pp W T c (k + j)).add_mem hx hy)
    (fun x hx => by rw [map_neg]; exact (Pp W T c (k + j)).neg_mem hx) ?_
  intro a ha x hx
  rw [Relay2.φpow_smul, ← Module.End.mul_apply, ← pow_add]
  exact Relay2.Pp_gen W T c (k + j) (PhiPowers.φA_pow_mem_AΔ W ha k) hx
end Formalism.MainNotions.N.Ln17
