-- Prove2me | solution 1 for P2M_Formalism_MainNotions_UnusedSlot80_UnivF_lam___8772b922594e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:42:00.691256+00:00
-- url     : https://prove2.me/submissions/24971f54-c931-491e-b6bd-b0206aa0fefe

import Mathlib
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_32.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeMembershipPolynomialGamma
import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
import Definitions.hex_4f.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsobaricMultiplicityOne
import Definitions.hex_77.hex_09.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniversalGeneralOfRestriction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module Submodule
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.UnivF
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module TensorProduct Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.UnusedSlot80.UnivF
theorem _root_.solution (hS : Formalism.MainNotions.UnusedSlot80.KL.PsStable W) (A : ArcP n) (a : ZMod n) (e : ℕ) :
    ∃ w ∈ W.AΔ, ∃ w' ∈ W.AΔ, w' * w = 1 ∧ W.γA W.gam (abelian₂ W A a e) = w * abelian₂ W A a e := by
  choose r hr r' hr' hrr hγ using hS
  refine ⟨∏ s ∈ Finset.range e, r s ^ A.Hs a e s,
    W.AΔ.prod_mem fun s _ => W.AΔ.pow_mem (hr s) _,
    ∏ s ∈ Finset.range e, r' s ^ A.Hs a e s,
    W.AΔ.prod_mem fun s _ => W.AΔ.pow_mem (hr' s) _, ?_, ?_⟩
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun s _ => ?_
    rw [← mul_pow, mul_comm, hrr s, one_pow]
  · unfold abelian₂
    rw [map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [map_pow, hγ s, mul_pow]
end Formalism.MainNotions.UnusedSlot80.UnivF
