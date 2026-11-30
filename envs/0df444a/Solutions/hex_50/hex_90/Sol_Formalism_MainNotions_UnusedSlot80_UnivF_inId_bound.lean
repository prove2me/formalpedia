-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.UnivF.inId_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:44:06.420134+00:00
-- url     : https://prove2.me/submissions/4c3ee030-1428-4a9e-9744-af281ffb9ad1

import Mathlib
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_32.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeMembershipPolynomialGamma
import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
import Definitions.hex_4f.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsobaricMultiplicityOne
import Definitions.hex_77.hex_09.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniversalGeneralOfRestriction
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
noncomputable section
open Classical
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.UnivF
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module TensorProduct Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.WachCoordinates.Br
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.UnusedSlot80.UnivF
theorem _root_.solution (a : ZMod n) (e : ℕ) (α : ℕ → ℤ) (E : ℕ → ℕ) (hαE : ∀ s < e, -(E s : ℤ) ≤ α s)
    {g : W.EE} (hg : InId W a e α g) :
    ∃ z ∈ W.AΔ, algebraMap (LetA O n) W.EE (∏ s ∈ Finset.range e, ps W s ^ E s) * g =
      algebraMap (LetA O n) W.EE (letE a * (∏ s ∈ Finset.range e, ps W s ^ (α s + E s).toNat) * z) := by
  obtain ⟨u, hu, hgu⟩ := hg
  refine ⟨u, hu, ?_⟩
  have hsplit : ∏ s ∈ Finset.range e, ps W s ^ E s =
      (∏ s ∈ Finset.range e, ps W s ^ (E s - (-(α s)).toNat)) *
        ∏ s ∈ Finset.range e, ps W s ^ (-(α s)).toNat := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s hs => ?_
    have := hαE s (Finset.mem_range.1 hs)
    rw [← pow_add]
    congr 1
    omega
  have hnum : (∏ s ∈ Finset.range e, ps W s ^ (E s - (-(α s)).toNat)) *
      ∏ s ∈ Finset.range e, ps W s ^ (α s).toNat =
      ∏ s ∈ Finset.range e, ps W s ^ (α s + E s).toNat := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s hs => ?_
    have := hαE s (Finset.mem_range.1 hs)
    rw [← pow_add]
    congr 1
    omega
  rw [hsplit, map_mul, mul_assoc, hgu, ← map_mul, ← hnum]
  congr 1
  ring
end Formalism.MainNotions.UnusedSlot80.UnivF
