-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.SF.idempotent_rank_one_at_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:20:26.912417+00:00
-- url     : https://prove2.me/submissions/46a7b168-614e-4fa3-b92d-823468f2eff1

import Definitions.hex_09.hex_54.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_ChainWithExtensionOfSplit
import Definitions.hex_ab.hex_65.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_SurjectionOfRankOneIdempotent
import Definitions.hex_51.hex_ee.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_IdempotentRankOneAtPoint
import Theorems.hex_89.hex_fc.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_rank_block


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.SF
open Formalism.NG Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.ringDataObjects
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {X d G : Type}
  [Fintype d] [DecidableEq d] [Group G] {t : ℕ} {bl : d → Fin (t + 1)} {T : Subalgebra O (X → O)}
  {r₀ : G →* (X → Matrix d d O)} {π : X} {χ₁ ε : G →* Oˣ} {g₀ : G} {eB e₁ s : X → Matrix d d O}
  {D : RingData O X d G t bl}
namespace Formalism.RepresentationBoundsCohomology.SF
theorem _root_.solution (hI : IdemHyp O T r₀ π bl eB e₁) (hD : RingDef O T r₀ π χ₁ ε g₀ eB e₁ s D) :
    ((D.ρk 0 D.e₁).map (algebraMap O (FractionRing O))).rank = 1 := by
  obtain ⟨-, -, -, -, hpπ, -, -, -, -, -, -, -, -, he1, -, -, hρπ, hρk, -⟩ := hD
  obtain ⟨-, -, -, -, -, -, -, hrk1, -, he1π⟩ := hI
  have h2 : (D.ρk 0 D.e₁).map (algebraMap O (FractionRing O)) =
      ((e₁ π).map (algebraMap O (FractionRing O))).toSquareBlock bl 0 := by
    rw [← hρk]
    ext i j
    have h := congrFun (congrFun (hρπ D.e₁) i.1) j.1
    rw [he1, hpπ] at h
    exact h
  rw [h2, rank_block bl 0 _ (fun a b hab => by
    show algebraMap O (FractionRing O) (e₁ π a b) = 0
    rw [he1π a b hab, map_zero])]
  exact hrk1 π
end Formalism.RepresentationBoundsCohomology.SF
