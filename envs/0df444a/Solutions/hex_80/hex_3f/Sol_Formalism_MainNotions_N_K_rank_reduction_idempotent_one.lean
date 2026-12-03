-- Prove2me | solution 1 for Formalism.MainNotions.N.K.rank_reduction_idempotent_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:37:03.968331+00:00
-- url     : https://prove2.me/submissions/934182fb-4805-426c-adef-483f8ad94887

import Definitions.hex_ee.hex_40.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_GaloisTheoremThirdForms
import Definitions.hex_ea.hex_bc.Def_Formalism_AdmissibleDesigns_RankReductionIdempotentOne
import Theorems.hex_a2.hex_ce.Thm_Formalism_RepresentationBoundsCohomology_SF_idempotent_rank_one_at_point


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
open Finset Classical
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.SF
open Formalism.RepresentationBoundsCohomology.ringDataObjects
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {X d G : Type}
  [Fintype d] [DecidableEq d] [Group G] {t : ℕ} {bl : d → Fin (t + 1)}
variable (Dd : RingData O X d G t bl) (T : Subalgebra O (X → O)) (ht : 1 ≤ t)
  [∀ k, SMulCommClass Dd.R' O (blockRestrictedRepresentationType bl Dd.ρk k)]
namespace Formalism.MainNotions.N.K
theorem _root_.solution {T : Subalgebra O (X → O)} {r₀ : G →* (X → Matrix d d O)} {π : X} {χ₁ ε : G →* Oˣ} {g₀ : G}
    {eB e₁ s : X → Matrix d d O} (hI : IdemHyp O T r₀ π bl eB e₁) (hD : RingDef O T r₀ π χ₁ ε g₀ eB e₁ s Dd) :
    ((Dd.ρk 0 Dd.e₁).map (algebraMap O (FractionRing O))).rank = 1 :=
  idempotent_rank_one_at_point hI hD
end Formalism.MainNotions.N.K
