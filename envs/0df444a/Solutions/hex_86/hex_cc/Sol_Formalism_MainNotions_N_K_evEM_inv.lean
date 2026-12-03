-- Prove2me | solution 1 for Formalism.MainNotions.N.K.evEM_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:39:18.644258+00:00
-- url     : https://prove2.me/submissions/88e9d92e-0dd4-42e7-94b5-7a16a20f46fd

import Definitions.hex_ee.hex_40.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_GaloisTheoremThirdForms
import Definitions.hex_ea.hex_bc.Def_Formalism_AdmissibleDesigns_RankReductionIdempotentOne
import Theorems.hex_18.hex_3b.Thm_Formalism_MainNotions_N_K_incl_smul
import Theorems.hex_72.hex_9b.Thm_Formalism_MainNotions_N_K_evEM_val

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
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {A : Type} [Ring A] [Algebra O A]
  {m : Type} [Fintype m] [DecidableEq m]
namespace Formalism.MainNotions.N.K
theorem _root_.solution {T' G : Type} [CommRing T'] [Algebra T' A] [Group G] (r : G →* A) (χ : G →* T'ˣ)
    (ρ₁ : A →ₐ[O] Matrix m m O) (E : A) (δO : O) (hE : ρ₁ E = δO • (1 : Matrix m m O))
    (hu : ∀ g (v : LatQ O m ρ₁.toRingHom), uElt r χ g • v = v) (g : G) (p : LeftId O E) :
    evEM ρ₁ E δO hE (uElt r χ g • p) = evEM ρ₁ E δO hE p := by
  apply Subtype.ext
  rw [evEM_val, evEM_val, incl_smul, map_mul,
    mat_eq_of_act ρ₁ (uElt r χ g) 1 (fun v => by rw [one_smul]; exact hu g v), one_smul, one_mul]
end Formalism.MainNotions.N.K
