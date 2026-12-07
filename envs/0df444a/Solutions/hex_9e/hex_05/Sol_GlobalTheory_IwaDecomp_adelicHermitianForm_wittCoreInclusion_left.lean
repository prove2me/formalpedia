-- Prove2me | solution 1 for GlobalTheory.IwaDecomp.adelicHermitianForm_wittCoreInclusion_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T21:40:57.775946+00:00
-- url     : https://prove2.me/submissions/963cdf54-ea4a-4064-8dcd-904743da752d

import Mathlib
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittCoreEmbeddingPreservesSupportedUnitarySubgro
import Definitions.hex_d4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBaseChangeFiniteAdeleRingEquiv
import Definitions.hex_c4.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticeAtPlaceSplitsHyperbolicPlusCore
import Theorems.hex_df.hex_3b.Thm_GlobalTheory_IwaDecomp_hermAt_eq_dot
import Theorems.hex_62.hex_38.Thm_GlobalTheory_IwaDecomp_wittCoreProjection_conjTranspose_gram_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.IwaPlace Matrix
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.IwaDecomp
variable {D : D7}
namespace GlobalTheory.IwaDecomp
theorem _root_.solution {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ) (y : Fin S₀.rank → AE D) (w : Fin S.rank → AE D) :
    hermAt S (d.j0 *ᵥ y) w = hermAt S₀ y (d.p0 *ᵥ w) := by
  rw [hermAt_eq_dot, hermAt_eq_dot]
  have h1 : (fun i => cA D ((d.p0 *ᵥ w) i)) = d.p0.map (cA D) *ᵥ fun i => cA D (w i) := by
    funext i
    exact RingHom.map_mulVec (cA D) d.p0 w i
  rw [h1]
  conv_rhs => rw [dotProduct_comm, dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose]
  change _ = (fun i => cA D (w i)) ⬝ᵥ (adj d.p0 *ᵥ (gA S₀ *ᵥ y))
  rw [Matrix.mulVec_mulVec, ← wittCoreProjection_conjTranspose_gram_eq, ← Matrix.mulVec_mulVec]
end GlobalTheory.IwaDecomp
