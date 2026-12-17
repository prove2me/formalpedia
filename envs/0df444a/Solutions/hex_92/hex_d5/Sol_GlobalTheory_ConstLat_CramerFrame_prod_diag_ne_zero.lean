-- Prove2me | solution 1 for GlobalTheory.ConstLat.CramerFrame.prod_diag_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:04:32.984266+00:00
-- url     : https://prove2.me/submissions/02c3fa9c-54b7-4872-a9e5-40eb4e5f5be3

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_58.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameRight
import Definitions.hex_fa.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FnEquivApply
import Definitions.hex_a0.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinorAtMulUpperTriangular
import Definitions.hex_36.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinorsTriangularChangeInvariant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat GlobalTheory.WholeFlag.Glue GlobalTheory.ConstLat.CramerFrame
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConstLat GlobalTheory.ConstLat.CramerFrame
namespace GlobalTheory.ConstLat.CramerFrame
theorem _root_.solution {K : Type} [Field K] {g : ℕ} (Tm : Matrix (Fin g) (Fin g) K) (hd : ∀ i, Tm i i ≠ 0)
    (k : ℕ) (hk : k ≤ g) : (∏ i : Fin k, Tm (Fin.castLE hk i) (Fin.castLE hk i)) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => hd _
end GlobalTheory.ConstLat.CramerFrame
