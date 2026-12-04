-- Prove2me | solution 1 for GlobalTheory.ColRows.KerSizes.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:06:00.783485+00:00
-- url     : https://prove2.me/submissions/09f3c0b2-5625-4197-907b-ff96ecbbdd42

import Mathlib
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_55.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ColHeightSharpWith
import Definitions.hex_8c.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KerSizes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ColRows
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : G.Inst D L} {Gl : G.LatInst D} {K : G.Consts} {Y : DivX D} {cX : ExtraC}
  {ex : Extra D L hT Gi Gl K Y cX}
namespace GlobalTheory.ColRows
namespace KerSizes
theorem _root_.solution {t : KerEntTied ex} {W : Wts t.X t.Pr.Word D.R} {Del h0 : ℕ} {CY CT CT' : ℝ} (h : KerSizes t W Del h0 CY CT)
    (hC : CT ≤ CT') (hL : 0 ≤ L.sc.L) : KerSizes t W Del h0 CY CT' :=
  ⟨h.sizes, h.what₂, fun u => (h.logT u).trans (by
    have : (0 : ℝ) ≤ D.R.m := Nat.cast_nonneg _
    gcongr)⟩
end KerSizes
end GlobalTheory.ColRows
