-- Prove2me | solution 1 for GlobalTheory.TopInv.phiT_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T13:39:12.340488+00:00
-- url     : https://prove2.me/submissions/f72a48c4-675b-466a-858d-a0125c0833a7

import Mathlib
import Definitions.hex_69.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_WeightedChainData
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeFinal
import Theorems.hex_09.hex_bb.Thm_GlobalTheory_TopInv_ite_ctx

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions
noncomputable section
open GlobalTheory GlobalTheory.TopInv
open Formalism.L2.Col.LocE Formalism.L2.Col.Loc
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {a b : ℕ}
namespace GlobalTheory.TopInv
theorem _root_.solution {ST SG SG' : Finset (HeightOneSpectrum (𝓞 E))} (d : Deco E a ST SG) (d' : Deco E b ST SG') (hd' : d'.Ok)
    (x y₀ : HomE E a b) (c : 𝓞 E) (hc : ∀ P : ST, c ∈ P.1.asIdeal)
    (hy : ∀ P : ST, ∀ v ∈ d.at P.1, y₀ v ∈ d'.at P.1) : phiT K d d' (x + c • y₀) = phiT K d d' x := by
  classical
  unfold phiT
  refine ite_ctx (forall_congr' fun P => forall_congr' fun v => forall_congr' fun hv => ?_) fun _ => rfl
  have h1 : c • y₀ v ∈ d'.at P.1 := Submodule.smul_mem _ c (hy P v hv)
  rw [LinearMap.add_apply, LinearMap.smul_apply, Submodule.add_mem_iff_left _ h1]
  refine and_congr_right fun h => ?_
  rw [hd'.f_add P _ h _ h1, hd'.f_smul P c _ (hy P v hv), Ideal.Quotient.eq_zero_iff_mem.2 (hc P), zero_mul, add_zero]
end GlobalTheory.TopInv
