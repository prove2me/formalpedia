-- Prove2me | solution 1 for GlobalTheory.BCT.GeoFin.charpoly_nrmL_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T19:05:28.418308+00:00
-- url     : https://prove2.me/submissions/a48fd326-6004-4bc7-aaf6-be4eee0ac406

import Definitions.hex_d3.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeLevelFamilyIff
import Definitions.hex_f3.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCharPolyCoeffBounded
import Theorems.hex_fa.hex_c8.Thm_GlobalTheory_BCT_GeoFin_nrmL_mem_KGL
import Theorems.hex_60.hex_6b.Thm_GlobalTheory_BCT_GeoFin_charpoly_coeff_of_mem_KGL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open scoped Classical TensorProduct
open GlobalTheory.BCT
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.GeoFin
namespace GlobalTheory.BCT.GeoFin
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (w : Pl E),
    IsLevel (thL n w) (GlobalTheory.LFun.KGL w n) (GlobalTheory.LFun.KGL w n) → ∀ y ∈ GlobalTheory.LFun.KGL w n,
      (∀ i, Valued.v ((nrmL n w y).val.charpoly.coeff i) ≤ 1) ∧ 1 ≤ Valued.v ((nrmL n w y).val.charpoly.coeff 0) :=
  fun _ _ _ _ n w hL y hy => charpoly_coeff_of_mem_KGL n w (nrmL_mem_KGL n w hL hy)
end GlobalTheory.BCT.GeoFin
