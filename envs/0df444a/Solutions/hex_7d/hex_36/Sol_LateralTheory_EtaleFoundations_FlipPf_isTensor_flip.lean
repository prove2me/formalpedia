-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.FlipPf.isTensor_flip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:44:13.84013+00:00
-- url     : https://prove2.me/submissions/3e1af7db-fc68-467c-aa91-b80a749575bb

import Definitions.hex_db.hex_67.Def_Development_EtaleCohomology_TateTwists_EtaleComplexPairingFlipExists
import Definitions.hex_4e.hex_33.Def_Development_EtaleCohomology_TateTwists_IsTensorFlip
import Theorems.hex_84.hex_1a.Thm_LateralTheory_EtaleFoundations_FlipPf_lift_sw
import Theorems.hex_eb.hex_b4.Thm_LateralTheory_EtaleFoundations_FlipPf_sw_sw
import Theorems.hex_e6.hex_db.Thm_LateralTheory_EtaleFoundations_FlipPf_res_sw
import Theorems.hex_36.hex_ed.Thm_P2M_LateralTheory_EtaleFoundations_FlipPf_lift_sw__979f52249140

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open scoped DirectSum TensorProduct
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.FlipPf
open GlobalTheory.EtC
variable {R : Type} [CommRing R]
namespace LateralTheory.EtaleFoundations.FlipPf
theorem _root_.solution {I J K : Cx R} (μ : Pair I J K) (hμ : μ.IsTensor) : (flipPair μ).IsTensor := by
  obtain ⟨hs, hi⟩ := hμ
  constructor
  · intro U w y
    obtain ⟨S, hS, hP⟩ := hs U w y
    refine ⟨S, hS, fun V g hg => ?_⟩
    obtain ⟨x, hx⟩ := hP V g hg
    exact ⟨sw I J V w x, by rw [lift_sw, hx]⟩
  · intro U w x hx
    have h0 : μ.lift U w (sw J I U w x) = 0 := by rw [lift_sw', hx]
    obtain ⟨S, hS, hP⟩ := hi U w _ h0
    refine ⟨S, hS, fun V g hg => ?_⟩
    have h1 : Tens.res g w (sw J I U w x) = 0 := hP V g hg
    show Tens.res g w x = 0
    rw [← sw_sw J I U w x, res_sw, h1, map_zero]
end LateralTheory.EtaleFoundations.FlipPf
