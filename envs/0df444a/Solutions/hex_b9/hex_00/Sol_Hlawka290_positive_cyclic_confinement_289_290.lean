-- Prove2me | solution 1 for Hlawka290.positive_cyclic_confinement_289_290
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-05T20:37:20.586674+00:00
-- url     : https://prove2.me/submissions/d31f455d-a630-4921-b740-e524629891a0

import Definitions.hex_0e.hex_05.Def_Hlawka289PositiveCyclicReplay0
import Definitions.hex_58.hex_0e.Def_Hlawka289PositiveCyclicReplay1Min
import Definitions.hex_d0.hex_9c.Def_Hlawka289PositiveCyclicReplay1Max
import Definitions.hex_17.hex_8b.Def_Hlawka289PositiveCyclicReplay2Min
import Definitions.hex_65.hex_1e.Def_Hlawka289PositiveCyclicReplay2Max

set_option Elab.async false

section
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private theorem positive289_cyclic_first {p κ : ℝ} {P : PairSignMatrix}
    (lo : (289/100:ℝ)≤p) (hi : p≤29/10)
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000:ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (hκ : κ≤cyclicConstant p) (state : GlobalPairFailure p (cyclicConstant p) κ P)
    (chart : PositiveOrdered p 1 3 (2/3) (pairOrbitRow P) (positive310Order true)) (j : Fin 3) :
    let X := pairOrbitRow P
    if (0:Fin 3)=j then -((110213/100000 : ℝ))*averageOffDiagonal X≤X 0 j ∧ X 0 j≤-((361/500 : ℝ))*averageOffDiagonal X
      else ((41/50 : ℝ))*averageOffDiagonal X≤X 0 j ∧ X 0 j≤((59/50 : ℝ))*averageOffDiagonal X := by
  have hp : 2<p := by linarith only [lo]
  have scalar := affine_scalar_bandLower271Collision137P289d100To29d10StationaryFloor21d500 p lo hi
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,dominant⟩ := scalar
  have fixed := orderedChart_for_certified_frame (d:=(683763/1000000:ℝ)) (by linarith only [hp])
    (hk.trans_le kBound.le).le kBound.le hq₀ hq₁ envelope (by norm_num) dominant chart.1 state.negative
  have floor (i : Fin 3) := stationaryLocalRowFloor_of_chart (r:=21/500)
    hp hi hk kBound.le hq₀ hq₁ (by norm_num) (by norm_num) (by norm_num) state fixed i
  rw [show (3:ℝ)*(17849/20000)=53547/20000 by norm_num] at fixed
  fin_cases j
  · rw [if_pos (by decide +kernel)]
    change -((110213/100000 : ℝ))*averageOffDiagonal (pairOrbitRow P)≤(pairOrbitRow P) 0 0 ∧ (pairOrbitRow P) 0 0≤-((361/500 : ℝ))*averageOffDiagonal (pairOrbitRow P)
    constructor
    · by_contra! escape
      apply physical289Positive1Diag0Min289d100To29d10CompactGrouped4Support16 p lo hi (pairOrbitRow P) ?_ floor ?_
      · change OrderedChart p ((52829/50000:ℚ):ℝ) ((53547/20000:ℚ):ℝ) ((683763/1000000:ℚ):ℝ) (pairOrbitRow P) (positive310Order true) (fun _ _ => true)
        simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using fixed
      · linarith only [escape]
    · by_contra! escape
      apply physical289Positive1Diag0Max289d100To29d10CompactGrouped4Support16 p lo hi (pairOrbitRow P) ?_ floor ?_
      · change OrderedChart p ((52829/50000:ℚ):ℝ) ((53547/20000:ℚ):ℝ) ((683763/1000000:ℚ):ℝ) (pairOrbitRow P) (positive310Order true) (fun _ _ => true)
        simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using fixed
      · linarith only [escape]
  · rw [if_neg (by decide +kernel)]
    change ((41/50 : ℝ))*averageOffDiagonal (pairOrbitRow P)≤(pairOrbitRow P) 0 1 ∧ (pairOrbitRow P) 0 1≤((59/50 : ℝ))*averageOffDiagonal (pairOrbitRow P)
    constructor
    · by_contra! escape
      apply physical289Positive1Off01Min289d100To29d10CompactGrouped4Support16 p lo hi (pairOrbitRow P) ?_ floor ?_
      · change OrderedChart p ((52829/50000:ℚ):ℝ) ((53547/20000:ℚ):ℝ) ((683763/1000000:ℚ):ℝ) (pairOrbitRow P) (positive310Order true) (fun _ _ => true)
        simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using fixed
      · linarith only [escape]
    · by_contra! escape
      apply physical289Positive1Off01Max289d100To29d10CompactGrouped4Support16 p lo hi (pairOrbitRow P) ?_ floor ?_
      · change OrderedChart p ((52829/50000:ℚ):ℝ) ((53547/20000:ℚ):ℝ) ((683763/1000000:ℚ):ℝ) (pairOrbitRow P) (positive310Order true) (fun _ _ => true)
        simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using fixed
      · linarith only [escape]
  · rw [if_neg (by decide +kernel)]
    change ((41/50 : ℝ))*averageOffDiagonal (pairOrbitRow P)≤(pairOrbitRow P) 0 2 ∧ (pairOrbitRow P) 0 2≤((59/50 : ℝ))*averageOffDiagonal (pairOrbitRow P)
    constructor
    · by_contra! escape
      apply physical289Positive1Off02Min289d100To29d10CompactGrouped4Support16 p lo hi (pairOrbitRow P) ?_ floor ?_
      · change OrderedChart p ((52829/50000:ℚ):ℝ) ((53547/20000:ℚ):ℝ) ((683763/1000000:ℚ):ℝ) (pairOrbitRow P) (positive310Order true) (fun _ _ => true)
        simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using fixed
      · linarith only [escape]
    · by_contra! escape
      apply physical289Positive1Off02Max289d100To29d10CompactGrouped4Support16 p lo hi (pairOrbitRow P) ?_ floor ?_
      · change OrderedChart p ((52829/50000:ℚ):ℝ) ((53547/20000:ℚ):ℝ) ((683763/1000000:ℚ):ℝ) (pairOrbitRow P) (positive310Order true) (fun _ _ => true)
        simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using fixed
      · linarith only [escape]

theorem positive289_cyclic_box {p κ : ℝ} {P : PairSignMatrix}
    (lo : (289/100:ℝ)≤p) (hi : p≤29/10)
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000:ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (hκ : κ≤cyclicConstant p) (state : GlobalPairFailure p (cyclicConstant p) κ P)
    (chart : PositiveOrdered p 1 3 (2/3) (pairOrbitRow P) (positive310Order true)) :
    RelativeCyclicBox 1 (361/500 : ℝ) (110213/100000 : ℝ) (41/50 : ℝ) (59/50 : ℝ) (pairOrbitRow P) := by
  intro i j
  obtain ⟨r,image,move⟩ := positive310Order_cyclic_move i
  let e := permutation3 r
  let Y := transform e e (fun _ => true) P
  have transformed := positive_chart_conjugate chart e
  rw [move,←pairOrbitRow_transform] at transformed
  have moved := GlobalPairFailure.moveActivation state e e (fun _ => true)
  have h := positive289_cyclic_first lo hi ordinary hκ moved transformed (e.symm j)
  change (if (0:Fin 3)=e.symm j then
    -((110213/100000 : ℝ))*averageOffDiagonal (pairOrbitRow Y)≤pairOrbitRow Y 0 (e.symm j) ∧
      pairOrbitRow Y 0 (e.symm j)≤-((361/500 : ℝ))*averageOffDiagonal (pairOrbitRow Y)
    else ((41/50 : ℝ))*averageOffDiagonal (pairOrbitRow Y)≤pairOrbitRow Y 0 (e.symm j) ∧
      pairOrbitRow Y 0 (e.symm j)≤((59/50 : ℝ))*averageOffDiagonal (pairOrbitRow Y)) at h
  have index : (0:Fin 3)=e.symm j ↔ i=j := by
    rw [Equiv.eq_symm_apply,show e 0=i from image]
  simpa only [Y,pairOrbitRow_transform,transform,signValue,if_true,one_mul,Equiv.apply_symm_apply,
    averageOffDiagonal_transform,show e 0=i from image,index] using h

end HlawkaSchatten.MiddlePrimal
end

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal

theorem solution {p κ : ℝ} {P : PairSignMatrix}
    (lo : (289/100:ℝ)≤p) (hi : p≤29/10)
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000:ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (hκ : κ≤cyclicConstant p) (state : GlobalPairFailure p (cyclicConstant p) κ P)
    (chart : PositiveOrdered p 1 3 (2/3) (pairOrbitRow P) (positive310Order true)) :
    RelativeCyclicBox 1 (361/500 : ℝ) (110213/100000 : ℝ) (41/50 : ℝ) (59/50 : ℝ) (pairOrbitRow P) := positive289_cyclic_box lo hi ordinary hκ state chart

#print axioms solution
