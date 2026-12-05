-- Prove2me | solution 1 for Hlawka290.bridge_positive_noncyclic_box_00
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-05T02:39:45.138672+00:00
-- url     : https://prove2.me/submissions/53067424-dde5-4487-8a57-2ef5ced266fd

import Definitions.hex_21.hex_c7.Def_Hlawka300BridgePositiveNoncyclicReplayCommon00
import Theorems.hex_47.hex_d0.Thm_Hlawka290_bridge_positive_noncyclic_shared_00_group0
import Theorems.hex_92.hex_c3.Thm_Hlawka290_bridge_positive_noncyclic_shared_00_group1
import Theorems.hex_d1.hex_cc.Thm_Hlawka290_bridge_positive_noncyclic_shared_00_group2
import Theorems.hex_87.hex_3c.Thm_Hlawka290_bridge_positive_noncyclic_inputs_00
import Theorems.hex_57.hex_43.Thm_Hlawka290_bridge_positive_noncyclic_box_00_row0
import Theorems.hex_a3.hex_97.Thm_Hlawka290_bridge_positive_noncyclic_box_00_row1
import Theorems.hex_2f.hex_19.Thm_Hlawka290_bridge_positive_noncyclic_box_00_row2

section
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

theorem relative310Box_rescale {m ell u v w : ℝ} {Y : Matrix3} (hm : 0<m)
    (bounds : RelativeCyclicBox m (m*ell) (m*u) (m*v) (m*w) Y) :
    RelativeCyclicBox 1 ell u v w Y := by
  intro i j
  have h := bounds i j
  by_cases hij : i=j
  · simp only [if_pos hij,one_mul] at h ⊢
    exact ⟨le_of_mul_le_mul_left (by nlinarith only [h.1]) hm,
      le_of_mul_le_mul_left (by nlinarith only [h.2]) hm⟩
  · simp only [if_neg hij,one_mul] at h ⊢
    exact ⟨le_of_mul_le_mul_left (by nlinarith only [h.1]) hm,
      le_of_mul_le_mul_left (by nlinarith only [h.2]) hm⟩

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

theorem signed310TailRanges {p k A d : ℝ} {ρ : ℚ} {X : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    (chart : OrderedChart p k A d X o s)
    (middle : ∀ i,signedPair X s i (o i 1)≤(ρ:ℝ)*signedPair X s i (o i 0)) :
    (tailRatioRanges ρ).Contains X o s := by
  intro i
  have H := chart.ordered i
  simpa only [tailRatioRanges,Rat.cast_zero,zero_mul] using
    And.intro (H.1.trans H.2.1) (And.intro (middle i) (And.intro H.1 (H.2.1.trans (middle i))))

end HlawkaSchatten.MiddlePrimal
end

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal
open HlawkaSchatten.Threshold

private abbrev orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![1,0,2],![2,0,1]]
private abbrev signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![true,true,true],![true,true,true]]

private theorem sharedConfinement {p K κ : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ))
    (ordered : OrderedChart p (((27331/25000:ℚ):ℚ):ℝ) (((2525301/1000000:ℚ):ℚ):ℝ)
      (((693361/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(1950237500000000000000/2200816614276976057291:ℚ), (27331/29662:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(6250/7459:ℚ), (12500/14831:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (region : (tailRatioRanges (1:ℚ)).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]]) : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]] := by
  rcases (tailRatioRanges (1:ℚ)).covers_bisection region 0 false with region | region
  · rcases ((tailRatioRanges (1:ℚ)).bisect 0 false false).covers_bisection region 1 true with region | region
    · rcases (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).covers_bisection region 2 true with region | region
      · rcases ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).covers_bisection region 1 false with region | region
        · rcases (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).covers_bisection region 2 false with region | region
          · rcases ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).covers_bisection region 0 true with region | region
            · rcases (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).covers_bisection region 1 true with region | region
              · rcases ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).covers_bisection region 0 true with region | region
                · rcases (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).covers_bisection region 2 true with region | region
                  · rcases ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).covers_bisection region 0 false with region | region
                    · rcases (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).covers_bisection region 1 false with region | region
                      · rcases ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).covers_bisection region 2 false with region | region
                        · exact region
                        · exact False.elim (Hlawka290.bridge_positive_noncyclic_shared_00_group2 P hL hU ordered floor context hα hβ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr region)))))))))))
                      · exact False.elim (Hlawka290.bridge_positive_noncyclic_shared_00_group2 P hL hU ordered floor context hα hβ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl region)))))))))))
                    · exact False.elim (Hlawka290.bridge_positive_noncyclic_shared_00_group2 P hL hU ordered floor context hα hβ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl region))))))))))
                  · exact False.elim (Hlawka290.bridge_positive_noncyclic_shared_00_group2 P hL hU ordered floor context hα hβ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl region)))))))))
                · exact False.elim (Hlawka290.bridge_positive_noncyclic_shared_00_group2 P hL hU ordered floor context hα hβ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl region))))))))
              · exact False.elim (Hlawka290.bridge_positive_noncyclic_shared_00_group2 P hL hU ordered floor context hα hβ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl region)))))))
            · exact False.elim (Hlawka290.bridge_positive_noncyclic_shared_00_group2 P hL hU ordered floor context hα hβ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl region))))))
          · exact False.elim (Hlawka290.bridge_positive_noncyclic_shared_00_group2 P hL hU ordered floor context hα hβ (Or.inr (Or.inr (Or.inr (Or.inl region)))))
        · exact False.elim (Hlawka290.bridge_positive_noncyclic_shared_00_group2 P hL hU ordered floor context hα hβ (Or.inr (Or.inr (Or.inl region))))
      · exact False.elim (Hlawka290.bridge_positive_noncyclic_shared_00_group2 P hL hU ordered floor context hα hβ (Or.inr (Or.inl region)))
    · exact False.elim (Hlawka290.bridge_positive_noncyclic_shared_00_group2 P hL hU ordered floor context hα hβ (Or.inl region))
  · rcases ((tailRatioRanges (1:ℚ)).bisect 0 false true).covers_bisection region 1 false with region | region
    · exact False.elim (Hlawka290.bridge_positive_noncyclic_shared_00_group0 P hL hU ordered floor context hα hβ (Or.inl region))
    · rcases (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).covers_bisection region 1 true with region | region
      · rcases ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).covers_bisection region 2 false with region | region
        · exact False.elim (Hlawka290.bridge_positive_noncyclic_shared_00_group0 P hL hU ordered floor context hα hβ (Or.inr (Or.inl region)))
        · rcases (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).covers_bisection region 0 true with region | region
          · exact False.elim (Hlawka290.bridge_positive_noncyclic_shared_00_group0 P hL hU ordered floor context hα hβ (Or.inr (Or.inr region)))
          · rcases ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).covers_bisection region 2 true with region | region
            · exact False.elim (Hlawka290.bridge_positive_noncyclic_shared_00_group1 P hL hU ordered floor context hα hβ (Or.inl region))
            · exact False.elim (Hlawka290.bridge_positive_noncyclic_shared_00_group1 P hL hU ordered floor context hα hβ (Or.inr (Or.inl region)))
      · exact False.elim (Hlawka290.bridge_positive_noncyclic_shared_00_group1 P hL hU ordered floor context hα hβ (Or.inr (Or.inr region)))

theorem solution {p κ : ℝ} {P : PairSignMatrix}
    (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ) → ℝ) 1)
    (hκ : κ≤cyclicConstant p) (failure : GlobalPairFailure p (cyclicConstant p) κ P)
    (positive : PositiveOrdered p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (positive310Order false)) : RelativeCyclicBox 1 (6827/10000 : ℝ) (104073/100000 : ℝ) (41/50 : ℝ) (59/50 : ℝ) (pairOrbitRow P) := by
  have ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) orders signs := by
    have hs : (fun (_ _ : Fin 3) ↦ true) = signs := by
      funext i j
      fin_cases i <;> fin_cases j <;> rfl
    have ho : positive310Order false=orders := by decide +kernel
    rw [←hs,←ho]
    exact positive.1
  obtain ⟨fixed,floor,context,α,β⟩ := Hlawka290.bridge_positive_noncyclic_inputs_00 hL hU ordinary hκ failure ordered
  have start := signed310TailRanges (ρ:=1) fixed (fun i =>
    by simpa only [Rat.cast_one,one_mul] using (fixed.ordered i).2.2)
  have rational : OrderedChart p ((27331/25000:ℚ):ℝ) ((2525301/1000000:ℚ):ℝ) ((693361/1000000:ℚ):ℝ) (pairOrbitRow P) orders signs := by
    simpa only [Rat.cast_div,Rat.cast_ofNat] using fixed
  have confined := sharedConfinement P hL hU rational floor context α β start
  obtain ⟨bdiag0_min, bdiag0_max, boff01_min, boff01_max, boff02_min, boff02_max⟩ :=
    Hlawka290.bridge_positive_noncyclic_box_00_row0 P hL hU rational floor context α β confined
  obtain ⟨boff10_min, boff10_max, bdiag1_min, bdiag1_max, boff12_min, boff12_max⟩ :=
    Hlawka290.bridge_positive_noncyclic_box_00_row1 P hL hU rational floor context α β confined
  obtain ⟨boff20_min, boff20_max, boff21_min, boff21_max, bdiag2_min, bdiag2_max⟩ :=
    Hlawka290.bridge_positive_noncyclic_box_00_row2 P hL hU rational floor context α β confined
  have raw : RelativeCyclicBox (41/50 : ℝ) (279907/500000 : ℝ) (4266993/5000000 : ℝ) (1681/2500 : ℝ) (2419/2500 : ℝ) (pairOrbitRow P) := by
    intro i j
    fin_cases i <;> fin_cases j
    · rw [if_pos (by decide +kernel)]
      change -(4266993/5000000 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤(41/50 : ℝ)*(pairOrbitRow P) 0 0 ∧ (41/50 : ℝ)*(pairOrbitRow P) 0 0≤-(279907/500000 : ℝ)*averageOffDiagonal (pairOrbitRow P)
      exact ⟨by linarith only [bdiag0_min], by linarith only [bdiag0_max]⟩
    · rw [if_neg (by decide +kernel)]
      change (1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤(41/50 : ℝ)*(pairOrbitRow P) 0 1 ∧ (41/50 : ℝ)*(pairOrbitRow P) 0 1≤(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)
      exact ⟨by linarith only [boff01_min], by linarith only [boff01_max]⟩
    · rw [if_neg (by decide +kernel)]
      change (1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤(41/50 : ℝ)*(pairOrbitRow P) 0 2 ∧ (41/50 : ℝ)*(pairOrbitRow P) 0 2≤(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)
      exact ⟨by linarith only [boff02_min], by linarith only [boff02_max]⟩
    · rw [if_neg (by decide +kernel)]
      change (1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤(41/50 : ℝ)*(pairOrbitRow P) 1 0 ∧ (41/50 : ℝ)*(pairOrbitRow P) 1 0≤(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)
      exact ⟨by linarith only [boff10_min], by linarith only [boff10_max]⟩
    · rw [if_pos (by decide +kernel)]
      change -(4266993/5000000 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤(41/50 : ℝ)*(pairOrbitRow P) 1 1 ∧ (41/50 : ℝ)*(pairOrbitRow P) 1 1≤-(279907/500000 : ℝ)*averageOffDiagonal (pairOrbitRow P)
      exact ⟨by linarith only [bdiag1_min], by linarith only [bdiag1_max]⟩
    · rw [if_neg (by decide +kernel)]
      change (1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤(41/50 : ℝ)*(pairOrbitRow P) 1 2 ∧ (41/50 : ℝ)*(pairOrbitRow P) 1 2≤(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)
      exact ⟨by linarith only [boff12_min], by linarith only [boff12_max]⟩
    · rw [if_neg (by decide +kernel)]
      change (1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤(41/50 : ℝ)*(pairOrbitRow P) 2 0 ∧ (41/50 : ℝ)*(pairOrbitRow P) 2 0≤(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)
      exact ⟨by linarith only [boff20_min], by linarith only [boff20_max]⟩
    · rw [if_neg (by decide +kernel)]
      change (1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤(41/50 : ℝ)*(pairOrbitRow P) 2 1 ∧ (41/50 : ℝ)*(pairOrbitRow P) 2 1≤(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)
      exact ⟨by linarith only [boff21_min], by linarith only [boff21_max]⟩
    · rw [if_pos (by decide +kernel)]
      change -(4266993/5000000 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤(41/50 : ℝ)*(pairOrbitRow P) 2 2 ∧ (41/50 : ℝ)*(pairOrbitRow P) 2 2≤-(279907/500000 : ℝ)*averageOffDiagonal (pairOrbitRow P)
      exact ⟨by linarith only [bdiag2_min], by linarith only [bdiag2_max]⟩
  have r0 : (41/50 : ℝ)*(6827/10000 : ℝ)=(279907/500000 : ℝ) := by norm_num
  have r1 : (41/50 : ℝ)*(104073/100000 : ℝ)=(4266993/5000000 : ℝ) := by norm_num
  have r2 : (41/50 : ℝ)*(41/50 : ℝ)=(1681/2500 : ℝ) := by norm_num
  have r3 : (41/50 : ℝ)*(59/50 : ℝ)=(2419/2500 : ℝ) := by norm_num
  apply relative310Box_rescale (m:=(41/50 : ℝ)) (by norm_num)
  simpa only [r0,r1,r2,r3] using raw

#print axioms solution
