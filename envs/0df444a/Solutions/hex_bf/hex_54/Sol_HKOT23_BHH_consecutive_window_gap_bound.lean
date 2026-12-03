-- Prove2me | solution 1 for HKOT23.BHH.consecutive_window_gap_bound
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:00:46.432643+00:00
-- url     : https://prove2.me/submissions/c745f823-a425-42f1-82e5-3a112ecf403f

import Definitions.hex_43.hex_85.Def_HKOT23Verified_HKOT23NachtergaeleDifferences
import Definitions.hex_00.hex_a4.Def_HKOT23Verified_HKOT23NachtergaeleWindows
import Mathlib
import Theorems.hex_61.hex_39.Thm_HKOT23_BHH_backwardWindow_overlap
import Theorems.hex_6f.hex_f9.Thm_HKOT23_BHH_bounded_window_sum
import Theorems.hex_d7.hex_19.Thm_HKOT23_BHH_groundSpaceDifference_decomposition
import Theorems.hex_c1.hex_0f.Thm_HKOT23_BHH_groundSpaceDifference_mul_zero
import Theorems.hex_97.hex_36.Thm_HKOT23_BHH_martingale_local_bound
import Theorems.hex_c0.hex_ef.Thm_HKOT23_BHH_martingale_localization_of_commutation
import Theorems.hex_54.hex_df.Thm_HKOT23_BHH_martingale_scalar_bound
section
set_option autoImplicit false

namespace HKOT23.BHH

theorem inner_orthogonal_sum {I E : Type*} [DecidableEq I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (z : I → E) (horth : ∀ i j,i ≠ j → inner ℂ (z i) (z j)=0)
    (s : Finset I) (i : I) (hi : i ∈ s) :
    inner ℂ (∑ j ∈ s,z j) (z i)=inner ℂ (z i) (z i) := by
  rw [sum_inner]
  exact Finset.sum_eq_single i (fun j _ hji => horth j i hji)
    (fun h => (h hi).elim)

theorem orthogonal_sum_norm_sq {I E : Type*} [DecidableEq I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (z : I → E) (horth : ∀ i j,i ≠ j → inner ℂ (z i) (z j)=0)
    (s : Finset I) :
    ‖∑ j ∈ s,z j‖^2=∑ j ∈ s,‖z j‖^2 := by
  have hn := norm_sq_eq_re_inner (𝕜 := ℂ) (∑ j ∈ s,z j)
  change ‖∑ j ∈ s,z j‖^2=(inner ℂ (∑ j ∈ s,z j) (∑ j ∈ s,z j)).re at hn
  rw [hn,inner_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [inner_orthogonal_sum z horth s j hj]
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) (z j)).symm



/-- Finite-dimensional martingale core of Nachtergaele Theorem 3(i).
For x decomposed into orthogonal martingale differences, localized
projector mixing eps and window multiplicity L give this energy bound.
Application to BHH16 still requires proving the listed localization and
mixing hypotheses for its actual ground-space projections. -/
theorem martingale_projection_energy_bound {I E : Type*} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (z : I → E) (x : E) (hx : x=∑ j,z j)
    (horth : ∀ i j,i ≠ j → inner ℂ (z i) (z j)=0)
    (Q : I → E →L[ℂ] E) (hQ : ∀ i,IsSelfAdjoint (Q i))
    (window : I → Finset I) (eps L : ℝ) (heps : 0 ≤ eps) (hL : 0 ≤ L)
    (hsmall : eps*Real.sqrt L ≤ 1)
    (hmix : ∀ i,‖Q i (z i)‖ ≤ eps*‖z i‖)
    (hloc : ∀ i,inner ℂ x (Q i (z i))=
      inner ℂ (∑ j ∈ window i,z j) (Q i (z i)))
    (hcount : ∀ j,((Finset.univ.filter (fun i => j ∈ window i)).card:ℝ) ≤ L) :
    (1-eps*Real.sqrt L)^2*‖x‖^2 ≤ ∑ i,‖(1-Q i) x‖^2 := by
  have hnorm : ‖x‖^2=∑ i,‖z i‖^2 := by
    rw [hx]
    exact orthogonal_sum_norm_sq z horth Finset.univ
  rw [hnorm]
  apply martingale_scalar_bound (fun i => ‖z i‖) (fun i => ‖(1-Q i) x‖)
    (fun i => ‖∑ j ∈ window i,z j‖) eps L heps hL hsmall
    (martingale_local_bound z x hx horth Q hQ window eps hmix hloc)
  simp_rw [orthogonal_sum_norm_sq z horth]
  exact bounded_window_sum window (fun j => ‖z j‖^2) (fun _ => sq_nonneg _) L hcount

end HKOT23.BHH

end
section
set_option autoImplicit false

namespace HKOT23.BHH



/-- Nachtergaele's finite martingale criterion with all operator
hypotheses explicit. It derives localization from commutation rather
than assuming the summed inner-product identity. -/
theorem nested_groundSpace_martingale_bound {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (G : ℕ → E →L[ℂ] E) (hG : ∀ n,IsSelfAdjoint (G n)) (hzero : G 0=1)
    (hnest : ∀ i j,i ≤ j → G i*G j=G j ∧ G j*G i=G j)
    (N : ℕ) (x : E) (hx : G N x=0)
    (Q : Fin N → E →L[ℂ] E) (hQ : ∀ i,IsSelfAdjoint (Q i))
    (window : Fin N → Finset (Fin N)) (hself : ∀ i,i ∈ window i)
    (eps L : ℝ) (heps : 0 ≤ eps) (hL : 0 ≤ L)
    (hsmall : eps*Real.sqrt L ≤ 1)
    (hmix : ∀ i,‖Q i (groundSpaceDifference G i x)‖ ≤
      eps*‖groundSpaceDifference G i x‖)
    (hcomm : ∀ i j,j ∉ window i → groundSpaceDifference G j*Q i=
      Q i*groundSpaceDifference G j)
    (hcount : ∀ j,((Finset.univ.filter (fun i => j ∈ window i)).card:ℝ) ≤ L) :
    (1-eps*Real.sqrt L)^2*‖x‖^2 ≤ ∑ i,‖(1-Q i) x‖^2 := by
  classical
  obtain ⟨hsum,horth,_⟩ := groundSpaceDifference_decomposition G hG hzero hnest N x hx
  apply martingale_projection_energy_bound
    (fun i : Fin N => groundSpaceDifference G i x) x hsum horth Q hQ window
    eps L heps hL hsmall hmix
  · exact martingale_localization_of_commutation (fun i : Fin N => groundSpaceDifference G i)
      (fun i => (hG i).sub (hG (i+1)))
      (fun i j hij => groundSpaceDifference_mul_zero G hnest i j (fun h => hij (Fin.ext h)))
      x hsum Q window hself hcomm
  · exact hcount

end HKOT23.BHH

end
section
set_option autoImplicit false

namespace HKOT23.BHH



theorem backwardWindow_self (N width : ℕ) (hw : 0 < width) (i : Fin N) :
    i ∈ backwardWindow N width i := by
  simp [backwardWindow,hw]



/-- Consecutive windows instantiate the multiplicity in Nachtergaele's
criterion. All local mixing and commutation hypotheses remain explicit. -/
theorem consecutive_window_martingale_bound {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (G : ℕ → E →L[ℂ] E) (hG : ∀ n,IsSelfAdjoint (G n)) (hzero : G 0=1)
    (hnest : ∀ i j,i ≤ j → G i*G j=G j ∧ G j*G i=G j)
    (N width : ℕ) (hw : 0 < width) (x : E) (hx : G N x=0)
    (Q : Fin N → E →L[ℂ] E) (hQ : ∀ i,IsSelfAdjoint (Q i))
    (eps : ℝ) (heps : 0 ≤ eps) (hsmall : eps*Real.sqrt width ≤ 1)
    (hmix : ∀ i,‖Q i (groundSpaceDifference G i x)‖ ≤
      eps*‖groundSpaceDifference G i x‖)
    (hcomm : ∀ i j,j ∉ backwardWindow N width i → groundSpaceDifference G j*Q i=
      Q i*groundSpaceDifference G j) :
    (1-eps*Real.sqrt width)^2*‖x‖^2 ≤ ∑ i,‖(1-Q i) x‖^2 := by
  apply nested_groundSpace_martingale_bound G hG hzero hnest N x hx Q hQ
    (backwardWindow N width) (backwardWindow_self N width hw) eps width heps
    (by positivity) hsmall hmix hcomm
  intro j
  exact_mod_cast backwardWindow_overlap N width j

end HKOT23.BHH

end
set_option autoImplicit false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (G : ℕ → E →L[ℂ] E) (hG : ∀ n,IsSelfAdjoint (G n)) (hzero : G 0=1)
    (hnest : ∀ i j,i ≤ j → G i*G j=G j ∧ G j*G i=G j)
    (N width : ℕ) (hw : 0 < width) (x : E) (hx : G N x=0)
    (Q : Fin N → E →L[ℂ] E) (hQ : ∀ i,IsSelfAdjoint (Q i))
    (eps gamma overlap energy : ℝ) (heps : 0 ≤ eps) (hgamma : 0 ≤ gamma)
    (hoverlap : 0 < overlap) (hsmall : eps*Real.sqrt width ≤ 1)
    (hmix : ∀ i,‖Q i (HKOT23.BHH.groundSpaceDifference G i x)‖ ≤
      eps*‖HKOT23.BHH.groundSpaceDifference G i x‖)
    (hcomm : ∀ i j,j ∉ HKOT23.BHH.backwardWindow N width i → HKOT23.BHH.groundSpaceDifference G j*Q i=
      Q i*HKOT23.BHH.groundSpaceDifference G j)
    (localEnergy : Fin N → ℝ)
    (hlocalEnergy : ∀ i,gamma*‖(1-Q i) x‖^2 ≤ localEnergy i)
    (henergy : (∑ i,localEnergy i) ≤ overlap*energy) :
    gamma/overlap*(1-eps*Real.sqrt width)^2*‖x‖^2 ≤ energy := by
  have hm := HKOT23.BHH.consecutive_window_martingale_bound G hG hzero hnest N width hw
    x hx Q hQ eps heps hsmall hmix hcomm
  have hbound : gamma*((1-eps*Real.sqrt width)^2*‖x‖^2) ≤ overlap*energy := by
    calc
      _ ≤ gamma*(∑ i,‖(1-Q i) x‖^2) := mul_le_mul_of_nonneg_left hm hgamma
      _ = ∑ i,gamma*‖(1-Q i) x‖^2 := Finset.mul_sum _ _ _
      _ ≤ ∑ i,localEnergy i := Finset.sum_le_sum (fun i _ => hlocalEnergy i)
      _ ≤ overlap*energy := henergy
  calc
    _ = (gamma*((1-eps*Real.sqrt width)^2*‖x‖^2))/overlap := by ring
    _ ≤ energy := (div_le_iff₀ hoverlap).mpr (by simpa only [mul_comm energy overlap] using hbound)
