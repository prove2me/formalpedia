-- Prove2me | solution 1 for HlawkaSchatten.SchattenSharpness.commuting_pair_sum_cyclic_bound_four
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-18T00:25:41.758752+00:00
-- url     : https://prove2.me/submissions/929bd783-e5f3-4a5e-97c8-46074dfee275

import Theorems.hex_7a.hex_ce.Thm_HlawkaSchatten_SchattenSharpness_spectral_coupling_four
import Theorems.hex_5b.hex_15.Thm_HlawkaSchatten_SchattenSharpness_schatten_column_support
import Theorems.hex_7f.hex_e6.Thm_HlawkaSchatten_DiagonalConstruction_campaign_cutoff2
import Definitions.hex_75.hex_e3.Def_HlawkaSchatten_SchattenNorm
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1600000

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open scoped RealInnerProductSpace

private theorem common_onb {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (X Y : H →ₗ[ℝ] H) (hX : X.IsSymmetric) (hY : Y.IsSymmetric) (hXY : Commute X Y) :
    ∃ (u : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H)
      (x y : Fin (Module.finrank ℝ H) → ℝ),
      (∀ i, X (u i) = x i • u i) ∧ (∀ i, Y (u i) = y i • u i) := by
  classical
  have o := hX.orthogonalFamily_eigenspace_inf_eigenspace hY
  let V : ℝ × ℝ → Submodule ℝ H := fun i => Module.End.eigenspace X i.2 ⊓ Module.End.eigenspace Y i.1
  let I := {i : ℝ × ℝ // V i ≠ ⊥}
  let e : I → Module.End.Eigenvalues Y × Module.End.Eigenvalues X := fun i =>
    (⟨i.1.1,fun a => i.2 (by simp [V,a])⟩, ⟨i.1.2, fun a => i.2 (by simp [V,a])⟩)
  have : Fintype I := Fintype.ofInjective e (by
    intro i j eq
    exact Subtype.ext (Prod.ext
       (congrArg (fun k => k.1.1) eq) (congrArg (fun k => k.2.1) eq)))
  have ov : OrthogonalFamily ℝ (fun i : I => V i.1) (fun i => (V i.1).subtypeₗᵢ) := by
    intro i j ne
    exact o (show i.1 ≠ j.1 from fun eq => ne (Subtype.ext eq))
  have d : DirectSum.IsInternal (fun i : I => V i.1) := by
    rw [ov.isInternal_iff, iSup_ne_bot_subtype]
    exact o.isInternal_iff.mp (hX.directSum_isInternal_of_commute hY hXY)
  let b := d.subordinateOrthonormalBasis rfl ov
  let a := fun i => d.subordinateOrthonormalBasisIndex rfl i ov
  have m (i) := d.subordinateOrthonormalBasis_subordinate rfl i ov
  exact ⟨b, (fun i => (a i).1.2), (fun i => (a i).1.1),
    fun i => Module.End.mem_eigenspace_iff.mp (m i).1,
    fun i => Module.End.mem_eigenspace_iff.mp (m i).2⟩


private theorem pair_nonnegative (p : ℝ) (hp : 2 ≤ p) : 0 ≤ cyclicConstant p := by
  have hp0 : p ≠ 0 := by linarith
  have h1 : HasHlawkaConstant (lpNorm p : (Fin 1 → ℂ) → ℝ) (cyclicConstant p) :=
    (campaign_cutoff2 p hp).1 1
  have hw := h1 (fun _ => 1) (fun _ => -1) (fun _ => 0)
  unfold tripleGap pairGapSum pairGap lpNorm at hw
  simp [Real.zero_rpow hp0, Real.zero_rpow (inv_ne_zero hp0)] at hw
  linarith

private theorem weighted_diagonal {I : Type*} [Fintype I] (p : ℝ) (hp : 2 ≤ p)
    (w : I → I → ℝ) (hw : ∀ i j, 0 ≤ w i j) (x y z : I → ℝ) :
    let N := fun (f : I → I → ℝ) => (∑ i, ∑ j, w i j * |f i j| ^ p) ^ (1/p)
    let a := N (fun i _ => x i)
    let b := N (fun i _ => y i)
    let c := N (fun _ j => z j)
    a+b+c-N (fun i j => x i+y i+z j) ≤
       cyclicConstant p * ((a+b-N (fun i _ => x i+y i)) +
         (a+c-N (fun i j => x i+z j)) + (b+c-N (fun i j => y i+z j))) := by
  classical
  intro N a b c
  let d := Fintype.card (I × I)
  let e : Fin d ≃ I × I := (Fintype.equivFin _).symm
  let T (f : I → I → ℝ) (k : Fin d) : ℂ :=
    ↑((w (e k).1 (e k).2) ^ p⁻¹ * f (e k).1 (e k).2)
  have add (f g : I → I → ℝ) : T f + T g = T (fun i j => f i j + g i j) := by
    ext k
    simp [T,mul_add]
  have norm_eq (f : I → I → ℝ) : lpNorm p (T f) = N f := by
    unfold lpNorm N
    congr 1
    calc
      _ = ∑ ij : I × I, ‖(↑((w ij.1 ij.2)^p⁻¹ * f ij.1 ij.2) : ℂ)‖ ^ p :=
          e.sum_comp (fun ij : I × I => ‖(↑((w ij.1 ij.2)^p⁻¹ * f ij.1 ij.2) : ℂ)‖ ^ p)
      _ = _ := by
        rw [Fintype.sum_prod_type]
        simp only [Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg (hw _ _) _),
          Real.mul_rpow (Real.rpow_nonneg (hw _ _) _) (abs_nonneg _),
          Real.rpow_inv_rpow (hw _ _) (show p ≠ 0 by linarith)]
  have h : HasHlawkaConstant (lpNorm p : (Fin d → ℂ) → ℝ) (cyclicConstant p) :=
    (campaign_cutoff2 p hp).1 d
  have ans := h (T (fun i _ => x i)) (T (fun i _ => y i)) (T (fun _ j => z j))
  unfold tripleGap pairGapSum pairGap at ans
  simp only [add,norm_eq] at ans
  exact ans


open HlawkaSchatten.SchattenSharpness

private theorem spectral_norm_p (p : ℝ) (hp : 4 ≤ p) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (A : H →ₗ[ℝ] H) (u : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H)
    (x : Fin (Module.finrank ℝ H) → ℝ) (ha : ∀ i, A (u i) = x i • u i) :
    schattenPNorm p A = (∑ i, |x i| ^ p) ^ (1/p) := by
  refine le_antisymm ?_ ?_
  · have up := spectral_coupling_four p hp H A 0 u u x (fun _ => 0) ha (by simp)
    simp only [add_zero,← Finset.sum_mul,u.sum_sq_inner_left,u.norm_eq_one,one_pow,one_mul] at up
    exact up
  · simpa only [ha,norm_smul,Real.norm_eq_abs,u.norm_eq_one,mul_one] using
      (schatten_column_support p (by linarith) H).1 u A

theorem solution
    (p : ℝ) (hp : 4 ≤ p) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (X Y Z : H →ₗ[ℝ] H) (hX : X.IsSymmetric) (hY : Y.IsSymmetric) (hZ : Z.IsSymmetric)
    (hXY : Commute X Y) (hPZ : Commute (X+Y) Z) :
    tripleGap (schattenPNorm p : (H →ₗ[ℝ] H) → ℝ) X Y Z ≤
      cyclicConstant p * pairGapSum (schattenPNorm p : (H →ₗ[ℝ] H) → ℝ) X Y Z := by
  classical
  have hp2 : 2 ≤ p := by linarith
  have hP := hX.add hY
  obtain ⟨u,x,y,hu,hv⟩ := common_onb X Y hX hY hXY
  obtain ⟨v,s,z,hs,hz⟩ := common_onb (X+Y) Z hP hZ hPZ
  let I := Fin (Module.finrank ℝ H)
  let w : I → I → ℝ := fun i j => ⟪u i,v j⟫ ^ 2
  let N : (I → I → ℝ) → ℝ :=
    fun f => (∑ i, ∑ j, w i j * |f i j| ^ p) ^ (1/p)
  have rows (i) : ∑ j, w i j = 1 := by simp [w,I, v.sum_sq_inner_left]
  have cols (j) : ∑ i, w i j = 1 := by simp [w,I, u.sum_sq_inner_right]
  have row_norm (a : I → ℝ) :
      N (fun i _ => a i) = (∑ i, |a i| ^ p) ^ (1/p) := by
    unfold N
    simp_rw [← Finset.sum_mul, rows, one_mul]
  have col_norm (a : I → ℝ) :
      N (fun _ j => a j) = (∑ j, |a j| ^ p) ^ (1/p) := by
    unfold N
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, cols, one_mul]
  have huP (i : I) : (X+Y) (u i) = (x i+y i) • u i := by
    rw [LinearMap.add_apply,hu,hv,add_smul]
  have hvT (j : I) : (X+Y+Z) (v j) = (s j+z j) • v j := by
    rw [LinearMap.add_apply,hs,hz,add_smul]
  have compatibility (i j : I) : w i j * |x i + y i + z j| ^ p = w i j * |s j + z j| ^ p := by
    by_cases h : ⟪u i,v j⟫ = 0
    · simp [w,I,h]
    have pair := hP (u i) (v j)
    rw [huP,hs,real_inner_smul_left,real_inner_smul_right] at pair
    rw [mul_right_cancel₀ h pair]
  have ax : N (fun i _ => x i) = schattenPNorm p X :=
    (row_norm x).trans (spectral_norm_p p hp H X u x hu).symm
  have ay : N (fun i _ => y i) = schattenPNorm p Y :=
    (row_norm y).trans (spectral_norm_p p hp H Y u y hv).symm
  have az : N (fun _ j => z j) = schattenPNorm p Z :=
    (col_norm z).trans (spectral_norm_p p hp H Z v z hz).symm
  have ap : N (fun i _ => x i+y i) = schattenPNorm p (X+Y) :=
    (row_norm (fun i => x i+y i)).trans
       (spectral_norm_p p hp H (X+Y) u (fun i => x i+y i) huP).symm
  have atot : N (fun i j => x i+y i+z j) = schattenPNorm p (X+Y+Z) := by
    apply Eq.trans _ ((col_norm (fun j => s j + z j)).trans
       (spectral_norm_p p hp H (X+Y+Z) v (fun j => s j+z j) hvT).symm)
    unfold N
    simp_rw [compatibility]
  have bx : schattenPNorm p (X+Z) ≤ N (fun i j => x i+z j) :=
    spectral_coupling_four p hp H X Z u v x z hu hz
  have byz : schattenPNorm p (Y+Z) ≤ N (fun i j => y i+z j) :=
    spectral_coupling_four p hp H Y Z u v y z hv hz
  have basic :
      N (fun i _ => x i) + N (fun i _ => y i) + N (fun _ j => z j) -
        N (fun i j => x i+y i+z j) ≤ cyclicConstant p *
        ((N (fun i _ => x i)+N (fun i _ => y i)-N (fun i _ => x i+y i)) +
        (N (fun i _ => x i)+N (fun _ j => z j)-N (fun i j => x i+z j)) +
        (N (fun i _ => y i)+N (fun _ j => z j)-N (fun i j => y i+z j))) :=
      weighted_diagonal p hp2 w (fun i j => sq_nonneg _) x y z
  rw [ax,ay,az,ap,atot] at basic
  unfold tripleGap pairGapSum pairGap
  exact basic.trans (mul_le_mul_of_nonneg_left (by linarith only [bx,byz]) (pair_nonnegative p hp2))


