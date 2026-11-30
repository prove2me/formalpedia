-- Prove2me | solution 1 for Auto.aux_increaseDataKernel_memKernelSequence
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:28:07.178059+00:00
-- url     : https://prove2.me/submissions/70a4522c-ced3-4023-ac6e-9b444fb05609

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Theorems.hex_a7.hex_26.Thm_Auto_aux_gammaGaussian_memW0
public import Theorems.hex_64.hex_b1.Thm_Auto_aux_memW0_abs
public import Theorems.hex_77.hex_d2.Thm_Auto_aux_memW0_tensorSquare
public import Theorems.hex_2e.hex_55.Thm_Auto_fintype_plane_product_memW0
public import Theorems.hex_95.hex_4b.Thm_Auto_nKernelWellDefinedness
public import Theorems.hex_6d.hex_59.Thm_Auto_sigmaMultiplier_memW0


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1)
    (i : Fin γ.k) (ι : MultiplierIndex γ) :
    MemKernelSequence (γ.k + 1) (aux_increaseDataKernel γ hkn i ι) := by
  intro j
  let A : Fin (γ.k + 1) → RealPlane → ℝ :=
    Fin.lastCases (tensorSquare (sigmaMultiplier γ ι i j)) (fun q =>
      if q < i then gammaGaussian γ q j else if i < q then
        gammaGaussian γ q (j - 1) else fun v => |nMultiplier γ hkn ι i j v|)
  have hA (q : Fin (γ.k + 1)) : MemW0 (A q) := by
    refine Fin.lastCases ?_ (fun r => ?_) q
    · simpa [A] using aux_memW0_tensorSquare (sigmaMultiplier γ ι i j)
        (sigmaMultiplier_memW0 γ ι i j)
    · by_cases hlt : r < i
      · simpa [A, hlt] using aux_gammaGaussian_memW0 γ r j
      by_cases hgt : i < r
      · simpa [A, hlt, hgt] using aux_gammaGaussian_memW0 γ r (j - 1)
      · have hri : r = i := by omega
        subst r
        simpa [A, hlt, hgt] using
          aux_memW0_abs (nKernelWellDefinedness γ hkn ι i j)
  have hprod : MemW0 (fun y : RealVector (γ.k + 1) × RealVector (γ.k + 1) =>
      ∏ q, A q (y.1 q, y.2 q)) :=
    fintype_plane_product_memW0 (γ.k + 1) A hA
  convert hprod using 1
  funext y
  rw [Fin.prod_univ_castSucc]
  have hfactor (a b c : Fin γ.k → ℝ) :
      (∏ q, if q < i then a q else if i < q then b q else c q) =
        (∏ q ∈ Finset.univ.filter (fun q => q < i), a q) * c i *
          ∏ q ∈ Finset.univ.filter (fun q => i < q), b q := by
    rw [Finset.prod_filter, Finset.prod_filter]
    have hc : c i = ∏ q : Fin γ.k, if q = i then c q else 1 := by simp
    rw [hc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro q hq
    by_cases hqi : q < i
    · have hiq : ¬ i < q := not_lt_of_ge hqi.le
      simp [hqi, hiq, ne_of_lt hqi]
    by_cases hiq : i < q
    · simp [hqi, hiq, ne_of_gt hiq]
    have hq : q = i := by omega
    simp [hq]
  unfold aux_increaseDataKernel
  simp only [A, Fin.lastCases_castSucc, Fin.lastCases_last]
  simp only [ite_apply]
  let a : Fin γ.k → ℝ := fun q =>
    gammaGaussian γ q j (y.1 q.castSucc, y.2 q.castSucc)
  let b : Fin γ.k → ℝ := fun q =>
    gammaGaussian γ q (j - 1) (y.1 q.castSucc, y.2 q.castSucc)
  let c : Fin γ.k → ℝ := fun q =>
    |nMultiplier γ hkn ι i j (y.1 q.castSucc, y.2 q.castSucc)|
  change ((∏ q ∈ Finset.univ.filter (fun q => q < i), a q) * c i *
      ∏ q ∈ Finset.univ.filter (fun q => i < q), b q) *
      tensorSquare (sigmaMultiplier γ ι i j) (y.1 (Fin.last γ.k), y.2 (Fin.last γ.k)) =
    (∏ q, if q < i then a q else if i < q then b q else c q) *
      tensorSquare (sigmaMultiplier γ ι i j) (y.1 (Fin.last γ.k), y.2 (Fin.last γ.k))
  rw [← hfactor a b c]
end Auto
