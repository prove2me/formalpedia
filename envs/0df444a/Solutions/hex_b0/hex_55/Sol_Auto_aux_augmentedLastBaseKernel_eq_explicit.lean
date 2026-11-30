-- Prove2me | solution 1 for Auto.aux_augmentedLastBaseKernel_eq_explicit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:28:22.389321+00:00
-- url     : https://prove2.me/submissions/6f481803-dda8-44ff-b7a4-fa111aa417ac

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section
namespace Auto
theorem _root_.solution
    {n : ℕ} (γ : GeometricParameters n) {hkn : γ.k ≤ n - 1}
    (i : Fin γ.k) (ι : MultiplierIndex γ) {C : ℝ}
    (w : aux_GaussianDominationWitness γ hkn i ι C)
    (b : ℕ) (m : Fin 2 → ℕ) (j : ℤ) :
    aux_augmentedLastBaseKernel γ i ι w b m j =
      fun x =>
        (∏ q ∈ Finset.univ.filter (fun q => q < i),
          gammaGaussian γ q j (x.1 q, x.2 q)) *
        aux_dominatingGaussianTerm (w.scales b m) (w.orientation b) j (x.1 i, x.2 i) *
        ∏ q ∈ Finset.univ.filter (fun q => i < q),
          gammaGaussian γ q (j - 1) (x.1 q, x.2 q) := by
  funext x
  have hfactor (a d e : Fin γ.k → ℝ) :
      (∏ q, if q < i then a q else if q = i then d q else e q) =
        (∏ q ∈ Finset.univ.filter (fun q => q < i), a q) * d i *
          ∏ q ∈ Finset.univ.filter (fun q => i < q), e q := by
    rw [Finset.prod_filter, Finset.prod_filter]
    have hd : d i = ∏ q : Fin γ.k, if q = i then d q else 1 := by simp
    rw [hd, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro q _
    by_cases hqi : q < i
    · have hiq : ¬ i < q := not_lt_of_ge hqi.le
      simp [hqi, hiq, ne_of_lt hqi]
    by_cases hiq : i < q
    · simp [hqi, hiq, ne_of_gt hiq]
    have hq : q = i := by omega
    simp [hq]
  unfold aux_augmentedLastBaseKernel
  apply hfactor
end Auto
