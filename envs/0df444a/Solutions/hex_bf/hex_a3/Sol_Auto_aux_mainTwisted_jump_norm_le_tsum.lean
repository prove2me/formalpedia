-- Prove2me | solution 1 for Auto.aux_mainTwisted_jump_norm_le_tsum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:54:58.35325+00:00
-- url     : https://prove2.me/submissions/a64fc4e5-808b-40cd-860b-143d10a29409

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_54.hex_cd.Thm_Auto_aux_mainTwisted_oneRescaled_memLp
public import Theorems.hex_9f.hex_ef.Thm_Auto_aux_mainTwisted_scaleDiff_tendsto_zero_L2
public import Theorems.hex_bf.hex_84.Thm_Auto_aux_twistedAverage_sub_of_memLp
public import Theorems.hex_e6.hex_8b.Thm_Auto_normASumLeSum


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
open Filter Finset Topology
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ)
    (phi : ℝ → ℝ) (phiJ : ℕ → ℝ → ℝ)
    (hphi : MemLp phi 2 volume) (hphiJ : ∀ q, MemLp (phiJ q) 2 volume)
    (hconv : Tendsto (fun N ↦ eLpNorm
      (phi - ∑ q ∈ Finset.range N, phiJ q) 2 volume) atTop (nhds 0))
    {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    eLpNorm
      (fun x ↦ twistedAverageAtScale s phi (fun i y ↦ f i y) x -
        twistedAverageAtScale r phi (fun i y ↦ f i y) x)
      2 volume ≤
      ∑' q, eLpNorm
        (fun x ↦ twistedAverageAtScale s (phiJ q) (fun i y ↦ f i y) x -
          twistedAverageAtScale r (phiJ q) (fun i y ↦ f i y) x)
        2 volume := by
  let g : ℕ → ℝ → ℝ := fun N ↦ phi - ∑ q ∈ Finset.range N, phiJ q
  have hgmem (N : ℕ) : MemLp (g N) 2 volume := by
    dsimp [g]
    convert hphi.sub (memLp_finsetSum (Finset.range N) (fun q _ ↦ hphiJ q)) using 1
    ext x
    simp only [Pi.sub_apply, Finset.sum_apply]
  have hgconv : Tendsto (fun N ↦ eLpNorm (g N) 2 volume) atTop (nhds 0) := by
    simpa only [g] using hconv
  let delta : (ℝ → ℝ) → ℝ → ℝ := fun u ↦
    aux_oneRescaled s u - aux_oneRescaled r u
  have hdmem : MemLp (delta phi) 2 volume := by
    exact (aux_mainTwisted_oneRescaled_memLp hphi hs).sub
      (aux_mainTwisted_oneRescaled_memLp hphi hr)
  have hdmemJ (q : ℕ) : MemLp (delta (phiJ q)) 2 volume := by
    exact (aux_mainTwisted_oneRescaled_memLp (hphiJ q) hs).sub
      (aux_mainTwisted_oneRescaled_memLp (hphiJ q) hr)
  have hdelta (N : ℕ) :
      delta phi - ∑ q ∈ Finset.range N, delta (phiJ q) =
        aux_oneRescaled s (g N) - aux_oneRescaled r (g N) := by
    funext x
    simp only [delta, g, Pi.sub_apply, Finset.sum_apply, aux_oneRescaled]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have hdconv : Tendsto (fun N ↦ eLpNorm
      (delta phi - ∑ q ∈ Finset.range N, delta (phiJ q)) 2 volume)
      atTop (nhds 0) := by
    rw [show (fun N ↦ eLpNorm
      (delta phi - ∑ q ∈ Finset.range N, delta (phiJ q)) 2 volume) =
      fun N ↦ eLpNorm (aux_oneRescaled s (g N) - aux_oneRescaled r (g N)) 2 volume by
        funext N
        rw [hdelta]]
    exact aux_mainTwisted_scaleDiff_tendsto_zero_L2 hgmem hgconv hs hr
  have hsum := normASumLeSum hn (delta phi) (fun q ↦ delta (phiJ q)) f
    hdmem hdmemJ hdconv
  change eLpNorm
      (twistedAverage (aux_oneRescaled s phi) (fun i y ↦ f i y) -
        twistedAverage (aux_oneRescaled r phi) (fun i y ↦ f i y))
      2 volume ≤ _
  rw [← aux_twistedAverage_sub_of_memLp hn f
    (aux_oneRescaled s phi) (aux_oneRescaled r phi)
    (aux_mainTwisted_oneRescaled_memLp hphi hs) (aux_mainTwisted_oneRescaled_memLp hphi hr)]
  calc
    eLpNorm (twistedAverage (delta phi) (fun i y ↦ f i y)) 2 volume ≤
        ∑' q, eLpNorm (twistedAverage (delta (phiJ q))
          (fun i y ↦ f i y)) 2 volume := hsum
    _ = ∑' q, eLpNorm
        (fun x ↦ twistedAverageAtScale s (phiJ q) (fun i y ↦ f i y) x -
          twistedAverageAtScale r (phiJ q) (fun i y ↦ f i y) x)
        2 volume := by
      apply tsum_congr
      intro q
      change eLpNorm
          (twistedAverage (aux_oneRescaled s (phiJ q) - aux_oneRescaled r (phiJ q))
            (fun i y ↦ f i y)) 2 volume =
          eLpNorm
            (twistedAverage (aux_oneRescaled s (phiJ q)) (fun i y ↦ f i y) -
              twistedAverage (aux_oneRescaled r (phiJ q)) (fun i y ↦ f i y))
            2 volume
      rw [aux_twistedAverage_sub_of_memLp hn f
        (aux_oneRescaled s (phiJ q)) (aux_oneRescaled r (phiJ q))
        (aux_mainTwisted_oneRescaled_memLp (hphiJ q) hs)
        (aux_mainTwisted_oneRescaled_memLp (hphiJ q) hr)]
end Auto
