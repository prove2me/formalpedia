-- Prove2me | solution 1 for Auto.aux_normASum_normASumLeSum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:22:07.743812+00:00
-- url     : https://prove2.me/submissions/b91d6f72-2f61-42df-879e-213a92c9bc49

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Theorems.hex_13.hex_e4.Thm_Auto_aux_normASum_kernel_memW0
public import Theorems.hex_d4.hex_2f.Thm_Auto_aux_normASum_twistedAverage_add_of_memLp
public import Theorems.hex_e9.hex_9a.Thm_Auto_aux_normASum_twistedAverage_memLp
public import Theorems.hex_ef.hex_85.Thm_Auto_aux_normASum_twistedAverage_tendsto_L2

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) (phi : ℝ → ℝ)
    (phiJ : ℕ → ℝ → ℝ)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ)
    (hphi : MemLp phi 2 volume) (hphiJ : ∀ j, MemLp (phiJ j) 2 volume)
    (hconv : Tendsto (fun N ↦ eLpNorm
      (phi - ∑ j ∈ Finset.range N, phiJ j) 2 volume) atTop (nhds 0)) :
    eLpNorm (twistedAverage phi (fun i x ↦ f i x)) 2 volume ≤
      ∑' j, eLpNorm (twistedAverage (phiJ j) (fun i x ↦ f i x)) 2 volume := by
  classical
  let K : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) → ℝ := fun uv =>
    ∏ i, f i (uv.1 + (uv.2 0) • WithLp.toLp 2 (Pi.single i (1 : ℝ)))
  have hK0 : MemW0 K := by
    simpa [K] using aux_normASum_kernel_memW0 hn f
  have hsumMem (N : ℕ) : MemLp (∑ j ∈ Finset.range N, phiJ j) 2 volume := by
    exact memLp_finsetSum' (Finset.range N) (fun j _ ↦ hphiJ j)
  have hresMem (N : ℕ) : MemLp
      (phi - ∑ j ∈ Finset.range N, phiJ j) 2 volume :=
    hphi.sub (hsumMem N)
  have hsumA (N : ℕ) :
      twistedAverage (∑ j ∈ Finset.range N, phiJ j) (fun i x ↦ f i x) =
        ∑ j ∈ Finset.range N, twistedAverage (phiJ j) (fun i x ↦ f i x) := by
    induction N with
    | zero =>
        simp only [Finset.range_zero, Finset.sum_empty]
        funext x
        simp [aux_twistedAverage]
    | succ N ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        calc
          twistedAverage ((∑ j ∈ Finset.range N, phiJ j) + phiJ N)
              (fun i x ↦ f i x) =
              twistedAverage (∑ j ∈ Finset.range N, phiJ j) (fun i x ↦ f i x) +
                twistedAverage (phiJ N) (fun i x ↦ f i x) :=
            aux_normASum_twistedAverage_add_of_memLp f K hK0
              (∑ j ∈ Finset.range N, phiJ j) (phiJ N) (hsumMem N) (hphiJ N)
              (by intro x s; simp [K])
          _ = _ := by rw [ih]
  have hconvA : Tendsto (fun N ↦ eLpNorm
      (twistedAverage (phi - ∑ j ∈ Finset.range N, phiJ j)
        (fun i x ↦ f i x)) 2 volume) atTop (nhds 0) :=
    aux_normASum_twistedAverage_tendsto_L2 hn f
      (fun N ↦ phi - ∑ j ∈ Finset.range N, phiJ j) hresMem hconv
  have hbound (N : ℕ) :
      eLpNorm (twistedAverage phi (fun i x ↦ f i x)) 2 volume ≤
        (∑ j ∈ Finset.range N,
          eLpNorm (twistedAverage (phiJ j) (fun i x ↦ f i x)) 2 volume) +
          eLpNorm (twistedAverage (phi - ∑ j ∈ Finset.range N, phiJ j)
            (fun i x ↦ f i x)) 2 volume := by
    have hdecomp : phi = (∑ j ∈ Finset.range N, phiJ j) +
        (phi - ∑ j ∈ Finset.range N, phiJ j) := by
      funext x
      simp
    have hrewrite := congrArg (fun q =>
      twistedAverage q (fun i x ↦ f i x)) hdecomp
    rw [hrewrite, aux_normASum_twistedAverage_add_of_memLp f K hK0
      (∑ j ∈ Finset.range N, phiJ j)
      (phi - ∑ j ∈ Finset.range N, phiJ j) (hsumMem N) (hresMem N)
      (by intro x s; simp [K]), hsumA]
    calc
      eLpNorm ((∑ j ∈ Finset.range N, twistedAverage (phiJ j) (fun i x ↦ f i x)) +
          twistedAverage (phi - ∑ j ∈ Finset.range N, phiJ j)
            (fun i x ↦ f i x)) 2 volume ≤
          eLpNorm (∑ j ∈ Finset.range N,
            twistedAverage (phiJ j) (fun i x ↦ f i x)) 2 volume +
            eLpNorm (twistedAverage (phi - ∑ j ∈ Finset.range N, phiJ j)
              (fun i x ↦ f i x)) 2 volume := by
            have hsumOutMeas : AEStronglyMeasurable
                (∑ j ∈ Finset.range N,
                  twistedAverage (phiJ j) (fun i x ↦ f i x)) volume := by
              exact (memLp_finsetSum' (Finset.range N)
                (fun j _ ↦
                  aux_normASum_twistedAverage_memLp hn f _ (hphiJ j))).aestronglyMeasurable
            exact eLpNorm_add_le hsumOutMeas
              (aux_normASum_twistedAverage_memLp hn f _ (hresMem N)).aestronglyMeasurable
              (by norm_num)
      _ ≤ (∑ j ∈ Finset.range N,
            eLpNorm (twistedAverage (phiJ j) (fun i x ↦ f i x)) 2 volume) +
            eLpNorm (twistedAverage (phi - ∑ j ∈ Finset.range N, phiJ j)
              (fun i x ↦ f i x)) 2 volume := by
            gcongr
            exact eLpNorm_sum_le (s := Finset.range N)
              (f := fun j ↦ twistedAverage (phiJ j) (fun i x ↦ f i x))
              (fun j _ ↦
                (aux_normASum_twistedAverage_memLp hn f _ (hphiJ j)).aestronglyMeasurable)
              (by norm_num)
  let S : ℝ≥0∞ := ∑' j,
    eLpNorm (twistedAverage (phiJ j) (fun i x ↦ f i x)) 2 volume
  have hfinal (N : ℕ) : eLpNorm (twistedAverage phi (fun i x ↦ f i x)) 2 volume ≤
      S + eLpNorm (twistedAverage (phi - ∑ j ∈ Finset.range N, phiJ j)
        (fun i x ↦ f i x)) 2 volume := by
    calc
      eLpNorm (twistedAverage phi (fun i x ↦ f i x)) 2 volume ≤
          (∑ j ∈ Finset.range N,
            eLpNorm (twistedAverage (phiJ j) (fun i x ↦ f i x)) 2 volume) +
            eLpNorm (twistedAverage (phi - ∑ j ∈ Finset.range N, phiJ j)
              (fun i x ↦ f i x)) 2 volume := hbound N
      _ ≤ S + eLpNorm (twistedAverage (phi - ∑ j ∈ Finset.range N, phiJ j)
            (fun i x ↦ f i x)) 2 volume := by
          gcongr
          exact ENNReal.sum_le_tsum (Finset.range N)
  have hlim : Tendsto (fun N ↦ S + eLpNorm
      (twistedAverage (phi - ∑ j ∈ Finset.range N, phiJ j)
        (fun i x ↦ f i x)) 2 volume) atTop (nhds S) := by
    simpa using (tendsto_const_nhds.add hconvA)
  change eLpNorm (twistedAverage phi (fun i x ↦ f i x)) 2 volume ≤ S
  exact ge_of_tendsto' hlim hfinal
end Auto
