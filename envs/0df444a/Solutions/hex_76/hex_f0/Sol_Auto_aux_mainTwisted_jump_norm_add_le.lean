-- Prove2me | solution 1 for Auto.aux_mainTwisted_jump_norm_add_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:53:26.574635+00:00
-- url     : https://prove2.me/submissions/f72e53e4-a036-424f-af80-73c4fdf78c71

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
public import Theorems.hex_3d.hex_e3.Thm_Auto_aux_twistedAverage_add_of_memLp
public import Theorems.hex_03.hex_3c.Thm_Auto_aux_twistedAverage_memLp


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
open Filter Finset Topology
namespace Auto
theorem _root_.solution {n J : ℕ} (hn : 2 ≤ n)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ)
    (t : aux_scaleChain J) (j : Fin J) (u v : ℝ → ℝ)
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    eLpNorm
      (fun x ↦ twistedAverageAtScale (t.1 j.succ) (u + v) (fun i y ↦ f i y) x -
        twistedAverageAtScale (t.1 j.castSucc) (u + v) (fun i y ↦ f i y) x)
      2 volume ≤
      eLpNorm
        (fun x ↦ twistedAverageAtScale (t.1 j.succ) u (fun i y ↦ f i y) x -
          twistedAverageAtScale (t.1 j.castSucc) u (fun i y ↦ f i y) x)
        2 volume +
      eLpNorm
        (fun x ↦ twistedAverageAtScale (t.1 j.succ) v (fun i y ↦ f i y) x -
          twistedAverageAtScale (t.1 j.castSucc) v (fun i y ↦ f i y) x)
        2 volume := by
  let s : ℝ := t.1 j.succ
  let r : ℝ := t.1 j.castSucc
  have hs : 0 < s := t.2.2 _
  have hr : 0 < r := t.2.2 _
  have hus : MemLp (aux_oneRescaled s u) 2 volume :=
    aux_mainTwisted_oneRescaled_memLp hu hs
  have hvs : MemLp (aux_oneRescaled s v) 2 volume :=
    aux_mainTwisted_oneRescaled_memLp hv hs
  have hur : MemLp (aux_oneRescaled r u) 2 volume :=
    aux_mainTwisted_oneRescaled_memLp hu hr
  have hvr : MemLp (aux_oneRescaled r v) 2 volume :=
    aux_mainTwisted_oneRescaled_memLp hv hr
  have hscale_add (a : ℝ) :
      aux_oneRescaled a (u + v) = aux_oneRescaled a u + aux_oneRescaled a v := by
    funext x
    simp only [aux_oneRescaled, Pi.add_apply]
    ring
  have hsumS : twistedAverage (aux_oneRescaled s (u + v)) (fun i y ↦ f i y) =
      twistedAverage (aux_oneRescaled s u) (fun i y ↦ f i y) +
        twistedAverage (aux_oneRescaled s v) (fun i y ↦ f i y) := by
    rw [hscale_add]
    exact aux_twistedAverage_add_of_memLp hn f
      (aux_oneRescaled s u) (aux_oneRescaled s v) hus hvs
  have hsumR : twistedAverage (aux_oneRescaled r (u + v)) (fun i y ↦ f i y) =
      twistedAverage (aux_oneRescaled r u) (fun i y ↦ f i y) +
        twistedAverage (aux_oneRescaled r v) (fun i y ↦ f i y) := by
    rw [hscale_add]
    exact aux_twistedAverage_add_of_memLp hn f
      (aux_oneRescaled r u) (aux_oneRescaled r v) hur hvr
  change eLpNorm
      (twistedAverage (aux_oneRescaled s (u + v)) (fun i y ↦ f i y) -
        twistedAverage (aux_oneRescaled r (u + v)) (fun i y ↦ f i y))
      2 volume ≤
      eLpNorm
        (twistedAverage (aux_oneRescaled s u) (fun i y ↦ f i y) -
          twistedAverage (aux_oneRescaled r u) (fun i y ↦ f i y))
        2 volume +
      eLpNorm
        (twistedAverage (aux_oneRescaled s v) (fun i y ↦ f i y) -
          twistedAverage (aux_oneRescaled r v) (fun i y ↦ f i y))
        2 volume
  rw [hsumS, hsumR]
  have hmeasU : AEStronglyMeasurable
      (twistedAverage (aux_oneRescaled s u) (fun i y ↦ f i y) -
        twistedAverage (aux_oneRescaled r u) (fun i y ↦ f i y)) volume :=
    ((aux_twistedAverage_memLp hn f (aux_oneRescaled s u) hus).sub
      (aux_twistedAverage_memLp hn f (aux_oneRescaled r u) hur)).aestronglyMeasurable
  have hmeasV : AEStronglyMeasurable
      (twistedAverage (aux_oneRescaled s v) (fun i y ↦ f i y) -
        twistedAverage (aux_oneRescaled r v) (fun i y ↦ f i y)) volume :=
    ((aux_twistedAverage_memLp hn f (aux_oneRescaled s v) hvs).sub
      (aux_twistedAverage_memLp hn f (aux_oneRescaled r v) hvr)).aestronglyMeasurable
  calc
    eLpNorm
        ((twistedAverage (aux_oneRescaled s u) (fun i y ↦ f i y) +
            twistedAverage (aux_oneRescaled s v) (fun i y ↦ f i y)) -
          (twistedAverage (aux_oneRescaled r u) (fun i y ↦ f i y) +
            twistedAverage (aux_oneRescaled r v) (fun i y ↦ f i y)))
        2 volume =
        eLpNorm
          ((twistedAverage (aux_oneRescaled s u) (fun i y ↦ f i y) -
              twistedAverage (aux_oneRescaled r u) (fun i y ↦ f i y)) +
            (twistedAverage (aux_oneRescaled s v) (fun i y ↦ f i y) -
              twistedAverage (aux_oneRescaled r v) (fun i y ↦ f i y)))
          2 volume := by
            congr 1
            funext x
            simp only [Pi.add_apply, Pi.sub_apply]
            ring
    _ ≤ _ := eLpNorm_add_le hmeasU hmeasV (by norm_num : (1 : ℝ≥0∞) ≤ 2)
end Auto
