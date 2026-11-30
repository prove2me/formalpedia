-- Prove2me | solution 1 for Auto.rescaling
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:40:34.734141+00:00
-- url     : https://prove2.me/submissions/fcbc7303-b41b-457c-8669-6fea14f5472a

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Theorems.hex_76.hex_23.Thm_Auto_aux_twistedAverageAtScale_oneRescaled

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (phi : ℝ → ℝ) (_hphi : Integrable phi)
    (f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (r : ℝ) (J : ℕ) (lambda : ℝ) (hlambda : 0 < lambda) :
    aux_twistedVariation (aux_oneRescaled lambda phi) f 2 r J =
      aux_twistedVariation phi f 2 r J := by
  unfold aux_twistedVariation
  apply le_antisymm
  · refine iSup_le fun t ↦ ?_
    let t' := aux_scaleMul lambda hlambda t
    have hEq :
        (∑ j : Fin J,
          (eLpNorm
            (fun x ↦ twistedAverageAtScale (t.1 j.succ) (aux_oneRescaled lambda phi) f x -
              twistedAverageAtScale (t.1 j.castSucc) (aux_oneRescaled lambda phi) f x)
            2 volume) ^ r) ^ r⁻¹ =
          (∑ j : Fin J,
            (eLpNorm
              (fun x ↦ twistedAverageAtScale (t'.1 j.succ) phi f x -
                twistedAverageAtScale (t'.1 j.castSucc) phi f x) 2 volume) ^ r) ^ r⁻¹ := by
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      congr 2
      funext x
      rw [aux_twistedAverageAtScale_oneRescaled phi f (t.1 j.succ) lambda
        (t.1 j.succ).2 hlambda,
        aux_twistedAverageAtScale_oneRescaled phi f (t.1 j.castSucc) lambda
          (t.1 j.castSucc).2 hlambda]
      simp only [t', aux_scaleMul]
      ring_nf
    rw [hEq]
    exact le_iSup (fun u : {u : Fin (J + 1) → Set.Ioi (0 : ℝ) // StrictMono u} ↦
      (∑ j : Fin J,
        (eLpNorm
          (fun x ↦ twistedAverageAtScale (u.1 j.succ) phi f x -
            twistedAverageAtScale (u.1 j.castSucc) phi f x) 2 volume) ^ r) ^ r⁻¹) t'
  · refine iSup_le fun t ↦ ?_
    let t' := aux_scaleMul lambda⁻¹ (inv_pos.mpr hlambda) t
    have hEq :
        (∑ j : Fin J,
          (eLpNorm
            (fun x ↦ twistedAverageAtScale (t.1 j.succ) phi f x -
              twistedAverageAtScale (t.1 j.castSucc) phi f x)
            2 volume) ^ r) ^ r⁻¹ =
          (∑ j : Fin J,
            (eLpNorm
              (fun x ↦ twistedAverageAtScale (t'.1 j.succ) (aux_oneRescaled lambda phi) f x -
                twistedAverageAtScale (t'.1 j.castSucc) (aux_oneRescaled lambda phi) f x)
              2 volume) ^ r) ^ r⁻¹ := by
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      congr 2
      funext x
      rw [aux_twistedAverageAtScale_oneRescaled phi f (t'.1 j.succ) lambda
        (t'.1 j.succ).2 hlambda,
        aux_twistedAverageAtScale_oneRescaled phi f (t'.1 j.castSucc) lambda
          (t'.1 j.castSucc).2 hlambda]
      simp only [t', aux_scaleMul]
      field_simp [hlambda.ne']
    rw [hEq]
    exact le_iSup (fun u : {u : Fin (J + 1) → Set.Ioi (0 : ℝ) // StrictMono u} ↦
      (∑ j : Fin J,
        (eLpNorm
          (fun x ↦ twistedAverageAtScale (u.1 j.succ) (aux_oneRescaled lambda phi) f x -
            twistedAverageAtScale (u.1 j.castSucc) (aux_oneRescaled lambda phi) f x)
          2 volume) ^ r) ^ r⁻¹) t'
end Auto
