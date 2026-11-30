-- Prove2me | solution 1 for Auto.aux_aToLambda.rawTwistedSquareIntegrand_integral_eq_prismForm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:05:48.956267+00:00
-- url     : https://prove2.me/submissions/f780970b-ebd3-4adb-849a-70a8c5edda07

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Theorems.hex_2c.hex_6a.Thm_Auto_aux_aToLambda_oneTensorSquare_memW0
public import Theorems.hex_0f.hex_b8.Thm_Auto_aux_aToLambda_mToK_oneTensorSquare_eq
public import Theorems.hex_9f.hex_8f.Thm_Auto_aux_aToLambda_globalChange_integral_comp
public import Theorems.hex_14.hex_f9.Thm_Auto_aux_aToLambda_rankOneRawIntegrand_eq_global
public import Theorems.hex_14.hex_88.Thm_Auto_aux_aToLambda_rawTwistedSquareIntegrand_integrable
public import Theorems.hex_d6.hex_3e.Thm_Auto_aux_integrable_prismIntegrand
public import Theorems.hex_40.hex_00.Thm_Auto_aux_measurePreserving_baseReorderOne
public import Theorems.hex_3f.hex_61.Thm_Auto_aux_prism_one_integrand_eq_rankOneRaw
public import Theorems.hex_cc.hex_0c.Thm_Auto_mToK_memW0


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
open Auto.aux_aToLambda
variable {n : ℕ}
namespace Auto.aux_aToLambda
theorem _root_.solution {d : ℕ}
    (phi : SchwartzMap ℝ ℝ)
    (f : Fin (d + 1) → SchwartzMap (EuclideanSpace ℝ (Fin (d + 1))) ℝ) :
    (∫ q, rawTwistedSquareIntegrand phi f q) =
      prismForm (d + 1) 1 (by omega) (by omega)
        (fun y => phi (y.1 0) * phi (y.2 0))
        (fun i x => transformedFunctions f i x) := by
  let F : Fin (d + 1) → SchwartzMap (RealVector (d + 1)) ℝ :=
    transformedFunctions f
  let M : MKernel 1 := fun y => phi (y.1 0) * phi (y.2 0)
  let K : KKernel 1 := mToK 1 (by omega) M
  have hM : Auto.MemW0 M := by
    simpa [M] using oneTensorSquare_memW0 phi
  have hKmem : Auto.MemW0 K := by
    simpa [K] using mToK_memW0 (d + 1) 1 (by omega) (by omega) M hM
  have hK : ∀ u : RealVector 1 × ℝ,
      K u = phi (u.1 0 + u.2) * phi u.2 := by
    intro u
    simpa [K, M] using mToK_oneTensorSquare_eq phi u
  let H : (RealVector 1 × RealVector 1) × RealVector (d + 1) → ℝ :=
    fun p => K (p.1.2 - p.1.1, coordinateSum p.1.1 + coordinateSum p.2) *
      ∏ h : Fin 1 → Fin 2, ∏ i : Fin (d + 1),
        F (prismIndex (n := d + 1) (k := 1) (by omega) (by omega) i)
          (prismPoint (n := d + 1) (k := 1) (by omega) (by omega) p.1 p.2 h i)
  have hH : Integrable H := by
    simpa [H] using aux_integrable_prismIntegrand (d + 1) 1 (by omega) (by omega)
      K hKmem F
  have hpoint (p : (RealVector 1 × RealVector 1) × RealVector (d + 1)) :
      H p = rawTwistedSquareIntegrand phi f
        (globalChange d (aux_baseReorderOne (d + 1) p)) := by
    have hraw := aux_prism_one_integrand_eq_rankOneRaw (d + 1) (by omega) 1 phi F K
      (by intro u; simpa using hK u) p
    have hraw' : H p = aux_rankOneRawIntegrand (d + 1) (by omega) 1 phi F p := by
      dsimp [H]
      convert hraw using 1; simp
    rw [hraw']
    simpa [F] using rankOneRawIntegrand_eq_global phi f p
  have hI : Integrable (rawTwistedSquareIntegrand phi f) :=
    rawTwistedSquareIntegrand_integrable phi f
  have hcalc : (∫ q, rawTwistedSquareIntegrand phi f q) =
      prismBrascampLiebForm (d + 1) 1 (by omega) (by omega) K
        (fun i x => F i x) := by
    change (∫ q, rawTwistedSquareIntegrand phi f q) =
      ∫ y : RealVector 1 × RealVector 1, ∫ x : RealVector (d + 1), H (y, x)
    calc
      (∫ q, rawTwistedSquareIntegrand phi f q) =
          ∫ q, rawTwistedSquareIntegrand phi f (globalChange d q) :=
        (globalChange_integral_comp d (rawTwistedSquareIntegrand phi f) hI).symm
      _ = ∫ p, rawTwistedSquareIntegrand phi f
          (globalChange d (aux_baseReorderOne (d + 1) p)) :=
        ((aux_measurePreserving_baseReorderOne (d + 1)).integral_comp'
          (fun q => rawTwistedSquareIntegrand phi f (globalChange d q))).symm
      _ = ∫ p, H p := by
        apply integral_congr_ae
        filter_upwards [] with p
        exact (hpoint p).symm
      _ = ∫ y : RealVector 1 × RealVector 1, ∫ x : RealVector (d + 1), H (y, x) := by
        simpa only [Measure.volume_eq_prod] using (integral_prod H hH)
  simpa [prismForm, F, M, K] using hcalc
end Auto.aux_aToLambda
