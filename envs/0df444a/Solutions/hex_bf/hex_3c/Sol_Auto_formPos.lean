-- Prove2me | solution 1 for Auto.formPos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:03:32.905153+00:00
-- url     : https://prove2.me/submissions/568ac9d1-8d6e-4348-917c-c4f019e330a6

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Theorems.hex_4e.hex_19.Thm_Auto_aux_formPosFiber_bounded
public import Theorems.hex_cc.hex_b7.Thm_Auto_aux_formPosShearEquiv_measurePreserving
public import Theorems.hex_a6.hex_44.Thm_Auto_aux_formPosRaw_eq_target
public import Theorems.hex_23.hex_37.Thm_Auto_aux_formPosTarget_piUnique
public import Theorems.hex_d6.hex_3e.Thm_Auto_aux_integrable_prismIntegrand
public import Theorems.hex_40.hex_00.Thm_Auto_aux_measurePreserving_baseReorderOne
public import Theorems.hex_cc.hex_0c.Thm_Auto_mToK_memW0


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 1 ≤ n) (Psi : MKernel 1) (hPsi : MemW0 Psi)
    (hquad : ∀ g : ℝ → ℝ,
      Auto.aux_bounded g →
      0 ≤ ∫ u : RealVector 1 × RealVector 1, g (u.1 0) * g (u.2 0) * Psi u)
    (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    0 ≤ prismForm n 1 (by omega) hn Psi (fun i x ↦ F i x) := by
  cases n with
  | zero => omega
  | succ d =>
    have hhn : hn = (by omega : 1 ≤ d + 1) := Subsingleton.elim _ _
    cases hhn
    let K : KKernel 1 := mToK 1 (by omega) Psi
    have hK : MemW0 K := by
      dsimp [K]
      exact mToK_memW0 (d + 1) 1 (by omega) (by omega) Psi hPsi
    let H : ((RealVector 1 × RealVector 1) × RealVector (d + 1)) → ℝ :=
      aux_formPosRaw d Psi F
    have hH : Integrable H := by
      dsimp [H]
      change Integrable (fun p :
          (RealVector 1 × RealVector 1) × RealVector (d + 1) =>
        K (p.1.2 - p.1.1, Auto.coordinateSum p.1.1 +
          Auto.coordinateSum p.2) *
        ∏ h : Fin 1 → Fin 2, ∏ i : Fin (d + 1),
          F (prismIndex (n := d + 1) (k := 1) (by omega) (by omega) i)
            (prismPoint (n := d + 1) (k := 1) (by omega) (by omega) p.1 p.2 h i))
      simpa [K] using
        aux_integrable_prismIntegrand (d + 1) 1 (by omega) (by omega) K hK F
    let Q : RealVector (d + 1) × (ℝ × ℝ) → ℝ := aux_formPosTarget d Psi F
    let e := aux_baseReorderOne (d + 1)
    let s := aux_formPosShearEquiv d
    let T := e.trans s
    have hT : MeasurePreserving T volume volume := by
      change MeasurePreserving ((aux_formPosShear d) ∘ aux_baseReorderOne (d + 1)) volume volume
      exact (aux_formPosShearEquiv_measurePreserving d).comp
        (aux_measurePreserving_baseReorderOne (d + 1))
    have hpoint (p : (RealVector 1 × RealVector 1) × RealVector (d + 1)) :
        H p = Q (T p) := by
      change aux_formPosRaw d Psi F p =
        aux_formPosTarget d Psi F (aux_formPosShear d (aux_baseReorderOne (d + 1) p))
      exact aux_formPosRaw_eq_target d Psi F p
    have hHcomp : Integrable (Q ∘ T) := by
      refine hH.congr ?_
      filter_upwards [] with p
      exact hpoint p
    have hQ : Integrable Q := by
      have hTinv : MeasurePreserving T.symm volume volume := hT.symm T
      have h := hTinv.integrable_comp_of_integrable hHcomp
      refine h.congr ?_
      filter_upwards [] with q
      change Q (T (T.symm q)) = Q q
      simp
    let e1 : RealVector 1 ≃ᵐ ℝ := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)
    let E : (RealVector 1 × RealVector 1) ≃ᵐ (ℝ × ℝ) := e1.prodCongr e1
    have he1 : MeasurePreserving e1 volume volume := by
      simpa [e1] using volume_preserving_piUnique (fun _ : Fin 1 => ℝ)
    have hE : MeasurePreserving E volume volume := by
      change MeasurePreserving (Prod.map e1 e1) volume volume
      simpa only [Measure.volume_eq_prod] using he1.prod he1
    have hQpi (x : RealVector (d + 1)) (u : RealVector 1 × RealVector 1) :
        Q (x, E u) =
          Psi u * aux_formPosFiber d F x (u.1 0) * aux_formPosFiber d F x (u.2 0) := by
      change aux_formPosTarget d Psi F
        (x, ((MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)).prodCongr
          (MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)) u)) = _
      exact aux_formPosTarget_piUnique d Psi F x u
    have hinner (x : RealVector (d + 1)) :
        0 ≤ ∫ y : ℝ × ℝ, Q (x, y) := by
      calc
        0 ≤ ∫ u : RealVector 1 × RealVector 1,
            aux_formPosFiber d F x (u.1 0) * aux_formPosFiber d F x (u.2 0) * Psi u :=
          hquad (aux_formPosFiber d F x) (aux_formPosFiber_bounded d F x)
        _ = ∫ u : RealVector 1 × RealVector 1, Q (x, E u) := by
          apply integral_congr_ae
          filter_upwards [] with u
          rw [hQpi x u]
          ring
        _ = ∫ y : ℝ × ℝ, Q (x, y) := hE.integral_comp' (fun y : ℝ × ℝ => Q (x, y))
    have hQprod : Integrable Q
        ((volume : Measure (RealVector (d + 1))).prod volume) := by
      simpa only [Measure.volume_eq_prod] using hQ
    have hnonneg : 0 ≤ ∫ q : RealVector (d + 1) × (ℝ × ℝ), Q q := by
      calc
        0 ≤ ∫ x : RealVector (d + 1), ∫ y : ℝ × ℝ, Q (x, y) :=
          integral_nonneg fun x => hinner x
        _ = ∫ q : RealVector (d + 1) × (ℝ × ℝ), Q q := by
          simpa only [Measure.volume_eq_prod] using (integral_prod Q hQprod).symm
    change 0 ≤ ∫ y : RealVector 1 × RealVector 1,
      ∫ x : RealVector (d + 1), H (y, x)
    calc
      (∫ y : RealVector 1 × RealVector 1,
        ∫ x : RealVector (d + 1), H (y, x)) =
          ∫ p : (RealVector 1 × RealVector 1) × RealVector (d + 1), H p := by
            simpa only [Measure.volume_eq_prod] using (integral_prod H hH).symm
      _ = ∫ p : (RealVector 1 × RealVector 1) × RealVector (d + 1), Q (T p) := by
            apply integral_congr_ae
            filter_upwards [] with p
            exact hpoint p
      _ = ∫ q : RealVector (d + 1) × (ℝ × ℝ), Q q := hT.integral_comp' Q
      _ ≥ 0 := hnonneg
end Auto
