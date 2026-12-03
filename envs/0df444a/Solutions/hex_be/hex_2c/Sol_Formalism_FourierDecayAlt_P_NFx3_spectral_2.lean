-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.NFx3.spectral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:06:00.687685+00:00
-- url     : https://prove2.me/submissions/7d1e4c09-3752-4fd1-a7e3-6bfe05a38693

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Definitions.hex_d6.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterpolationInverseMatrixSumIdentity
import Theorems.hex_1d.hex_c4.Thm_Formalism_FourierDecayAlt_P_NFx3_exists_sep
import Theorems.hex_6f.hex_dc.Thm_Formalism_FourierDecayAlt_P_NFx3_aeval_commute
import Theorems.hex_73.hex_43.Thm_Formalism_FourierDecayAlt_P_NFx3_ll_fsum
import Theorems.hex_c4.hex_2b.Thm_Formalism_FourierDecayAlt_P_NFx3_end_ext_dom
import Theorems.hex_de.hex_cf.Thm_Formalism_FourierDecayAlt_P_NFx3_coe_fsum
import Theorems.hex_47.hex_2d.Thm_Formalism_FourierDecayAlt_P_NFx3_coe_smulEnd
import Theorems.hex_f1.hex_d4.Thm_Formalism_FourierDecayAlt_P_NFx3_lag_slice
import Theorems.hex_40.hex_9c.Thm_Formalism_FourierDecayAlt_P_NFx3_dec_of
import Theorems.hex_9b.hex_ba.Thm_Formalism_FourierDecayAlt_P_Qx2_ll_tL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open Matrix Finset Polynomial
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx3
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [NormedAddCommGroup Wq] [NormedSpace ℂ Wq]
  [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {P : M.Par} {z z' : Fin (2 * P.r + P.k + 1) → ℂ}
  {π : Mx P.k P.r → (Wp →L[ℂ] Wp)} {π' : Mx P.k P.r → (Wq →L[ℂ] Wq)}
namespace Formalism.FourierDecayAlt.P.NFx3
theorem _root_.solution (hT22 : RadialDecompositionSpectral) (hTy : M.TyComplete) (hpl : IsPlace P z z' π π')
    (Xo : ActualOps P.k P.r z z' π π')
    (hop : ∀ Y l i, Commute (Xo.t Y 1 1) (Xo.op l i)) (hfn : ∀ Y j, Commute (Xo.t Y 1 1) (Xo.fn j)) :
    ∃ Pj : M.Ty P → Module.End ℂ (RadSp P.k P.r z z' π π'),
      (∑ ρ, Pj ρ = 1) ∧ (∀ ρ σ, Pj ρ * Pj σ = if ρ = σ then Pj ρ else 0) ∧
      (∀ Y, Xo.t Y 1 1 = Xo.fn 4 * ∑ ρ, M.xC P ρ Y • Pj ρ) ∧
      (∀ ρ l i, Commute (Pj ρ) (Xo.op l i)) ∧ (∀ ρ j, Commute (Pj ρ) (Xo.fn j)) := by
  classical
  obtain ⟨Y0, hY0⟩ := exists_sep P hpl.1 hTy
  let x : M.Ty P → ℂ := fun ρ => M.xC P ρ Y0
  have hx : ∀ ρ σ, ρ ≠ σ → x ρ ≠ x σ := hY0
  have hsl1 : ∀ (Φ : RadSp P.k P.r z z' π π') (c : Fin P.r → ℂ) (hc : c ∈ OmX P.r)
      (dec : M.Ty P → Mx P.k P.r → (Wq →L[ℂ] Wp))
      (hsm : ∀ σ, SmoothLev P.k P.r (Fin.last P.r) (Qx5.Dp P.k P.r z z') (dec σ))
      (hJ : ∀ g ∈ Glev P.k P.r (Fin.last P.r) ∩ Qx5.Dp P.k P.r z z',
        (Φ : Fn P.k P.r (Wq →L[ℂ] Wp)) c g = ∑ σ, (1 : ℂ) • dec σ g)
      (hev : ∀ (σ : M.Ty P) (Y : ℂ), ∀ g ∈ Glev P.k P.r (Fin.last P.r) ∩ Qx5.Dp P.k P.r z z',
        tL P.k P.r z z' (Fin.last P.r) Y 1 1 (dec σ) g = ((GGl P.k P.r z z' g : ℂ) * M.xC P σ Y) • dec σ g)
      (ρ : M.Ty P) (g : Mx P.k P.r) (hg : g ∈ Glev P.k P.r (Fin.last P.r) ∩ Qx5.Dp P.k P.r z z'),
      ((aeval (Xo.fn 5 * Xo.t Y0 1 1) (lag x ρ) Φ : RadSp P.k P.r z z' π π') : Fn P.k P.r (Wq →L[ℂ] Wp)) c g =
        dec ρ g := by
    intro Φ c hc dec hsm hJ hev ρ g hg
    rw [lag_slice Xo Y0 x hx hc dec hsm (fun σ => hev σ Y0) Φ (fun _ => 1) hJ ρ hg, one_smul]
  refine ⟨fun ρ => aeval (Xo.fn 5 * Xo.t Y0 1 1) (lag x ρ), ?_, ?_, ?_, ?_, ?_⟩
  · refine end_ext_dom fun Φ c hc g hg => ?_
    obtain ⟨dec, hsm, hJ, hev⟩ := dec_of hT22 hpl Φ hc
    rw [coe_fsum, Module.End.one_apply, hJ g hg]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [hsl1 Φ c hc dec hsm hJ hev ρ g hg, one_smul]
  · intro ρ σ
    refine end_ext_dom fun Φ c hc g hg => ?_
    obtain ⟨dec, hsm, hJ, hev⟩ := dec_of hT22 hpl Φ hc
    have hΨ : ∀ g' ∈ Glev P.k P.r (Fin.last P.r) ∩ Qx5.Dp P.k P.r z z',
        ((aeval (Xo.fn 5 * Xo.t Y0 1 1) (lag x σ) Φ : RadSp P.k P.r z z' π π') : Fn P.k P.r (Wq →L[ℂ] Wp)) c g' =
          ∑ τ, (if τ = σ then (1 : ℂ) else 0) • dec τ g' := by
      intro g' hg'
      rw [hsl1 Φ c hc dec hsm hJ hev σ g' hg']
      simp [ite_smul]
    rw [Module.End.mul_apply, lag_slice Xo Y0 x hx hc dec hsm (fun τ => hev τ Y0) _ _ hΨ ρ hg]
    split_ifs with h
    · subst h
      rw [hsl1 Φ c hc dec hsm hJ hev ρ g hg, one_smul]
    · simp
  · intro Y
    refine end_ext_dom fun Φ c hc g hg => ?_
    obtain ⟨dec, hsm, hJ, hev⟩ := dec_of hT22 hpl Φ hc
    have hll := Qx2.ll_tL (E := Wq →L[ℂ] Wp) (i := Fin.last P.r) (Qx5.Dp_open P.k P.r z z') z z' Y 1 1
    rw [Xo.t_apply Y 1 1 Φ (c, g) ⟨hc, hg.1, hg.2⟩,
      hll.loc _ (fun y => ∑ σ, (1 : ℂ) • dec σ y) (fun y hy => hJ y hy) g hg,
      ll_fsum hll _ _ dec hsm hg, Module.End.mul_apply, NFx1.APL.fn_coe]
    show _ = fnVal P.k P.r z z' 4 g • ((∑ ρ, M.xC P ρ Y • aeval (Xo.fn 5 * Xo.t Y0 1 1) (lag x ρ)) Φ :
      Fn P.k P.r (Wq →L[ℂ] Wp)) c g
    rw [coe_fsum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [coe_smulEnd, hsl1 Φ c hc dec hsm hJ hev ρ g hg, hev ρ Y g hg, one_smul, smul_smul,
      show fnVal P.k P.r z z' 4 g = ((GGl P.k P.r z z' g : ℝ) : ℂ) from rfl]
  · intro ρ l i
    refine aeval_commute ?_ _
    exact (show Commute (Xo.op l i) (Xo.fn 5) from NFx1.APL.op_fn Xo l i 5).symm.mul_left (hop Y0 l i)
  · intro ρ j
    refine aeval_commute ?_ _
    exact (show Commute (Xo.fn 5) (Xo.fn j) from
      (NFx1.APL.mul_fn Xo 5).comm (NFx1.APL.mul_fn Xo j)).mul_left (hfn Y0 j)
end Formalism.FourierDecayAlt.P.NFx3
