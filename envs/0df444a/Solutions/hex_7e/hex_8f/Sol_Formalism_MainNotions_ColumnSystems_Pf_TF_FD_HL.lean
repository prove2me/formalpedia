-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.TF.FD_HL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T02:06:41.90263+00:00
-- url     : https://prove2.me/submissions/1e9e16cf-c452-434d-b2b1-6f6a26a399d3

import Definitions.hex_1e.hex_d4.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_FockRAddRight
import Definitions.hex_ef.hex_3c.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_LaTwInvT
import Theorems.hex_ef.hex_8e.Thm_Formalism_MainNotions_ColumnSystems_Pf_TF_HHL_iff
import Theorems.hex_5d.hex_46.Thm_Formalism_MainNotions_ColumnSystems_Pf_TF_la_tw_invT
import Theorems.hex_02.hex_05.Thm_Formalism_GM_DimensionMonotonicity_pol_iff
import Theorems.hex_9d.hex_b2.Thm_Formalism_L2_G_Model_Bm_eq
import Theorems.hex_d2.hex_e2.Thm_Formalism_L2_G_Model_Lin_Pol
import Theorems.hex_4a.hex_e3.Thm_Formalism_L2_G_Model_Lin_comp
import Theorems.hex_de.hex_3e.Thm_Formalism_L2_G_Model_Lin_one
import Theorems.hex_b0.hex_50.Thm_Formalism_L2_G_Model_Lin_smul
import Theorems.hex_03.hex_f8.Thm_Formalism_L2_G_Model_Mx_det
import Theorems.hex_14.hex_f2.Thm_Formalism_L2_G_Model_Th0_inj
import Theorems.hex_24.hex_e6.Thm_Formalism_L2_G_Model_det_invT
import Theorems.hex_77.hex_35.Thm_Formalism_L2_G_Model_dual_edgeBasis
import Theorems.hex_20.hex_0b.Thm_Formalism_L2_G_Model_edgeLat_of
import Theorems.hex_75.hex_40.Thm_Formalism_L2_G_Model_invT_mul_D
import Theorems.hex_ca.hex_36.Thm_Formalism_L2_G_Model_kapR_alg
import Theorems.hex_47.hex_b6.Thm_Formalism_L2_G_Model_la_tw_inv
import Theorems.hex_29.hex_4f.Thm_Formalism_L2_G_Model_la_tw_mul
import Theorems.hex_1a.hex_ab.Thm_Formalism_L2_G_Model_la_tw_transpose
import Theorems.hex_10.hex_08.Thm_Formalism_L2_G_Model_letterWt_anti
import Theorems.hex_7c.hex_f9.Thm_Formalism_L2_G_Model_lift_eq
import Theorems.hex_27.hex_f0.Thm_Formalism_L2_G_Model_map_Pol
import Theorems.hex_55.hex_06.Thm_Formalism_L2_G_Model_mem_Pol
import Theorems.hex_40.hex_25.Thm_Formalism_L2_G_Model_mem_tens_dw
import Theorems.hex_a5.hex_8e.Thm_Formalism_L2_G_Model_mem_tens_nabla
import Theorems.hex_9b.hex_a4.Thm_Formalism_L2_G_Model_pQ_ne
import Theorems.hex_30.hex_ea.Thm_Formalism_L2_G_Model_p_eq
import Theorems.hex_75.hex_a1.Thm_Formalism_L2_G_Model_pol_iff
import Theorems.hex_9a.hex_6f.Thm_Formalism_L2_G_Model_tensor_lattice_twist_eq
import Theorems.hex_df.hex_d5.Thm_Formalism_L2_G_Model_w_ne
import Theorems.hex_39.hex_ad.Thm_Formalism_MainNotions_ColumnSystems_Pf_TF_mem_scale
import Theorems.hex_b9.hex_88.Thm_Formalism_MainNotions_ColumnSystems_Pf_TF_sandwich
import Theorems.hex_70.hex_7d.Thm_Formalism_MainNotions_G_LatticeSystems_H0_eq_twisted_nabla
import Theorems.hex_2c.hex_fe.Thm_Formalism_MainNotions_G_LatticeSystems_la_indep
import Theorems.hex_86.hex_5f.Thm_Formalism_MainNotions_G_LatticeSystems_la_tw_det
import Theorems.hex_db.hex_3b.Thm_Formalism_MainNotions_G_LatticeSystems_lb_D_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf Formalism.MainNotions.ColumnSystems.Pf.TF
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
open Formalism.MainNotions.G.LatticeSystems (la_tw lb_D la_tw_det lb_D_det H0_eq_twisted_nabla la_indep)
open Formalism.L2.G.Model (Lin Th0 Aa Lin_comp Lin_one Lin_Pol Lin_smul Th0_inj mem_tens_nabla mem_tens_dw map_Pol mem_Pol VS
  letterWt_anti tensor_lattice_twist_eq edgeLat_of la_tw_mul la_tw_transpose la_tw_inv dE invT_mul_D dual_edgeBasis w_ne p_eq
  pQ_ne kapR kapR_alg lift_eq Bm Bm_eq Mx Mx_det Avec pol_iff thF)
open Formalism.L2.G.Model.TS
variable {p n' : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
  [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O} {m : ℕ} {TT : Finset (Fin n')} {aT bT : Fin n' → ℕ}
variable (thK : ↥(Pol Kf (ι := TT × Bool) (m + 1) (hhDegs TT aT bT)) ≃ₗ[Kf] ↥(VHH (m := m) Kf TT aT bT))
namespace Formalism.MainNotions.ColumnSystems.Pf.TF
theorem _root_.solution (hS : HidaSetting p n' W Qq O Kf ι σ j w) (hm : 1 ≤ m)
    (hthK : ∀ P, ((thK P : ↥(VHH (m := m) Kf TT aT bT)) : MvPolynomial ((TT × Bool) × (Fin (m + 1) × Fin (m + 1))) Kf) =
      Th0 Kf m (vecH TT) (P : MvPolynomial ((TT × Bool) × Fin (m + 1)) Kf))
    (κ : ℕ) (hMD : MultDiv O p κ (k := m + 1) (hhDegs TT aT bT))
    (ℓ : Matrix (Fin (m + 1)) (Fin (m + 1)) Qq) (hℓ : IsUnit ℓ.det) (c : Kf)
    (y : ↥(VHH (m := m) Kf TT aT bT))
    (hy : y ∈ scale c (HHL (O := O) ι σ TT aT bT (colSpan W ((ℓ⁻¹).transpose)))) :
    XiH thK (zK Kf p κ TT aT bT) y ∈ scale c (dualLat O Kf (HHL (O := O) ι σ TT aT bT (colSpan W ℓ))) := by
  obtain ⟨y0, hy0, rfl⟩ := mem_scale.1 hy
  refine mem_scale.2 ⟨XiH thK (zK Kf p κ TT aT bT) y0, ?_, by rw [map_smul]⟩
  intro u hu
  refine sandwich (vec := vecH TT) (d := hhDegs TT aT bT) thK hm hthK p κ hMD (fun x => la_tw ι σ x.1.val.val ℓ)
    (fun x => la_tw_det _ _ _ _ hℓ) u y0 ((HHL_iff hS ℓ hℓ u).1 hu) ?_
  have hℓt : IsUnit ((ℓ⁻¹).transpose).det := Formalism.L2.G.Model.det_invT ℓ hℓ
  have h1 := (HHL_iff hS _ hℓt y0).1 hy0
  have e1 : (fun x : TT × Bool => la_tw ι σ x.1.val.val ((ℓ⁻¹).transpose)) =
      fun x => ((la_tw ι σ x.1.val.val ℓ)⁻¹).transpose :=
    funext fun x => la_tw_invT x.1.val.val ℓ hℓ
  rw [e1] at h1
  exact h1
end Formalism.MainNotions.ColumnSystems.Pf.TF
