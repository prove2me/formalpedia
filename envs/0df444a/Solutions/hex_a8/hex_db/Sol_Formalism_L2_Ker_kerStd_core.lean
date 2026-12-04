-- Prove2me | solution 1 for Formalism.L2.Ker.kerStd_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T18:29:24.94101+00:00
-- url     : https://prove2.me/submissions/1ae85ff7-6cc9-45e1-a3bd-9080a5152274

import Definitions.hex_1e.hex_5c.Def_Formalism_LocalToGlobal_KernelLattices_KerStd
import Definitions.hex_cc.hex_76.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_EmbCInjective
import Definitions.hex_0d.hex_85.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_SelfDualComap
import Definitions.hex_e1.hex_98.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_SelfDualFourfoldCurveIdealLattice
import Definitions.hex_42.hex_99.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_LocNormAmbOfOf
import Definitions.hex_fe.hex_54.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_IntCurveOfScale
import Definitions.hex_35.hex_19.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_IsTorsionPointStandardCM
import Definitions.hex_4a.hex_82.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_KapAll
import Definitions.hex_58.hex_41.Def_Formalism_LocalToGlobal_AlgebraicTheory_LocNormScale
import Definitions.hex_7d.hex_80.Def_Formalism_LocalToGlobal_AlgebraicTheory_SplitPlaceScaledBound
import Definitions.hex_f7.hex_38.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_NormInter
import Definitions.hex_a6.hex_7b.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_NormPow
import Definitions.hex_44.hex_2d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms
import Theorems.hex_7f.hex_f3.Thm_Formalism_L2_AlgTh_KerB_posDef_hSc
import Theorems.hex_1c.hex_19.Thm_Formalism_L2_AlgTh_kerFrame
import Theorems.hex_25.hex_ad.Thm_Formalism_L2_AlgTh_local_norm_intertwiner
import Theorems.hex_df.hex_45.Thm_Formalism_L2_AlgTh_local_norm_power
import Theorems.hex_ae.hex_f9.Thm_Formalism_L2_AlgTh_local_norm_scaling
import Theorems.hex_6b.hex_c8.Thm_Formalism_L2_Col_frame_std
import Theorems.hex_2b.hex_07.Thm_Formalism_L2_Ker_KS_Lat_eNat_laF
import Theorems.hex_bf.hex_fd.Thm_Formalism_L2_Ker_KS_Lat_isLat_laF
import Theorems.hex_aa.hex_e3.Thm_Formalism_L2_Ker_KS_Lat_odd_of_cmOK
import Theorems.hex_69.hex_8e.Thm_Formalism_L2_Ker_KS_Lat_posDef_hSc
import Theorems.hex_f4.hex_46.Thm_Formalism_L2_Ker_KS_Lat_sc_pos
import Theorems.hex_56.hex_3a.Thm_Formalism_L2_Ker_KS_Lat_selfDual_laF
import Theorems.hex_c1.hex_dc.Thm_Formalism_L2_Ker_KS_Lat_theta_laF
import Theorems.hex_a0.hex_b7.Thm_Formalism_L2_Ker_KS_MM_locNorm_thMMX
import Theorems.hex_8e.hex_6b.Thm_Formalism_L2_Ker_KS_MM_odd_of_cmOK
import Theorems.hex_68.hex_e8.Thm_Formalism_L2_Ker_KS_MM_selfDual_lamMX
import Theorems.hex_5f.hex_2f.Thm_Formalism_L2_Ker_KS_MM_stable_lamMX
import Theorems.hex_3a.hex_80.Thm_Formalism_L2_Ker_KS_MM_thMMX_mem
import Theorems.hex_10.hex_e2.Thm_Formalism_L2_Ker_KS_chiFac_unit
import Theorems.hex_6b.hex_8f.Thm_Formalism_L2_Ker_KS_frame_std
import Theorems.hex_b3.hex_7c.Thm_Formalism_L2_Ker_KS_lamTie
import Theorems.hex_24.hex_47.Thm_Formalism_L2_Ker_KS_locNorm_ambOf_of
import Theorems.hex_a5.hex_50.Thm_Formalism_L2_Ker_Seam_admissible_of_selfDual_lattices
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_47.hex_59.Thm_Formalism_MainNotions_Lnk_sc_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.MainNotions Formalism.L2.Col
open Formalism.L2.Th1.H (cmL CmOK)
open Formalism.L2.Th1.E (IntCurve curveL)
open Formalism.L2.AlgTh (KerStd)
namespace Formalism.L2.Ker
theorem _root_.solution {D : D7} {X : Fields} (s : Seam D X) {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ) (χ : TaylorLogMetric.IdE D → ℂ) (cD : D.what₂.Tau → ℂ)
    {a b : ℕ} (N : Submodule (𝓞 X.E) (Sp X.E a)) (N' : Submodule (𝓞 X.E) (Sp X.E b))
    (a₀ : ℕ) (b₀ c₀ : ℤ) (ha : 0 < a₀) (hd : 0 < D.host.d) (lam : ℂ) (hlam : lam ≠ 0) (p : ℕ) [Fact p.Prime] (ι : ℂ ≃+* ℂ_[p])
    (hok : s.Ok) (hcc : TaylorLogMetric.IsCurveIdeal D cc) (hδ : TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ) (hχ : TaylorLogMetric.IsChi D χ) (hcm : CmOK a₀ b₀ c₀ D.host.d)
    (hB : B.IsCm a₀ b₀ ha hd lam hlam) (hae : Even a) (hbe : Even b) (hN : IsSdLat N) (hN' : IsSdLat N') (hsN : s.StdAtP p N) (hsN' : s.StdAtP p N')
    (hdisc : ¬ (p : ℤ) ∣ NumberField.discr X.E) (hcD : ∀ τ, ‖ι (cD τ)‖ ≤ 1)
    (hW : IntCurve (curveL p (cmL a₀ b₀ D.host.d ha hd lam hlam) ι)) (hK : B.KappaAt p ι) :
    KerStd (ambOf s B χ cD) N N' a₀ b₀ c₀ ha hd lam hlam p ι := by
  have hA : TaylorLogMetric.admitted D a b (s.lat N) (s.lat N') := s.admissible_of_selfDual_lattices hok hae hbe hN hN'
  have hT := KS.lamTie D X s cc δ B χ cD a b N N' hok
  have hodd : Odd b₀ := KS.Lat.odd_of_cmOK hcm
  have hchi : ‖ι ((ambOf s B χ cD : Amb X).chiF a b N N')‖ = 1 := KS.chiFac_unit χ hχ p ι hA hsN hsN'
  refine ⟨hcm, KS.Lat.sc_pos B, ?_, ?_, ?_, ?_, hW, ?_, ?_, hchi⟩
  · rw [hT]; exact KS.Lat.isLat_laF s B hcc hδ hA
  · rw [hT]; exact KS.Lat.selfDual_laF s B hcc hδ hA
  · rw [hT]; exact fun x hx => KS.Lat.theta_laF s B hodd hx
  · rw [hT]; exact KS.Lat.eNat_laF s B hcc hδ χ hA
  · exact KS.locNorm_ambOf_of s B KS.lamTie Formalism.L2.AlgTh.local_norm_scaling Formalism.L2.AlgTh.local_norm_power Formalism.L2.AlgTh.local_norm_intertwiner
      χ cD a₀ b₀ c₀ ha hd lam hlam p ι hok hcc hδ hcm
      (KS.MM.selfDual_lamMX s B hcc hδ) (KS.MM.stable_lamMX s B b₀ hodd) (KS.MM.thMMX_mem s B hcc hδ)
      (KS.MM.locNorm_thMMX s B hcc hδ a₀ b₀ c₀ ha hd lam hlam hcm hB p ι hK)
      (KS.Lat.posDef_hSc (KS.Lat.sc_pos B) a b)
      (fun L L' h => KS.Lat.isLat_laF s B hcc hδ h) (fun L L' _ x hx => KS.Lat.theta_laF s B hodd hx) hA hsN hsN' hchi.le
  · have h := KS.frame_std s B χ cD Formalism.L2.AlgTh.kerFrame hok N N' p ι hsN hsN' hdisc hcD
    rw [hB.1] at h
    exact h
end Formalism.L2.Ker
