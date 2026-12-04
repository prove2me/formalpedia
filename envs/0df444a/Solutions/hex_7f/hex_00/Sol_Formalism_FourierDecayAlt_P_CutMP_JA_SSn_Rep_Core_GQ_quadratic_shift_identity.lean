-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.GQ.quadratic_shift_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:41:36.048159+00:00
-- url     : https://prove2.me/submissions/da6dc0a6-8841-408c-882e-c3ce484f926e

import Definitions.hex_97.hex_a9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGQQSSFCut
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_90.hex_52.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCRadSpSmooth
import Definitions.hex_62.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGQQSSFSS
import Theorems.hex_75.hex_15.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_GQ_ss_expand
import Theorems.hex_6f.hex_95.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_GQ_ssS_expand
import Theorems.hex_f3.hex_80.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_GQ_intw_smul__fe42863ef126
import Theorems.hex_e1.hex_99.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_GQ_intw_sum__30479e9d13e3
import Theorems.hex_38.hex_c5.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_GQ_intw_ite__64d12a37ed21
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_33.hex_58.Thm_Formalism_FourierDecayAlt_P_ClosureOperators_gen
import Theorems.hex_3c.hex_d8.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_radial_space_smoothness
import Theorems.hex_ab.hex_fc.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_actA_mul
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_4f.hex_32.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_star_kap
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_b9.hex_03.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_star_kap
import Theorems.hex_5e.hex_b0.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_Ss_shift
import Theorems.hex_01.hex_cb.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_star_kap
import Theorems.hex_ca.hex_b3.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_star_kap
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_e4.hex_9f.Thm_Formalism_FourierDecayAlt_P_Mx5_star_kap
import Theorems.hex_89.hex_91.Thm_Formalism_FourierDecayAlt_P_Mx6_Ss_shift
import Theorems.hex_c5.hex_a3.Thm_Formalism_FourierDecayAlt_P_Mx6_star_kap
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_de.hex_7e.Thm_Formalism_FourierDecayAlt_P_Mx7_star_kap
import Theorems.hex_80.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx8_star_kap
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cl
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_lc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_ll
attribute [local simp] PI.QnWCellW.cN_val


section
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.GQ
noncomputable section
section gen
variable {P : M.Par} {A : Type} [Ring A] [Algebra ℂ A]
variable (κ : (M.Ty P → ℂ) →ₐ[ℂ] A) (S : ℕ → A)
end gen
section intw
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {P : M.Par} {Bs : B.RealPlaceData P.k P.r Wp Wq}
  {e : M.Ty P → ℂ → (Wq →L[ℂ] Wp)}
  (hsm : ∀ (Φ : Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π') ρ,
      Gauge.rawR P Bs.μsec e (Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) ρ ∈ MA.smSub P.r P.TT)
include hsm
end intw
private theorem intw_mul' {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {P : M.Par}
    {Bs : B.RealPlaceData P.k P.r Wp Wq} {e : M.Ty P → ℂ → (Wq →L[ℂ] Wp)}
    {X Y : Q.Pr (Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π')} {X' Y' : MA.A P (MA.DQ P)}
    (hX : Gauge.GC.Intw P Bs e X X') (hY : Gauge.GC.Intw P Bs e Y Y') :
    Gauge.GC.Intw P Bs e (X * Y) (X' * Y') := by
  intro Φ
  rw [Gauge.actA_mul, ← hY Φ, ← hX]
  all_goals rfl
private theorem commute_algHom_of_functions {T A' : Type} [Ring A'] [Algebra ℂ A'] (κ' : (T → ℂ) →ₐ[ℂ] A') (f g : T → ℂ) :
    Commute (κ' f) (κ' g) := by
  show κ' f * κ' g = κ' g * κ' f
  rw [← map_mul, mul_comm, map_mul]
private theorem raiS_star_of_rai_of_star_comm {P : M.Par} {A' : Type} [Ring A'] [StarRing A'] [Algebra ℂ A']
    (κ' : (M.Ty P → ℂ) →ₐ[ℂ] A') (S' : ℕ → A') (hR : Rai κ' S')
    (hst : ∀ f, star (κ' f) = κ' (fun ρ => star (f ρ))) : RaiS κ' (fun l => star (S' l)) := by
  intro l f g hfg
  have h := hR l (fun ρ => star (f ρ)) (fun ρ => star (g ρ))
    (fun ρ ρ' hU => by show star (g ρ') = star (f ρ); rw [hfg ρ ρ' hU])
  have h2 := congrArg star h
  rw [star_mul, star_mul, hst, hst] at h2
  simpa using h2
private theorem commute_kap_diagonal {P : M.Par} (f : M.Ty P → ℂ) (v : M.Ty P → (MA.DQ P).Pr) :
    Commute (MA.kap P (MA.DQ P) f) (Matrix.diagonal v) := by
  have hk : MA.kap P (MA.DQ P) f = Matrix.diagonal fun π => algebraMap ℂ (MA.DQ P).Pr (f π) := by
    first
    | rfl
    | (ext i j; simp [MA.kap, Matrix.diagonal_apply])
  rw [hk]
  show Matrix.diagonal _ * Matrix.diagonal v = Matrix.diagonal v * Matrix.diagonal _
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext π
  exact Algebra.commutes _ _
private theorem rai_kap_SS_DQ {P : M.Par} : Rai (MA.kap P (MA.DQ P)) (MA.SS P (MA.DQ P)) := by
  intro l f g hfg
  have hk : ∀ h : M.Ty P → ℂ,
      MA.kap P (MA.DQ P) h = Matrix.diagonal fun π => algebraMap ℂ (MA.DQ P).Pr (h π) := by
    intro h
    first
    | rfl
    | (ext i j; simp [MA.kap, Matrix.diagonal_apply])
  rw [hk, hk]
  ext π' π
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  simp only [MA.SS, Matrix.of_apply]
  split_ifs with hU
  · rw [hfg π π' hU, Algebra.commutes]
  · simp
end
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.GQ
end

set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.GQ
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.GQ
theorem _root_.solution : GQSS := by
  intro Wp Wq _ _ _ _ _ _ P Bs hk X d hAct e hF hQQ hκ l hl
  obtain ⟨hPl, -, -, hRel, -⟩ := hAct
  have hP : P.OK := hPl.1
  have hsm := Gauge.GC.radial_space_smoothness Wp Wq P Bs hPl hk e hF
  have hpj : ∀ ρ : M.Ty P, Gauge.GC.Intw P Bs e (pj d.κ ρ) (pj (MA.kap P (MA.DQ P)) ρ) :=
    fun ρ => hκ _
  have hfn : ∀ f (g : Q.Pr (Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π')),
      g ∈ d.L.fns ∪ {d.L.nab, d.L.nabs} → Commute (d.κ f) g :=
    fun f g hg => hRel.2.1 f g hg
  have hdB : ∀ (Y : ℂ) f, Commute (d.κ f) (d.L.GG * d.x Y * d.L.l0 Y) := by
    intro Y f
    have hl0 : Commute (d.κ f) (d.L.l0 Y) := by
      show Commute (d.κ f) (-d.L.nab - algebraMap ℂ _ (Y + 1 / 2) * (d.L.ζb * d.L.GGi))
      exact (hfn f d.L.nab (by simp)).neg_right.sub_right ((Algebra.commute_algebraMap_right _ _).mul_right
        ((hfn f d.L.ζb (by simp [R.LevelData.fns])).mul_right (hfn f d.L.GGi (by simp [R.LevelData.fns]))))
    exact ((hfn f d.L.GG (by simp [R.LevelData.fns])).mul_right
      (commute_algHom_of_functions d.κ f (fun ρ => M.xC P ρ Y))).mul_right hl0
  have hdB' : ∀ (Y : ℂ) f, Commute (d.κ f) (d.L.GG * d.x Y * d.L.m0 Y) := by
    intro Y f
    have hm0 : Commute (d.κ f) (d.L.m0 Y) := by
      show Commute (d.κ f) (-d.L.nabs - algebraMap ℂ _ (Y - 1 / 2) * (d.L.ζ * d.L.GGi))
      exact (hfn f d.L.nabs (by simp)).neg_right.sub_right ((Algebra.commute_algebraMap_right _ _).mul_right
        ((hfn f d.L.ζ (by simp [R.LevelData.fns])).mul_right (hfn f d.L.GGi (by simp [R.LevelData.fns]))))
    exact ((hfn f d.L.GG (by simp [R.LevelData.fns])).mul_right
      (commute_algHom_of_functions d.κ f (fun ρ => M.xC P ρ Y))).mul_right hm0
  have hmB : ∀ (Y : ℂ) f, Commute (MA.kap P (MA.DQ P) f)
      (MA.ggA P (MA.DQ P) * MA.xA P (MA.DQ P) Y * MA.l0A P (MA.DQ P) Y) := by
    intro Y f
    have hl0 : Commute (MA.kap P (MA.DQ P) f) (MA.l0A P (MA.DQ P) Y) := by
      show Commute _ (-MA.nabA P (MA.DQ P) - algebraMap ℂ _ (Y + 1 / 2) * (MA.zbA P (MA.DQ P) * MA.ggiA P (MA.DQ P)))
      exact (commute_kap_diagonal f _).neg_right.sub_right
        ((Algebra.commute_algebraMap_right _ _).mul_right
          ((commute_kap_diagonal f _).mul_right
            (commute_kap_diagonal f _)))
    exact ((commute_kap_diagonal f _).mul_right
      (commute_algHom_of_functions (MA.kap P (MA.DQ P)) f (fun π => M.xC P π Y))).mul_right hl0
  have hmB' : ∀ (Y : ℂ) f, Commute (MA.kap P (MA.DQ P) f)
      (MA.ggA P (MA.DQ P) * MA.xA P (MA.DQ P) Y * MA.m0A P (MA.DQ P) Y) := by
    intro Y f
    have hm0 : Commute (MA.kap P (MA.DQ P) f) (MA.m0A P (MA.DQ P) Y) := by
      show Commute _ (-MA.nabsA P (MA.DQ P) - algebraMap ℂ _ (Y - 1 / 2) * (MA.zA P (MA.DQ P) * MA.ggiA P (MA.DQ P)))
      exact (commute_kap_diagonal f _).neg_right.sub_right
        ((Algebra.commute_algebraMap_right _ _).mul_right
          ((commute_kap_diagonal f _).mul_right
            (commute_kap_diagonal f _)))
    exact ((commute_kap_diagonal f _).mul_right
      (commute_algHom_of_functions (MA.kap P (MA.DQ P)) f (fun π => M.xC P π Y))).mul_right hm0
  have hRm : Rai (MA.kap P (MA.DQ P)) (MA.SS P (MA.DQ P)) := rai_kap_SS_DQ
  have hRSm : RaiS (MA.kap P (MA.DQ P)) (fun l => star (MA.SS P (MA.DQ P) l)) := by
    first
    | exact fun l f g h => Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.Ss_shift (P := P) (D := MA.DQ P) l f g h
    | exact fun l f g h => Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.Ss_shift P (MA.DQ P) l f g h
    | exact fun l f g h => Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.Ss_shift P l f g h
    | exact raiS_star_of_rai_of_star_comm _ _ hRm (fun f => Formalism.FourierDecayAlt.P.MAx1.D5.star_kap (P := P) (D := MA.DQ P) f)
    | exact raiS_star_of_rai_of_star_comm _ _ hRm (fun f => Formalism.FourierDecayAlt.P.MAx1.D5.star_kap P (MA.DQ P) f)
    | exact raiS_star_of_rai_of_star_comm _ _ hRm (fun f => by
        have hk : ∀ h : M.Ty P → ℂ,
            MA.kap P (MA.DQ P) h = Matrix.diagonal fun π => algebraMap ℂ (MA.DQ P).Pr (h π) := fun h => rfl
        rw [hk, hk, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
        congr 1
        funext π
        first
        | (rw [starRingEnd_apply, algebraMap_star_comm])
        | exact (algebraMap_star_comm (f π)).symm
        | simp [Algebra.algebraMap_eq_smul_one, star_smul]
        | (simp only [Algebra.algebraMap_eq_smul_one, star_smul, star_one]; rfl))
  refine ⟨?_, ?_⟩
  · have e1 := ss_expand d.κ d.SS hRel.2.2.2.1 hP (fun Y => d.QQ Y 1 0)
      (fun Y => d.L.GG * d.x Y * d.L.l0 Y) hdB (fun Y => rfl) hl
    have e2 := ss_expand (MA.kap P (MA.DQ P)) (MA.SS P (MA.DQ P)) hRm hP (fun Y => MA.QQr P (MA.DQ P) Y 1 0)
      (fun Y => MA.ggA P (MA.DQ P) * MA.xA P (MA.DQ P) Y * MA.l0A P (MA.DQ P) Y) hmB (fun Y => rfl) hl
    rw [e1, e2]
    refine intw_sum' hsm _ _ _ fun a _ => intw_sum' hsm _ _ _ fun b _ =>
      intw_ite' hsm _ fun _ => intw_smul' hsm _ ?_
    exact intw_mul' (intw_mul' (hpj a) (hQQ (yl l b) 1 0)) (hpj b)
  · have e3 := ssS_expand d.κ (fun l => star (d.SS l)) (raiS_star_of_rai_of_star_comm d.κ d.SS hRel.2.2.2.1 hRel.1) hP
      (fun Y => d.QQ Y 0 1) (fun Y => d.L.GG * d.x Y * d.L.m0 Y) hdB' (fun Y => rfl) hl
    have e4 := ssS_expand (MA.kap P (MA.DQ P)) (fun l => star (MA.SS P (MA.DQ P) l))
      hRSm hP
      (fun Y => MA.QQr P (MA.DQ P) Y 0 1)
      (fun Y => MA.ggA P (MA.DQ P) * MA.xA P (MA.DQ P) Y * MA.m0A P (MA.DQ P) Y) hmB' (fun Y => rfl) hl
    rw [show star (d.SS l) = _ from e3, show star (MA.SS P (MA.DQ P) l) = _ from e4]
    refine intw_sum' hsm _ _ _ fun a _ => intw_sum' hsm _ _ _ fun b _ =>
      intw_ite' hsm _ fun _ => intw_smul' hsm _ ?_
    exact intw_mul' (intw_mul' (hpj a) (hQQ (yl l a) 0 1)) (hpj b)
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.GQ
