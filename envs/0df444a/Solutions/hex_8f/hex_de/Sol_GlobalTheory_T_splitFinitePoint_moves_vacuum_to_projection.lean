-- Prove2me | solution 1 for GlobalTheory.T.splitFinitePoint_moves_vacuum_to_projection
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:00:51.079497+00:00
-- url     : https://prove2.me/submissions/fc775ee5-af5b-4b46-8a8c-d04411b55b5b

import Mathlib
import Definitions.hex_c5.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitFinitePointMovesVacuumToProjection
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_41.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibExtMarked
import Definitions.hex_32.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitFinitePointMovesVacuumToProjectionStatement
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_0e.hex_51.Thm_GlobalTheory_AdTh_SplitClass_alg_parts
import Theorems.hex_79.hex_19.Thm_GlobalTheory_AdTh_SplitClass_epsW_neg
import Theorems.hex_4f.hex_87.Thm_GlobalTheory_AdTh_SplitClass_exists_detAt
import Theorems.hex_03.hex_74.Thm_GlobalTheory_AdTh_SplitClass_exists_part
import Theorems.hex_36.hex_7a.Thm_GlobalTheory_AdTh_SplitClass_exists_reps
import Theorems.hex_ae.hex_3c.Thm_GlobalTheory_AdTh_SplitClass_mt_inj
import Theorems.hex_4e.hex_94.Thm_GlobalTheory_AdTh_SplitClass_norm_epsW
import Theorems.hex_1e.hex_90.Thm_GlobalTheory_AdTh_SplitClass_om_eq_smul_sum
import Theorems.hex_4a.hex_6a.Thm_GlobalTheory_AdTh_SplitClass_projA_smul
import Theorems.hex_ec.hex_ce.Thm_GlobalTheory_AdTh_SplitClass_projA_vac
import Theorems.hex_58.hex_63.Thm_GlobalTheory_AdTh_SplitClass_proj_step
import Theorems.hex_35.hex_e9.Thm_GlobalTheory_AdTh_SplitClass_suppAt_iff
import Theorems.hex_84.hex_f9.Thm_GlobalTheory_AdTh_SplitClass_tens_le
import Theorems.hex_1d.hex_09.Thm_GlobalTheory_AdTh_VacProj_proj_eq
import Theorems.hex_58.hex_ea.Thm_GlobalTheory_AdelicLatMove_mt_mul
import Theorems.hex_0c.hex_ee.Thm_GlobalTheory_DualFamily_span_eq_top
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_98.hex_6b.Thm_GlobalTheory_IdemModTwo_SplitAt_decomp
import Theorems.hex_8a.hex_8d.Thm_GlobalTheory_IdemModTwo_SplitAt_mem
import Theorems.hex_a0.hex_00.Thm_GlobalTheory_IdemModTwo_SplitAt_orth
import Theorems.hex_ed.hex_fb.Thm_GlobalTheory_IdemModTwo_SplitAt_pl_mul
import Theorems.hex_b7.hex_4c.Thm_GlobalTheory_IdemModTwo_SplitAt_unique
import Theorems.hex_1e.hex_f2.Thm_GlobalTheory_IdemModTwo_cA_tmul
import Theorems.hex_55.hex_0a.Thm_GlobalTheory_IdemModTwo_exists_of_star_eq
import Theorems.hex_16.hex_d9.Thm_GlobalTheory_IdemModTwo_fj_inj
import Theorems.hex_e0.hex_6b.Thm_GlobalTheory_IdemModTwo_isSplitIdem_iff
import Theorems.hex_69.hex_fa.Thm_GlobalTheory_IdemModTwo_pl_mul_pl
import Theorems.hex_da.hex_fa.Thm_GlobalTheory_IdemModTwo_singleV_mul
import Theorems.hex_62.hex_f9.Thm_GlobalTheory_IdemModTwo_singleV_sub
import Theorems.hex_0a.hex_65.Thm_GlobalTheory_IdemModTwo_tmul_mul_cA
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_IdemModTwo_val_two_lt
import Theorems.hex_a3.hex_8e.Thm_GlobalTheory_Ker_Ctx_th_laws
import Theorems.hex_dc.hex_cd.Thm_GlobalTheory_Ker_HatLat_hatA_tens
import Theorems.hex_60.hex_f2.Thm_GlobalTheory_Ker_LatTens_latO_eq_hatA
import Theorems.hex_d9.hex_bf.Thm_GlobalTheory_Ker_MovLev_mem_Vset
import Theorems.hex_4b.hex_73.Thm_GlobalTheory_Ker_SignVac_char_sympl_hatA
import Theorems.hex_1c.hex_0a.Thm_GlobalTheory_Ker_SignVac_finTens_mem
import Theorems.hex_12.hex_0d.Thm_GlobalTheory_Ker_SignVac_finW_eq
import Theorems.hex_34.hex_30.Thm_GlobalTheory_Ker_SignVac_one_smul_hatA
import Theorems.hex_79.hex_e1.Thm_GlobalTheory_Ker_SignVac_sg_of_cong
import Theorems.hex_c0.hex_db.Thm_GlobalTheory_Ker_SignVac_sg_two
import Theorems.hex_ce.hex_ba.Thm_GlobalTheory_Ker_SignVac_smul_mem_hatA
import Theorems.hex_9e.hex_fe.Thm_GlobalTheory_Ker_ZakEx_isZak_Th
import Theorems.hex_bc.hex_a8.Thm_GlobalTheory_Ker_epsW_neg_rows
import Theorems.hex_4f.hex_8b.Thm_GlobalTheory_Ker_isMov_laws
import Theorems.hex_e6.hex_69.Thm_GlobalTheory_Ker_onBasis_frame_period
import Theorems.hex_ec.hex_2a.Thm_GlobalTheory_LatVac_cA_cA
import Theorems.hex_23.hex_fd.Thm_GlobalTheory_LatVac_one_eq_sum_singleV_add_two_mul
import Theorems.hex_69.hex_47.Thm_GlobalTheory_LatVac_one_mem_intAf
import Theorems.hex_7a.hex_7d.Thm_GlobalTheory_LatVac_tmul_smul_finTens
import Theorems.hex_02.hex_29.Thm_GlobalTheory_OneMapRef_SplitProj_cartan_one
import Theorems.hex_42.hex_fc.Thm_GlobalTheory_OneMapRef_SplitProj_exists_selfDualC
import Theorems.hex_46.hex_b7.Thm_GlobalTheory_OneMapRef_SplitProj_finW_sub
import Theorems.hex_6e.hex_c7.Thm_GlobalTheory_OneMapRef_SplitProj_fmtC_mul
import Theorems.hex_f2.hex_90.Thm_GlobalTheory_OneMapRef_SplitProj_fmtC_one
import Theorems.hex_e9.hex_37.Thm_GlobalTheory_OneMapRef_SplitProj_fmt_one
import Theorems.hex_c7.hex_ff.Thm_GlobalTheory_OneMapRef_SplitProj_good
import Theorems.hex_ca.hex_aa.Thm_GlobalTheory_OneMapRef_SplitProj_mov_split
import Theorems.hex_d1.hex_d6.Thm_GlobalTheory_OneMapRef_SplitProj_span_of_vset
import Theorems.hex_51.hex_54.Thm_GlobalTheory_OneMapRef_SplitProj_th_sum
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_13.hex_30.Thm_GlobalTheory_PlaceModelSum_isOrthSum_of_isIdemSum
import Theorems.hex_d9.hex_c8.Thm_GlobalTheory_SW_Base_stdL_mem_Vset
import Theorems.hex_81.hex_2a.Thm_GlobalTheory_SW_TensLat_epsW_semichar
import Theorems.hex_38.hex_a3.Thm_GlobalTheory_SW_TensLat_smul_mem_tens
import Theorems.hex_27.hex_94.Thm_GlobalTheory_SW_TensLat_span_of_selfD
import Theorems.hex_5e.hex_a7.Thm_GlobalTheory_SW_TensLat_tens_selfDual
import Theorems.hex_52.hex_db.Thm_GlobalTheory_SW_TensLat_tens_selfDual_semichar_index
import Theorems.hex_73.hex_4e.Thm_GlobalTheory_SW_TensVac_Good_overlap
import Theorems.hex_f2.hex_c4.Thm_GlobalTheory_SW_TensVac_Good_proj
import Theorems.hex_5d.hex_5d.Thm_GlobalTheory_SW_TensVac_Good_vac
import Theorems.hex_cb.hex_be.Thm_GlobalTheory_SW_TensVac_heisG_smul
import Theorems.hex_b9.hex_66.Thm_GlobalTheory_SW_TensVac_rho_sb
import Theorems.hex_72.hex_fa.Thm_GlobalTheory_SW_TensVac_sb_smul
import Theorems.hex_b8.hex_64.Thm_GlobalTheory_SW_TensVac_vacua
import Theorems.hex_68.hex_da.Thm_GlobalTheory_SW_heisG_laws
import Theorems.hex_6b.hex_d1.Thm_GlobalTheory_SW_heisS_laws
import Theorems.hex_48.hex_e1.Thm_GlobalTheory_SplitIdem_exists_split_idempotent
import Theorems.hex_9c.hex_18.Thm_GlobalTheory_SplitIdem_singleV_mem_intAf
import Theorems.hex_cc.hex_66.Thm_GlobalTheory_SplitScalar_heisO_smul
import Theorems.hex_a6.hex_d2.Thm_GlobalTheory_SplitScalar_isHalf_iff
import Theorems.hex_b6.hex_6b.Thm_GlobalTheory_SplitScalar_isSplitIdem_conj
import Theorems.hex_c4.hex_f8.Thm_GlobalTheory_SplitScalar_symplOH_add_self
import Theorems.hex_0e.hex_df.Thm_GlobalTheory_T_adelicZakTheta_exists_unique
import Theorems.hex_90.hex_dc.Thm_GlobalTheory_T_completedTensorLattice_strongApprox_open_compact
import Theorems.hex_04.hex_3d.Thm_GlobalTheory_T_exists_conjugateModel_same_thetaFunctions
import Theorems.hex_d0.hex_49.Thm_GlobalTheory_T_exists_testFunction_of_fockVacuum_thetaFunction
import Theorems.hex_03.hex_d2.Thm_GlobalTheory_T_symplecticCharacter_real_finite_points_match
import Theorems.hex_51.hex_fd.Thm_GlobalTheory_T_thetaKernel_orthonormalFrame_inDomain_periodLinear
import Theorems.hex_20.hex_53.Thm_GlobalTheory_T_thetaKernel_testFunction_map_linear_injective_equivariant
import Theorems.hex_b9.hex_a9.Thm_GlobalTheory_TensLatMove_hatA_move
import Theorems.hex_8e.hex_8c.Thm_GlobalTheory_VacuumO_vacExists
import Theorems.hex_0b.hex_87.Thm_P2M_GlobalTheory_IdemModTwo_SplitAt_one_mul__38c5e94293ed
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.IdemModTwo
open GlobalTheory.SplitIdem
variable (D : D7)
variable {D}
theorem fj_mul_tmul (β α : Af D.host.F) (x : D.host.E) :
    fj D β * pairA D.host.F 0 α ⊗ₜ[D.host.F] x = pairA D.host.F 0 (β * α) ⊗ₜ[D.host.F] x := by
  show (_ ⊗ₜ _) * _ = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  congr 1
  exact Prod.ext (mul_zero _) rfl
end GlobalTheory.IdemModTwo
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.IdemModTwo
open GlobalTheory.SplitIdem
variable (D : D7)
variable {D}
theorem fj_mul_mem {β : Af D.host.F} (hβ : β ∈ intAf D.host.F) {z : Formalism.L2.Theta.AE D} (hz : z ∈ intL D) :
    fj D β * z ∈ intL D := by
  induction hz using AddSubgroup.closure_induction with
  | mem w hw =>
    obtain ⟨α, hα, o, rfl⟩ := hw
    refine AddSubgroup.subset_closure ⟨β * α, fun v => ?_, o, fj_mul_tmul β α _⟩
    rw [map_mul]
    exact mul_mem (hβ v) (hα v)
  | zero => rw [mul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | neg x _ hx => rw [mul_neg]; exact neg_mem hx
end GlobalTheory.IdemModTwo
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.IdemModTwo
open GlobalTheory.SplitIdem
variable (D : D7)
variable {D}
theorem exists_local (W : Formalism.L2.Theta.AE D) (h1 : W + cA D W = fj D 1) (t : D.host.F) (ht : IsIntegral ℤ t)
    (h2 : W * cA D W = fj D (algebraMap D.host.F (Af D.host.F) (2 * t)))
    (v : HeightOneSpectrum (𝓞 D.host.F)) (hv : (2 : 𝓞 D.host.F) ∈ v.asIdeal) :
    ∃ e, SplitAt D v e ∧ ∃ a ∈ intL D, pl D v * W - e = 2 * a := by
  obtain ⟨e, he1, he2, he3, -⟩ := exists_split_idempotent D v hv
  have he : SplitAt D v e := ⟨he1, he2, he3⟩
  obtain ⟨a, ha, h⟩ := he.decomp W (by rw [h1, ← map_mul, mul_one]) _ (by rw [h2, mul_comm])
  obtain ⟨⟨g, hg⟩, hga⟩ := val_two_lt D.host.F v hv t ht a ha
  have hgi : singleV D.host.F v g ∈ intAf D.host.F := singleV_mem_intAf D.host.F v ⟨g, hg⟩
  have h2g : fj D (singleV D.host.F v (2 * g)) = 2 * fj D (singleV D.host.F v g) := by
    rw [← map_ofNat (evalV D.host.F v) 2, ← singleV_mul, two_mul, two_mul, map_add]
  have h1g : fj D (singleV D.host.F v (1 - 2 * g)) = pl D v - 2 * fj D (singleV D.host.F v g) := by
    rw [singleV_sub, map_sub, h2g]
  rcases hga with rfl | hga
  · refine ⟨cA D e, he.conj, _, fj_mul_mem hgi (sub_mem he.mem he.conj.mem), ?_⟩
    linear_combination h + e * h2g + cA D e * h1g + he.conj.pl_mul
  · obtain rfl : a = 1 - 2 * g := by rw [← hga]; ring
    refine ⟨e, he, _, fj_mul_mem hgi (sub_mem he.conj.mem he.mem), ?_⟩
    rw [sub_sub_cancel] at h
    linear_combination h + cA D e * h2g + e * h1g + he.pl_mul
end GlobalTheory.IdemModTwo
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.LatVac
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.SplitIdem
section Local
variable (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
end Local
end GlobalTheory.SplitIdem
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.LatVac
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.SplitIdem
section Local
variable (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
end Local
end GlobalTheory.SplitIdem
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.IdemModTwo
open GlobalTheory.SplitIdem
variable (D : D7)
variable {D}
set_option maxHeartbeats 800000
theorem exists_global (W : Formalism.L2.Theta.AE D) (hW : W ∈ intL D) (h3 : fj D 1 * W = W) (h1 : W + cA D W = fj D 1)
    (t : D.host.F) (ht : IsIntegral ℤ t) (h2 : W * cA D W = fj D (algebraMap D.host.F (Af D.host.F) (2 * t))) :
    ∃ s : Finset (Formalism.L2.Theta.AE D),
      (∀ e ∈ s, IsSplitIdem D e ∧ ∀ e' ∈ s, e ≠ e' → e * e' = 0 ∧ e * cA D e' = 0) ∧
      (∃ a ∈ intL D, W - ∑ e ∈ s, e = 2 * a) ∧ (∃ a ∈ intL D, fj D 1 - ∑ e ∈ s, (e + cA D e) = 2 * a) ∧
      ∀ e, IsSplitIdem D e → e ∈ intL D ∧ (e ∈ s ∨ cA D e ∈ s ∨ ∃ a ∈ intL D, e = 2 * a) := by
  obtain ⟨P, hP, -, β, hβ, hone⟩ := GlobalTheory.LatVac.one_eq_sum_singleV_add_two_mul D.host.F
  have hloc : ∀ v, ∃ e : Formalism.L2.Theta.AE D, ∃ a : Formalism.L2.Theta.AE D, v ∈ P → SplitAt D v e ∧ a ∈ intL D ∧
      pl D v * W - e = 2 * a := fun v => by
    by_cases hv : v ∈ P
    · obtain ⟨e, he, a, ha, h⟩ := exists_local W h1 t ht h2 v (hP v hv)
      exact ⟨e, a, fun _ => ⟨he, ha, h⟩⟩
    · exact ⟨0, 0, fun h => absurd h hv⟩
  choose f g hfg using hloc
  have hinj : ∀ v ∈ P, ∀ v' ∈ P, f v = f v' → v = v' := fun v hv v' hv' h => by
    by_contra hne
    have h3 : pl D v = pl D v' := by rw [← (hfg v hv).1.2.2, ← (hfg v' hv').1.2.2, h]
    have h4 := congrArg (evalV D.host.F v) (fj_inj D h3)
    rw [evalV_singleV_same, evalV_singleV_ne _ v' _ hne] at h4
    exact one_ne_zero h4
  have hone' : fj D 1 = ∑ v ∈ P, pl D v + 2 * fj D β := by
    rw [hone, map_add, map_sum, two_mul, two_mul, map_add]
  have h1L : fj D 1 ∈ intL D :=
    AddSubgroup.subset_closure ⟨1, fun v => by rw [map_one]; exact one_mem _, 1, rfl⟩
  refine ⟨P.image f, fun e he => ?_, ⟨∑ v ∈ P, g v + fj D β * W,
    add_mem (sum_mem fun v hv => (hfg v hv).2.1) (fj_mul_mem hβ hW), ?_⟩,
    ⟨fj D β * fj D 1, fj_mul_mem hβ h1L, ?_⟩, fun e he => ?_⟩
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 he
    refine ⟨(isSplitIdem_iff _).2 ⟨v, (hfg v hv).1⟩, fun e' he' hne => ?_⟩
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.1 he'
    have hvv : v ≠ v' := fun h => hne (by rw [h])
    exact ⟨(hfg v hv).1.orth (hfg v' hv').1 hvv, (hfg v hv).1.orth (hfg v' hv').1.conj hvv⟩
  · have h4 : ∑ v ∈ P, (pl D v * W - f v) = ∑ v ∈ P, 2 * g v :=
      Finset.sum_congr rfl fun v hv => (hfg v hv).2.2
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at h4
    rw [Finset.sum_image hinj]
    linear_combination h4 - h3 + W * hone'
  · rw [Finset.sum_image hinj, Finset.sum_congr rfl fun v hv => (hfg v hv).1.2.2, ← map_mul, mul_one]
    exact sub_eq_of_eq_add' hone'
  · obtain ⟨v, hv⟩ := (isSplitIdem_iff _).1 he
    refine ⟨hv.mem, ?_⟩
    by_cases hvP : v ∈ P
    · rcases (hfg v hvP).1.unique hv with h | h
      · exact Or.inl (Finset.mem_image.2 ⟨v, hvP, h.symm⟩)
      · exact Or.inr (Or.inl (Finset.mem_image.2 ⟨v, hvP, h.symm⟩))
    · refine Or.inr (Or.inr ⟨fj D β * e, fj_mul_mem hβ hv.mem, ?_⟩)
      have h5 : ∑ v' ∈ P, pl D v' * e = 0 := Finset.sum_eq_zero fun v' hv' => by
        have hne : v' ≠ v := fun h => hvP (by rw [← h]; exact hv')
        linear_combination e * pl_mul_pl (D := D) hne - pl D v' * hv.pl_mul
      rw [← Finset.sum_mul] at h5
      linear_combination h5 - hv.one_mul' + e * hone'
end GlobalTheory.IdemModTwo
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.IdemModTwo
open GlobalTheory.SplitIdem
variable (D : D7)
variable {D}
theorem exists_split_idempotents : ∀ (D : D7) (w : D.host.E), IsIntegral ℤ w → w + cc w = 1 → IdemTwo w → ∃ s : Finset (Formalism.L2.Theta.AE D), (∀ e ∈ s, IsSplitIdem D e ∧ ∀ e' ∈ s, e ≠ e' → e * e' = 0 ∧ e * cA D e' = 0) ∧ (∃ a ∈ AddSubgroup.closure {z : Formalism.L2.Theta.AE D | ∃ α ∈ intAf D.host.F, ∃ o : 𝓞 D.host.E, z = pairA D.host.F 0 α ⊗ₜ[D.host.F] (o : D.host.E)}, pairA D.host.F 0 1 ⊗ₜ[D.host.F] w - ∑ e ∈ s, e = 2 * a) ∧ (∃ a ∈ AddSubgroup.closure {z : Formalism.L2.Theta.AE D | ∃ α ∈ intAf D.host.F, ∃ o : 𝓞 D.host.E, z = pairA D.host.F 0 α ⊗ₜ[D.host.F] (o : D.host.E)}, pairA D.host.F 0 1 ⊗ₜ[D.host.F] (1 : D.host.E) - ∑ e ∈ s, (e + cA D e) = 2 * a) ∧ ∀ e, IsSplitIdem D e → e ∈ AddSubgroup.closure {z : Formalism.L2.Theta.AE D | ∃ α ∈ intAf D.host.F, ∃ o : 𝓞 D.host.E, z = pairA D.host.F 0 α ⊗ₜ[D.host.F] (o : D.host.E)} ∧ (e ∈ s ∨ cA D e ∈ s ∨ ∃ a ∈ AddSubgroup.closure {z : Formalism.L2.Theta.AE D | ∃ α ∈ intAf D.host.F, ∃ o : 𝓞 D.host.E, z = pairA D.host.F 0 α ⊗ₜ[D.host.F] (o : D.host.E)}, e = 2 * a) := by
  intro D w hw h1 ⟨b, hb, h2⟩
  change w + star w = 1 at h1
  change w * star w = 2 * b at h2
  have hsb : star b = b := by
    have h3 := congrArg star h2
    rw [star_mul', star_star, mul_comm, h2, star_mul', star_ofNat] at h3
    exact (mul_left_cancel₀ two_ne_zero h3).symm
  obtain ⟨t, rfl⟩ := exists_of_star_eq D hsb
  have ht : IsIntegral ℤ t := (isIntegral_algebraMap_iff (algebraMap D.host.F D.host.E).injective).1 hb
  exact exists_global (pairA D.host.F 0 1 ⊗ₜ[D.host.F] w)
    (AddSubgroup.subset_closure ⟨1, fun v => by rw [map_one]; exact one_mem _, ⟨w, hw⟩, rfl⟩)
    ((fj_mul_tmul (D := D) 1 1 w).trans (by rw [mul_one]))
    (by rw [cA_tmul, ← TensorProduct.tmul_add, h1]; rfl) t ht
    (tmul_mul_cA w (2 * t) (by rw [h2, RingHom.map_mul, map_ofNat]))
end GlobalTheory.IdemModTwo
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.exists_splitIdempotents_of_relTraceOneModTwo : ∀ (D : D7) (w : D.host.E), IsIntegral ℤ w → w + cc w = 1 → IdemTwo w → ∃ s : Finset (Formalism.L2.Theta.AE D), (∀ e ∈ s, IsSplitIdem D e ∧ ∀ e' ∈ s, e ≠ e' → e * e' = 0 ∧ e * cA D e' = 0) ∧ (∃ a ∈ AddSubgroup.closure {z : Formalism.L2.Theta.AE D | ∃ α ∈ intAf D.host.F, ∃ o : 𝓞 D.host.E, z = pairA D.host.F 0 α ⊗ₜ[D.host.F] (o : D.host.E)}, pairA D.host.F 0 1 ⊗ₜ[D.host.F] w - ∑ e ∈ s, e = 2 * a) ∧ (∃ a ∈ AddSubgroup.closure {z : Formalism.L2.Theta.AE D | ∃ α ∈ intAf D.host.F, ∃ o : 𝓞 D.host.E, z = pairA D.host.F 0 α ⊗ₜ[D.host.F] (o : D.host.E)}, pairA D.host.F 0 1 ⊗ₜ[D.host.F] (1 : D.host.E) - ∑ e ∈ s, (e + cA D e) = 2 * a) ∧ ∀ e, IsSplitIdem D e → e ∈ AddSubgroup.closure {z : Formalism.L2.Theta.AE D | ∃ α ∈ intAf D.host.F, ∃ o : 𝓞 D.host.E, z = pairA D.host.F 0 α ⊗ₜ[D.host.F] (o : D.host.E)} ∧ (e ∈ s ∨ cA D e ∈ s ∨ ∃ a ∈ AddSubgroup.closure {z : Formalism.L2.Theta.AE D | ∃ α ∈ intAf D.host.F, ∃ o : 𝓞 D.host.E, z = pairA D.host.F 0 α ⊗ₜ[D.host.F] (o : D.host.E)}, e = 2 * a) := by
  first | exact @GlobalTheory.IdemModTwo.exists_split_idempotents | exact GlobalTheory.IdemModTwo.exists_split_idempotents | (intros; apply GlobalTheory.IdemModTwo.exists_split_idempotents <;> assumption)
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.Ker.SignVac
open GlobalTheory.LatVac GlobalTheory.SplitScalar
variable {D : D7} {S T : HSp D}
variable {A : AddSubgroup (Matrix (Fin S.rank) (Fin T.rank) D.host.E)}
set_option maxHeartbeats 1000000
theorem isLatVac_iff : ∀ (D : D7) (S T : HSp D) (C : Ctx S T), ∀ w : D.host.E, IsIntegral ℤ w → w + cc w = 1 → IdemTwo w → ∀ (M : ℕ), ∀ Λ ∈ Vset D.host.E S.rank M, ∀ L : Lt D.host.E T.rank, SelfD C.X L → ∀ f, C.IsTh f → (IsLatVac (heisO C.ψ S T) (hatA S T (tens Λ L)) f ↔ ∀ y ∈ tens Λ L, epsW C.X w y • C.rho (finW S T y) f = f) := by
  intro D S T C w hw hw1 hw2 M Λ hΛ L hL f hf
  have hA : ∀ o : 𝓞 D.host.E, ∀ y ∈ tens Λ L, (o : D.host.E) • y ∈ tens Λ L := fun o y hy =>
    TensLat.smul_mem_tens hΛ o.isIntegral_coe hy
  have hfin := (GlobalTheory.T.symplecticCharacter_real_finite_points_match D S T C).2.2.1
  have hH : ∀ u ∈ hatA S T (tens Λ L), ∀ u' ∈ hatA S T (tens Λ L), C.ψ (symplO S T u u') = 1 := by
    refine fun u hu u' hu' => char_sympl_hatA C.std.1.1 hA (fun y hy y' hy' => ?_) hu hu'
    obtain ⟨k, hk⟩ := (TensLat.tens_selfDual hΛ hL y).1 hy y' hy'
    rw [← symplOH_add_self, AddChar.map_add_eq_mul, hfin, hk, ← Complex.exp_add,
      ← Complex.exp_int_mul_two_pi_mul_I (-k)]
    congr 1
    push_cast
    ring
  set ω : Formalism.L2.Theta.AE D := pairA D.host.F 0 1 ⊗ₜ[D.host.F] w with hωdef
  have hωi : ω ∈ intAE D := AddSubgroup.subset_closure ⟨1, one_mem_intAf _, ⟨w, hw⟩, rfl⟩
  have hω : ∀ u ∈ hatA S T (tens Λ L), ω • u ∈ hatA S T (tens Λ L) := fun u hu => smul_mem_hatA hA hωi hu
  have hω' : ∀ u ∈ hatA S T (tens Λ L), ω • u + cA D ω • u = u := by
    intro u hu
    have : cA D ω = pairA D.host.F 0 1 ⊗ₜ[D.host.F] cc w := rfl
    rw [← add_smul, this, hωdef, ← TensorProduct.tmul_add, hw1, one_smul_hatA hu]
  have heps : ∀ y ∈ tens Λ L, sg C.ψ ω (finW S T y) = epsW C.X w y := by
    intro y hy
    have h1 : ω • finW S T y = finW S T (w • y) := by
      rw [finW_eq, finW_eq, hωdef, tmul_smul_finTens, one_mul, Matrix.transpose_smul]
    have h2 := (TensLat.epsW_semichar hΛ hL hw hw1 hy).1
    rw [sg, h1, hfin, Complex.exp_neg]
    exact (eq_inv_of_mul_eq_one_left ((sq _).symm.trans h2)).symm
  obtain ⟨s, hs, ⟨a, ha, hwa⟩, ⟨b, hb, h1b⟩, hall⟩ := GlobalTheory.T.exists_splitIdempotents_of_relTraceOneModTwo D w hw hw1 hw2
  have hhalf : ∀ e, IsSplitIdem D e → ∀ u ∈ hatA S T (tens Λ L), IsHalf e u → sg C.ψ ω u = 1 := by
    intro e he u hu hh
    have heu := (isHalf_iff _ _).1 hh
    have hωu : ω • u = (∑ e' ∈ s, e' * e) • u + 2 • (a • u) := by
      rw [← Finset.sum_mul, mul_smul, heu, hωdef, eq_add_of_sub_eq' hwa, add_smul, two_mul, add_smul, two_nsmul]
    have hau := smul_mem_hatA hA ha hu
    rcases (hall e he).2 with h | h | ⟨c, hc, h⟩
    · refine sg_of_cong hH hu hau (Or.inl ?_)
      rw [hωu, Finset.sum_eq_single_of_mem e h fun e' he' hne => ((hs e' he').2 e h hne).1, he.1, heu]
    · refine sg_of_cong hH hu hau (Or.inr ?_)
      rw [hωu, Finset.sum_eq_zero, zero_smul, zero_add]
      intro e' he'
      by_cases hne : e' = cA D e
      · rw [hne, mul_comm, he.2.1]
      · have := ((hs e' he').2 _ h hne).2
        rwa [GlobalTheory.LatVac.cA_cA] at this
    · rw [← heu, h, two_mul, add_smul, ← two_nsmul]
      exact sg_two hH hω (smul_mem_hatA hA hc hu)
  constructor
  · intro hv y hy
    have hu : finW S T y ∈ hatA S T (tens Λ L) := finTens_mem (one_mem_intAf _) hy
    have hhG : ∀ e, IsSplitIdem D e → e • finW S T y ∈ fixGroup hH hω hω' f := by
      intro e he
      have h1 := smul_mem_hatA hA (hall e he).1 hu
      have h2 : IsHalf e (e • finW S T y) := (isHalf_iff _ _).2 (by rw [smul_smul, he.1])
      exact ⟨h1, by rw [hhalf e he _ h1 h2, hv.2 e he _ h1 h2, one_smul]⟩
    have hbu := smul_mem_hatA hA hb hu
    have hG : finW S T y ∈ fixGroup hH hω hω' f := by
      have hdec : finW S T y = ∑ e ∈ s, (e • finW S T y + cA D e • finW S T y) + 2 • (b • finW S T y) := by
        conv_lhs => rw [← one_smul_hatA hu, eq_add_of_sub_eq' h1b, add_smul, two_mul, add_smul, ← two_nsmul,
          Finset.sum_smul]
        simp only [add_smul]
      rw [hdec]
      refine add_mem (sum_mem fun e he => ?_) ⟨nsmul_mem hbu 2, ?_⟩
      · exact add_mem (hhG e (hs e he).1) (hhG _ (isSplitIdem_conj (hs e he).1))
      · rw [sg_two hH hω hbu, hv.1 _ hbu, one_smul]
    rw [← heps y hy]
    exact hG.2
  · intro hv
    obtain ⟨-, -, hap, hop, -⟩ := GlobalTheory.T.completedTensorLattice_strongApprox_open_compact D S T C Λ L
      ⟨hΛ.1, DualFamily.span_eq_top Λ hΛ.1 fun x => (hΛ.2.1 x).2⟩ ⟨hL.1, TensLat.span_of_selfD C.X hL⟩
    obtain ⟨U, hU, hUf⟩ := hf.level
    obtain ⟨N, hN, hNU⟩ := hop U hU
    have hG : ∀ u ∈ hatA S T (tens Λ L), u ∈ fixGroup hH hω hω' f := by
      intro u hu
      obtain ⟨y, hy, u', hu', rfl⟩ := (hap u hu).2 (2 * N) (by omega)
      refine add_mem ⟨finTens_mem (one_mem_intAf _) hy, ?_⟩ ⟨nsmul_mem hu' _, ?_⟩
      · rw [heps y hy]; exact hv y hy
      · have h1 : (2 * N) • u' ∈ U := by rw [mul_nsmul]; exact hNU _ (nsmul_mem hu' 2)
        rw [hUf _ h1 (hap _ (nsmul_mem hu' _)).1, mul_nsmul', sg_two hH hω (nsmul_mem hu' N), one_smul]
    refine ⟨fun u hu => ?_, fun e he u hu hh => ?_⟩
    · have := (hG _ (nsmul_mem hu 2)).2
      rwa [sg_two hH hω hu, one_smul] at this
    · have := (hG _ hu).2
      rwa [hhalf e he u hu hh, one_smul] at this
end GlobalTheory.Ker.SignVac
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.isLatticeVacuum_iff_signedRational_fixed : ∀ (D : D7) (S T : HSp D) (C : Ctx S T), ∀ w : D.host.E, IsIntegral ℤ w → w + cc w = 1 → IdemTwo w → ∀ (M : ℕ), ∀ Λ ∈ Vset D.host.E S.rank M, ∀ L : Lt D.host.E T.rank, SelfD C.X L → ∀ f, C.IsTh f → (IsLatVac (heisO C.ψ S T) (hatA S T (tens Λ L)) f ↔ ∀ y ∈ tens Λ L, epsW C.X w y • C.rho (finW S T y) f = f) := by
  first | exact @GlobalTheory.Ker.SignVac.isLatVac_iff | exact GlobalTheory.Ker.SignVac.isLatVac_iff | (intros; apply GlobalTheory.Ker.SignVac.isLatVac_iff <;> assumption)
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Ker
theorem latVac_th_iff (D : D7) (S T : HSp D) (C : Ctx S T) (w : D.host.E) (hw : IsIntegral ℤ w)
    (h1 : w + cc w = 1) (h2 : IdemTwo w) (M : ℕ) (Λ : Lt D.host.E S.rank) (hΛ : Λ ∈ Vset D.host.E S.rank M)
    (L : Lt D.host.E T.rank) (hL : SelfD C.X L) (x : Frame C.X.Ψ T.rank) (hx : x ∈ C.X.dom)
    (φ : TF S.rank C.g) (hφ : SW.IsSB φ) :
    IsLatVac (heisO C.ψ S T) (hatA S T (tens Λ L)) (C.Th x φ) ↔
      ∀ y ∈ tens Λ L, SW.epsW C.X w y • heisG C.X C.bas y φ = φ := by
  have hth : C.IsTh (C.Th x φ) := (GlobalTheory.T.adelicZakTheta_exists_unique D S T C x hx φ hφ).1.1
  rw [GlobalTheory.T.isLatticeVacuum_iff_signedRational_fixed D S T C w hw h1 h2 M Λ hΛ L hL _ hth]
  have hsb : ∀ y, SW.IsSB (heisG C.X C.bas y φ) := fun y =>
    ((GlobalTheory.SW.heisG_laws D.host.E T.rank C.X C.g C.bas C.idx S.rank C.sympl C.even).2.2.2 y φ hφ).1
  have hrho := (GlobalTheory.T.thetaKernel_testFunction_map_linear_injective_equivariant D S T C x hx φ hφ).2.2.1
  constructor
  · intro h y hy
    have h' := h (-y) (neg_mem hy)
    rw [hrho, neg_neg, epsW_neg_rows] at h'
    have hsb' : SW.IsSB (SW.epsW C.X w y • heisG C.X C.bas y φ) :=
      GlobalTheory.SW.TensVac.rho_sb (idx := C.idx) (hs := C.sympl) (hn := C.even) y hφ
    rw [← (GlobalTheory.T.thetaKernel_testFunction_map_linear_injective_equivariant D S T C x hx _ (hsb y)).2.1] at h'
    exact ((GlobalTheory.T.thetaKernel_testFunction_map_linear_injective_equivariant D S T C x hx _ hsb').1 φ hφ).2 h'
  · intro h y hy
    have h' := h (-y) (neg_mem hy)
    rw [epsW_neg_rows] at h'
    rw [hrho, ← (GlobalTheory.T.thetaKernel_testFunction_map_linear_injective_equivariant D S T C x hx _ (hsb (-y))).2.1, h']
end GlobalTheory.Ker
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Ker
theorem latVac_th_line : ∀ (D : D7) (S T : HSp D) (C : Ctx S T), ∀ w : D.host.E, IsIntegral ℤ w → w + cc w = 1 → IdemTwo w → ∀ (M : ℕ), ∀ Λ ∈ Vset D.host.E S.rank M, ∀ L : Lt D.host.E T.rank, SelfD C.X L → (∀ x ∈ C.X.dom, ∀ φ : TF S.rank C.g, SW.IsSB φ → (IsLatVac (heisO C.ψ S T) (hatA S T (tens Λ L)) (C.Th x φ) ↔ ∀ y ∈ tens Λ L, SW.epsW C.X w y • heisG C.X C.bas y φ = φ)) ∧ ∀ B, C.IsB B → ∀ v, IsVac C.X C.bas w (tens Λ L) v → ∀ f, C.IsTh f → C.IsFock B f → IsLatVac (heisO C.ψ S T) (hatA S T (tens Λ L)) f → ∃ t : ℂ, f = t • (C.Th (C.xB B) v) := by
  intro D S T C w hw h1 h2 M Λ hΛ L hL
  refine ⟨fun x hx φ hφ => latVac_th_iff D S T C w hw h1 h2 M Λ hΛ L hL x hx φ hφ, ?_⟩
  intro B hB v hv f hf hF hlat
  obtain ⟨φ, hφ, rfl⟩ := GlobalTheory.T.exists_testFunction_of_fockVacuum_thetaFunction D S T C B hB f hf hF
  have hx : C.xB B ∈ C.X.dom := ((GlobalTheory.T.thetaKernel_orthonormalFrame_inDomain_periodLinear D S T C).2 B hB).2.1
  have hfix := (latVac_th_iff D S T C w hw h1 h2 M Λ hΛ L hL (C.xB B) hx φ hφ).1 hlat
  have hline := (GlobalTheory.SW.TensVac.vacua D.host.E T.rank C.X C.g C.bas C.idx S.rank C.sympl C.even
    w hw h1 L hL M Λ hΛ).2.1 v φ hv hφ hfix
  refine ⟨SW.ip φ v, ?_⟩
  calc C.Th (C.xB B) φ = C.Th (C.xB B) (SW.ip φ v • v) := by rw [← hline]
    _ = SW.ip φ v • C.Th (C.xB B) v := (GlobalTheory.T.thetaKernel_testFunction_map_linear_injective_equivariant D S T C _ hx v hv.1).2.1 _
end GlobalTheory.Ker
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff SABMap)
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OneMapRef GlobalTheory.WeilParts
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
namespace GlobalTheory.OneMapRef.SplitProj
open GlobalTheory.Ker GlobalTheory.AdTh.SplitClass
variable {D : D7} {S T : HSp D}
theorem step (C : Ctx S T) {χS χT : (AE D)ˣ →* Circle} {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)}
    (hW : IsWeilDatumO C.ψ S T χS χT om) (hS : S.SigOK) (hT : T.SigOK) {w : D.host.E} (hw : IsIntegral ℤ w)
    (hw1 : w + cc w = 1) (hw2 : IdemTwo w) {B : C.Bas} (hB : C.IsB B) {LT L : Lt D.host.E T.rank}
    (hLT : IsSelfDualC T LT) (hL : SelfD C.X L) (hA : IsAA L LT) {Λ Λ₁ : Lt D.host.E S.rank}
    (hΛ : Λ ∈ Vset D.host.E S.rank 1) (hΛ₁ : Λ₁ ∈ Vset D.host.E S.rank 1) {e : AE D} (he : IsSplitIdem D e)
    {h : GA D S} (hh : SuppAt e S h) {y : (AE D)ˣ} (hy : IsDetAt e S h y) (hm : IsMov (fmtC S h) Λ Λ₁)
    {v : TF S.rank C.g} (hv : IsVac C.X C.bas w (tens Λ L) v) (κ : ℂ) :
    om (h, 1) (C.Th (C.xB B) (κ • v)) = C.Th (C.xB B)
      ((((χT y : Circle) : ℂ)⁻¹ * (Real.sqrt ((tens Λ L).relIndex (tens Λ₁ L) : ℝ) : ℂ)) •
        projA C.X C.bas w (tens Λ₁ L) (κ • v)) := by
  have g0 := good C hw hw1 hL hΛ
  have g1 := good C hw hw1 hL hΛ₁
  obtain ⟨ΛS, d0, s0⟩ := exists_selfDualC C.m.gS hΛ
  obtain ⟨ΛS₁, d1, s1⟩ := exists_selfDualC C.m.gS hΛ₁
  have l0 := LatTens.latO_eq_hatA D S T C ΛS Λ LT L s0 hA
  have l1 := LatTens.latO_eq_hatA D S T C ΛS₁ Λ₁ LT L s1 hA
  obtain ⟨-, hx, hc, -⟩ := (onBasis_frame_period D S T C).2 B hB
  have hLs := TensLat.span_of_selfD C.X hL
  obtain ⟨-, r0, -⟩ := HatLat.hatA_tens D S T C Λ L ⟨hΛ.1, span_of_vset hΛ⟩ ⟨hL.1, hLs⟩
  obtain ⟨-, r1, a1, -⟩ := HatLat.hatA_tens D S T C Λ₁ L ⟨hΛ₁.1, span_of_vset hΛ₁⟩ ⟨hL.1, hLs⟩
  obtain ⟨f, hf⟩ := GlobalTheory.VacuumO.vacExists D C.ψ C.θ C.std C.inf S T (fun _ => 1) (C.sB B) hS hT
    (cartan_one C.m.gS) (fun τ => (hc τ).1) ΛS LT d0 hLT
  obtain ⟨t, ht⟩ := (latVac_th_line D S T C w hw hw1 hw2 1 Λ hΛ L hL).2 B hB v hv f hf.2.theta hf.2.fock
    (l0 ▸ hf.2.lat)
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [zero_smul] at ht
    subst ht
    obtain ⟨⟨p, hp⟩, hn⟩ := hf.2.norm
    have := hn p hp
    simp [nrm2] at this
  obtain ⟨v₁, hv₁, -⟩ := g1.vac C.sympl
  have hidx : (tens Λ L).relIndex (tens Λ₁ L) ≠ 0 := by
    intro h0
    have := g1.overlap C.idx C.sympl C.even g0 hv₁ hv
    rw [h0, Nat.cast_zero, zero_mul] at this
    exact zero_ne_one this
  have : ((tens Λ L).addSubgroupOf (tens Λ₁ L)).FiniteIndex := ⟨hidx⟩
  haveI := Fintype.ofFinite (tens Λ₁ L ⧸ (tens Λ L).addSubgroupOf (tens Λ₁ L))
  obtain ⟨R, hR, hRu⟩ := exists_reps (tens Λ L) (fun z => z ∈ tens Λ₁ L) Finset.univ
    (fun q : tens Λ₁ L ⧸ (tens Λ L).addSubgroupOf (tens Λ₁ L) => (q.out : Matrix (Fin S.rank) (Fin T.rank) D.host.E))
    fun z hz => ⟨QuotientAddGroup.mk ⟨z, hz⟩, Finset.mem_univ _,
      AddSubgroup.mem_addSubgroupOf.1 (QuotientAddGroup.eq_iff_sub_mem.1 (QuotientAddGroup.out_eq'
        (QuotientAddGroup.mk ⟨z, hz⟩ : tens Λ₁ L ⧸ (tens Λ L).addSubgroupOf (tens Λ₁ L))).symm)⟩
  obtain ⟨c1, c2, c3⟩ := GlobalTheory.AdTh.VacProj.proj_eq C.idx C.sympl C.even g1 g0 hv R hR hRu
  have hc0 : (0 : ℝ) < R.card := by rw [c1]; exact Nat.cast_pos.2 (Nat.pos_of_ne_zero hidx)
  have hc0' : (R.card : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
  have hsq : (Real.sqrt (R.card : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hc0).ne'
  have hp := (g1.proj C.idx C.sympl C.even hv.1 hv₁).1
  have lin := fun φ hφ => (Ctx.th_laws D S T C _ hx φ hφ).2.1
  have hG : ∑ z ∈ R, epsW C.X w z • heisO C.ψ S T (finW S T (-z)) f = C.Th (C.xB B)
      ((t * (Real.sqrt (R.card : ℝ) : ℂ)) • (Real.sqrt (R.card : ℝ) : ℂ) • projA C.X C.bas w (tens Λ₁ L) v) := by
    have hsb : ∀ z, GlobalTheory.SW.IsSB (epsW C.X w z • heisG C.X C.bas z v) := fun z =>
      TensVac.rho_sb C.idx C.sympl C.even z hv.1
    obtain ⟨u1, u2⟩ := th_sum C hx R hsb hv.1
    rw [c2, smul_smul, smul_smul, mul_assoc t, ← Complex.ofReal_mul, Real.mul_self_sqrt hc0.le,
      Complex.ofReal_natCast, mul_inv_cancel_right₀ hc0', lin _ u1, u2, Finset.smul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have h1 := (Ctx.th_laws D S T C _ hx v hv.1).2.2.1 (-z)
    rw [neg_neg] at h1
    rw [lin (heisG C.X C.bas z v) (GlobalTheory.SW.heisS_laws _ _ _ _ v hv.1).1, ← h1, ht, GlobalTheory.SplitScalar.heisO_smul, smul_comm]
  have hN : hatA S T (tens Λ₁ L) ≤ (hatA S T (tens Λ L)).comap
      (nsmulAddMonoidHom ((tens Λ L).relIndex (tens Λ₁ L))) := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨α, hα, z, hz, rfl⟩
    exact AddSubgroup.subset_closure ⟨α, hα, _, AddSubgroup.nsmul_relIndex_mem _ hz,
      (map_nsmul (LatTens.gen S T α) _ z).symm⟩
  have hone : IsMov (fmt T 1) L L := by
    rw [fmt_one]; exact (isMov_laws D _ L ⟨hL.1, hLs⟩).2.1
  have hom := om_eq_smul_sum hW C.inf hS hT (cartan_one C.m.gS) (fun τ => (hc τ).1) d0 d1 hLT he hh hy l0.symm l1.symm
    (GlobalTheory.TensLatMove.hatA_move D S T C h 1 Λ Λ₁ L L hm hone).1 hf R
    (fun z => finW S T (-z)) (epsW C.X w) (fun z hz => (r1 _).2 (neg_mem (hR z hz))) (fun z _ => norm_epsW C.X _ z)
    (fun u hu => by
      obtain ⟨z, hz, u', hu', rfl⟩ := (a1 u hu).2 _ (Nat.pos_of_ne_zero hidx)
      obtain ⟨z', ⟨hz', h3⟩, -⟩ := hRu _ (neg_mem hz)
      refine ⟨z', hz', ?_⟩
      rw [add_sub_right_comm, ← finW_sub]
      refine add_mem ((r0 _).2 ?_) (hN hu')
      convert neg_mem h3 using 1
      abel)
    (fun z hz z' hz' hm => by
      rw [← finW_sub, r0, neg_sub_neg, ← neg_sub, neg_mem_iff] at hm
      exact (hRu z (hR z hz)).unique ⟨hz, by rw [sub_self]; exact zero_mem _⟩ ⟨hz', hm⟩)
    (fun F hF hFl z hz => by
      have := (SignVac.isLatVac_iff D S T C w hw hw1 hw2 1 Λ₁ hΛ₁ L hL F hF).1 hFl _ (neg_mem (hR z hz))
      rwa [epsW_neg] at this)
    (by
      rw [hG]
      refine ((latVac_th_line D S T C w hw hw1 hw2 1 Λ₁ hΛ₁ L hL).1 _ hx _ (TensVac.sb_smul _ c3.1)).2 fun z hz => ?_
      rw [TensVac.heisG_smul, smul_comm, c3.2.2 z hz])
  rw [hG, ht, map_smul, lin _ c3.1, lin _ hp, smul_smul, smul_smul] at hom
  rw [projA_smul C.idx C.sympl C.even g1 _ hv.1, smul_smul, lin _ hp, lin _ hv.1, map_smul,
    ← inv_smul_smul₀ ht0 (om (h, 1) _), hom, smul_smul, smul_smul, ← c1]
  congr 1
  field_simp
end GlobalTheory.OneMapRef.SplitProj
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff SABMap)
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OneMapRef GlobalTheory.WeilParts
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
namespace GlobalTheory.OneMapRef.SplitProj
open GlobalTheory.Ker GlobalTheory.AdTh.SplitClass
variable {D : D7} {S T : HSp D}
theorem om_th (C : Ctx S T) {χS χT : (AE D)ˣ →* Circle} {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)}
    (hW : IsWeilDatumO C.ψ S T χS χT om) (hS : S.SigOK) (hT : T.SigOK) {w : D.host.E} (hw : IsIntegral ℤ w)
    (hw1 : w + cc w = 1) (hw2 : IdemTwo w) {B : C.Bas} (hB : C.IsB B) {LT L : Lt D.host.E T.rank}
    (hLT : IsSelfDualC T LT) (hL : SelfD C.X L) (hA : IsAA L LT) {e : AE D} {P : Finset (Pl D.host.E)}
    (he : IsIdemSum e P) {h : GA D S} (hsupp : SuppAt e S h) {y : (AE D)ˣ} (hdet : IsDetAt e S h y)
    {Λ₁ : Lt D.host.E S.rank} (hΛ₁ : Λ₁ ∈ Vset D.host.E S.rank 1) (hm : IsMov (fmtC S h) (stdL D.host.E S.rank) Λ₁)
    {v : TF S.rank C.g} (hv : IsVac C.X C.bas w (tens (stdL D.host.E S.rank) L) v) (κ : ℂ) :
    om (h, 1) (C.Th (C.xB B) (κ • v)) = C.Th (C.xB B)
      ((((χT y : Circle) : ℂ)⁻¹ * (Real.sqrt ((tens (stdL D.host.E S.rank) L).relIndex (tens Λ₁ L) : ℝ) : ℂ)) •
        projA C.X C.bas w (tens Λ₁ L) (κ • v)) := by
  have hSv : stdL D.host.E S.rank ∈ Vset D.host.E S.rank 1 := Base.stdL_mem_Vset S.rank 1
  obtain ⟨-, m1, -, laws⟩ := isMov_laws D _ _ ⟨hSv.1, span_of_vset hSv⟩
  have hinv : ∀ k : GA D S, fmtC S k * fmtC S k⁻¹ = 1 := fun k => by rw [← fmtC_mul, mul_inv_cancel, fmtC_one]
  have hgood := fun Λ => @good D S T C w hw hw1 L hL Λ
  obtain ⟨ι, Q, es, h1, h2, rfl⟩ := PlaceModelSum.isOrthSum_of_isIdemSum he
  have h3 := he.2
  clear he
  induction Q using Finset.induction_on generalizing h y Λ₁ with
  | empty =>
    rw [Finset.sum_empty] at hsupp hdet
    obtain rfl : h = 1 := mt_inj (by
      have := (suppAt_iff _ _ _).1 hsupp
      rw [RingHom.map_zero, add_zero, zero_smul, eq_comm, sub_eq_zero] at this
      exact this)
    obtain rfl : y = 1 := Units.ext (by
      have : (y : AE D) = _ := hdet
      rw [this, zero_mul, zero_add, sub_zero, Units.val_one])
    rw [fmtC_one] at hm
    obtain rfl : Λ₁ = stdL D.host.E S.rank := ((laws 1 1 (one_mul _)).2 _ hSv.1 m1).2.2.1 _ hΛ₁.1 hm
    rw [show ((1, 1) : GA D S × GA D T) = 1 from rfl, map_one, AddSubgroup.relIndex_self, map_one,
      projA_smul C.idx C.sympl C.even (hgood _ hSv) _ hv.1, projA_vac C.idx C.sympl C.even (hgood _ hSv) hv]
    simp
  | insert i Q hi ih =>
    rw [Finset.sum_insert hi] at hsupp hdet h3
    have hsp := h1 i (Finset.mem_insert_self _ _)
    have h1' : ∀ j ∈ Q, IsSplitIdem D (es j) := fun j hj => h1 j (Finset.mem_insert_of_mem hj)
    have h2' : ∀ j ∈ Q, ∀ k ∈ Q, k ≠ j → es j * es k = 0 := fun j hj k hk =>
      h2 j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk)
    have o4 : (∑ j ∈ Q, es j) * (∑ j ∈ Q, es j) = ∑ j ∈ Q, es j :=
      PlaceModelSum.IsOrthSum.idem ⟨ι, Q, es, h1', h2', rfl⟩
    have o7 : es i * ∑ j ∈ Q, es j = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun j hj => h2 i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)
        fun hji => hi (hji ▸ hj)
    set a := es i with ha
    set a' := ∑ j ∈ Q, es j with ha'
    have o1 : a * a = a := hsp.1
    have o3 : a * cA D a = 0 := hsp.2.1
    have o2 : cA D a * cA D a = cA D a := by rw [← RingHom.map_mul, o1]
    have o5 : cA D a' * cA D a' = cA D a' := by rw [← RingHom.map_mul, o4]
    have o8 : cA D a * cA D a' = 0 := by rw [← RingHom.map_mul, o7, RingHom.map_zero]
    rw [RingHom.map_add] at h3
    have o9 : a * cA D a' = 0 := by
      linear_combination (a * cA D a') * h3 - (cA D a' * (cA D a + cA D a')) * o1 -
        (cA D a' * (cA D a + cA D a')) * o7 - a * o8 - a * o5
    have o10 : cA D a * a' = 0 := by
      have := congrArg (cA D) o9
      rwa [RingHom.map_mul, cA_cA, RingHom.map_zero] at this
    have o6 : a' * cA D a' = 0 := by linear_combination h3 - o3 - o9 - o10
    have hε : (a + cA D a) * (a + cA D a) = a + cA D a := by linear_combination o1 + o2 + 2 * o3
    have hcε : cA D (a + cA D a) = a + cA D a := by rw [RingHom.map_add, cA_cA, add_comm]
    obtain ⟨h₀, e₀⟩ := exists_part S hε hcε h
    obtain ⟨h', e'⟩ := exists_part S (ε := 1 - (a + cA D a)) (by linear_combination hε)
      (by rw [RingHom.map_sub, RingHom.map_one, hcε]) h
    have hsupp' := (suppAt_iff _ _ _).1 hsupp
    rw [RingHom.map_add] at hsupp'
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := alg_parts o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 hsupp' e₀ e'
    obtain ⟨y₀, hy₀⟩ := exists_detAt S o1 h₀
    obtain ⟨y', hy'⟩ := exists_detAt S o4 h'
    obtain rfl : y = y₀ * y' := Units.ext (by
      rw [Units.val_mul, show (y : AE D) = _ from hdet, show (y₀ : AE D) = _ from hy₀, show (y' : AE D) = _ from hy', b4])
    obtain ⟨⟨Λ', hf', m'⟩, law⟩ := laws _ _ (hinv h')
    have hΛ' : Λ' ∈ Vset D.host.E S.rank 1 := MovLev.mem_Vset C (h := h') (fun p hp => by
      rw [Nat.cast_one, Ideal.span_singleton_one, top_le_iff] at hp
      exact (p.isPrime.ne_top hp).elim) hf'.1 m'
    have hle := tens_le L (mov_split hsp b5 b6 hSv hΛ' hΛ₁ m' hm)
    clear e₀ e' b4 b5 b6 hsupp' hsupp hdet
    obtain rfl : h = h₀ * h' := mt_inj (b1.trans (AdelicLatMove.mt_mul S h₀ h').symm)
    have ih' := ih hΛ' m' h1' h2' ((suppAt_iff _ _ _).2 b3) hy' o6
    have m₀ : IsMov (fmtC S h₀) Λ' Λ₁ := by
      have := (((isMov_laws D _ _ hf').2.2.2 _ _ (hinv h'⁻¹)).2 _ hSv.1 (law _ hf'.1 m').2.1).2.2.2.1 _ _ hm
      rwa [← fmtC_mul, mul_inv_cancel_right] at this
    obtain ⟨b, hb, -⟩ := (hgood _ hΛ').vac C.sympl
    have hc := step C hW hS hT hw hw1 hw2 hB hLT hL hA hΛ' hΛ₁ hsp ((suppAt_iff _ _ _).2 b2) hy₀ m₀ hb
      ((((χT y' : Circle) : ℂ)⁻¹ * (Real.sqrt ((tens (stdL D.host.E S.rank) L).relIndex (tens Λ' L) : ℝ) : ℂ)) *
        SW.ip (κ • v) b)
    rw [mul_smul _ (SW.ip (κ • v) b), ← ((hgood _ hΛ').proj C.idx C.sympl C.even (TensVac.sb_smul κ hv.1) hb).2, ← ih',
      proj_step C.idx C.sympl C.even (hgood _ hSv) (hgood _ hΛ') (hgood _ hΛ₁) hle hv] at hc
    rw [show ((h₀ * h', 1) : GA D S × GA D T) = (h₀, 1) * (h', 1) from Prod.ext rfl (mul_one _).symm, map_mul,
      map_mul, Circle.coe_mul, mul_inv]
    exact hc
end GlobalTheory.OneMapRef.SplitProj
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff SABMap)
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OneMapRef GlobalTheory.WeilParts
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
namespace GlobalTheory.OneMapRef.SplitProj
open GlobalTheory.Ker GlobalTheory.AdTh.SplitClass
variable {D : D7} {S T : HSp D}
theorem zak_om_split : ∀ (D : D7) (S T : HSp D) (r g : ℕ) (hr : T.rank = r) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (X : Data D.host.E r) (eT : D.what₂.Tau ≃ X.Ψ) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r) (hS : IsSet ψ θ S T hr X eT bas), S.SigOK → T.SigOK → ∀ (χS χT : (AE D)ˣ →* Circle) (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)), IsWeilDatumO ψ S T χS χT om → ∀ w : D.host.E, IsIntegral ℤ w → w + cc w = 1 → GlobalTheory.Ker.IdemTwo w → ∀ Z : Fam T, IsONeg T X.p0 Z → ∀ (LT : Lt D.host.E T.rank) (L : Lt D.host.E r), IsSelfDualC T LT → SelfD X L → GlobalTheory.Ker.IsAA (latW hr L) LT → ∀ (e : AE D) (P : Finset (Pl D.host.E)), IsIdemSum e P → ∀ h ∈ GfC S, SuppAt e S h → ∀ x : (AE D)ˣ, IsDetAt e S h x → ∀ Λ ∈ Vset D.host.E S.rank 1, GlobalTheory.Ker.IsMov (GlobalTheory.Ker.fmtC S h) (stdL D.host.E S.rank) Λ → ∀ v : TF S.rank g, IsVac X bas w (tens (stdL D.host.E S.rank) L) v → ∀ (t : ℂ) (f : WO S T → ℂ), Zak ψ θ hr eT bas idx (frOf hr eT Z) (t • v) f → Zak ψ θ hr eT bas idx (frOf hr eT Z) ((t * (((χT x)⁻¹ : Circle) : ℂ) * ((Real.sqrt (((((Λ ⊓ stdL D.host.E S.rank).toAddSubgroup.addSubgroupOf Λ.toAddSubgroup).index ^ r : ℕ) : ℝ)) : ℝ) : ℂ)) • projA X bas w (tens Λ L) v) (om (h, 1) f) := by
  intro D S T r g hr ψ θ X eT bas idx hS kS kT χS χT om hW w hw hw1 hw2 Z hZ LT L hLT hL hA e P he h _ hsupp x hdet
    Λ hΛ hm v hv t f hf
  subst hr
  obtain ⟨X', m, hq', bas', idx', hs', π, -, hEF, hh, hfr⟩ :=
    GlobalTheory.T.exists_conjugateModel_same_thetaFunctions D S T _ g rfl ψ θ X eT bas idx hS _ (Nat.add_sub_cancel' X.p0_le)
  obtain ⟨hB, hz⟩ := hfr Z
  obtain ⟨-, hz, -⟩ := hz hZ
  replace hB := hB.1 hZ
  replace hEF : ∀ u v, EF X' u v = EF X u v := hEF
  replace hh : ∀ (y : Matrix (Fin S.rank) (Fin T.rank) D.host.E) (φ : TF S.rank g),
    heisG X' bas' y φ = heisG X bas y φ := hh
  have hE : ∀ y : Matrix (Fin S.rank) (Fin T.rank) D.host.E, SW.epsW X' w y = SW.epsW X w y := fun y => by
    simp only [SW.epsW, hEF]
  set C := ctxOf hS.1 hS.2.1 hS.2.2.2.1 X' m hq' bas' idx' hs' with hC
  have hL' : SelfD C.X L := by
    refine ⟨hL.1, fun u => (hL.2 u).trans ?_⟩
    change _ ↔ ∀ y ∈ L, ∃ k : ℤ, EF X' u y = k
    simp only [hEF]
  have hv' : IsVac C.X C.bas w (tens (stdL D.host.E S.rank) L) v := by
    refine ⟨hv.1, hv.2.1, fun y hy => ?_⟩
    change SW.epsW X' _ y • heisG X' bas' y v = v
    rw [hE, hh]
    exact hv.2.2 y hy
  have hp : projA C.X C.bas w (tens Λ L) v = projA X bas w (tens Λ L) v := by
    change projA X' bas' w (tens Λ L) v = _
    simp only [projA, hE, hh]
  have hx := ((onBasis_frame_period D S T C).2 _ hB).2.1
  have g1 := good C hw hw1 hL' hΛ
  obtain ⟨b, hb, -⟩ := g1.vac C.sympl
  have key := om_th C hW kS kT hw hw1 hw2 hB hLT hL' hA he hsupp hdet hΛ hm hv' t
  obtain ⟨-, -, -, -, -, a4⟩ := TensLat.tens_selfDual_semichar_index _ _ C.X C.g C.bas C.idx _ C.sympl C.even _
    hw hw1 L hL' 1 _ hΛ
  have hi : ((Λ ⊓ stdL D.host.E S.rank).toAddSubgroup.addSubgroupOf Λ.toAddSubgroup).index ^ T.rank =
      (tens (stdL D.host.E S.rank) L).relIndex (tens Λ L) := by
    rw [a4 _ (Base.stdL_mem_Vset S.rank 1), ← AddSubgroup.inf_relIndex_left]
    rfl
  rw [← (ZakEx.isZak_Th D S T C _ hx _ (TensVac.sb_smul t hv.1)).2 f ((hz _ _).2 hf),
    projA_smul C.idx C.sympl C.even g1 _ hv.1, smul_smul] at key
  rw [← hz, key, hi, ← hp, Circle.coe_inv, mul_assoc, mul_comm t]
  exact (ZakEx.isZak_Th D S T C _ hx _ (TensVac.sb_smul _ (g1.proj C.idx C.sympl C.even hv.1 hb).1)).1
end GlobalTheory.OneMapRef.SplitProj
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff SABMap)
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OneMapRef GlobalTheory.WeilParts
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (S T : HSp D) (r g : ℕ) (hr : T.rank = r) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (X : Data D.host.E r) (eT : D.what₂.Tau ≃ X.Ψ) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r) (hS : IsSet ψ θ S T hr X eT bas), S.SigOK → T.SigOK → ∀ (χS χT : (AE D)ˣ →* Circle) (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)), IsWeilDatumO ψ S T χS χT om → ∀ w : D.host.E, IsIntegral ℤ w → w + cc w = 1 → GlobalTheory.Ker.IdemTwo w → ∀ Z : Fam T, IsONeg T X.p0 Z → ∀ (LT : Lt D.host.E T.rank) (L : Lt D.host.E r), IsSelfDualC T LT → SelfD X L → GlobalTheory.Ker.IsAA (latW hr L) LT → ∀ (e : AE D) (P : Finset (Pl D.host.E)), IsIdemSum e P → ∀ h ∈ GfC S, SuppAt e S h → ∀ x : (AE D)ˣ, IsDetAt e S h x → ∀ Λ ∈ Vset D.host.E S.rank 1, GlobalTheory.Ker.IsMov (GlobalTheory.Ker.fmtC S h) (stdL D.host.E S.rank) Λ → ∀ v : TF S.rank g, IsVac X bas w (tens (stdL D.host.E S.rank) L) v → ∀ (t : ℂ) (f : WO S T → ℂ), Zak ψ θ hr eT bas idx (frOf hr eT Z) (t • v) f → Zak ψ θ hr eT bas idx (frOf hr eT Z) ((t * (((χT x)⁻¹ : Circle) : ℂ) * ((Real.sqrt (((((Λ ⊓ stdL D.host.E S.rank).toAddSubgroup.addSubgroupOf Λ.toAddSubgroup).index ^ r : ℕ) : ℝ)) : ℝ) : ℂ)) • projA X bas w (tens Λ L) v) (om (h, 1) f) := by
  first | exact @GlobalTheory.OneMapRef.SplitProj.zak_om_split | exact GlobalTheory.OneMapRef.SplitProj.zak_om_split | (intros; apply GlobalTheory.OneMapRef.SplitProj.zak_om_split <;> assumption)
