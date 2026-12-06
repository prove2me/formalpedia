-- Prove2me | solution 1 for GlobalTheory.T.mem_columnLevel_iff_mem_linkedFrameLevel
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:24:53.328375+00:00
-- url     : https://prove2.me/submissions/d743496a-5071-419a-98d7-8b8869b1c480

import Mathlib
import Definitions.hex_3b.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemColumnLevelIffMemLinkedFrameLevel
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_66.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FrLink
import Definitions.hex_a5.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemColumnLevelIffMemLinkedFrameLevelStatement
import Theorems.hex_af.hex_f0.Thm_Formalism_BasicNotions_D7_T_modEq_of_dvd
import Theorems.hex_45.hex_72.Thm_Formalism_BasicNotions_D7_gg_dvd_modT
import Theorems.hex_75.hex_73.Thm_Formalism_BasicNotions_Ranks_N_zero
import Theorems.hex_1d.hex_42.Thm_Formalism_L2_SG_Pf_unitaryCongruence_smul_mem_mL
import Theorems.hex_e7.hex_b7.Thm_Formalism_L2_SG_PoincareInHH_Cut_hA_incl
import Theorems.hex_09.hex_f4.Thm_Formalism_L2_SG_PoincareInHH_Cut_hAlin_apply
import Theorems.hex_6f.hex_35.Thm_Formalism_L2_SG_PoincareInHH_Cut_hform_crd
import Theorems.hex_db.hex_56.Thm_GlobalTheory_St_G_ColLevel_Kset_inv
import Theorems.hex_ca.hex_f5.Thm_GlobalTheory_St_G_ColLevel_Kset_mul
import Theorems.hex_69.hex_29.Thm_GlobalTheory_St_G_ColLevel_conj_act
import Theorems.hex_41.hex_b9.Thm_GlobalTheory_St_G_ColLevel_conj_fix
import Theorems.hex_dc.hex_0a.Thm_GlobalTheory_St_G_ColLevel_embA_nat
import Theorems.hex_fc.hex_d8.Thm_GlobalTheory_St_G_ColLevel_fix_cong
import Theorems.hex_1f.hex_92.Thm_GlobalTheory_St_G_ColLevel_fmat_Lf
import Theorems.hex_3b.hex_7f.Thm_GlobalTheory_St_G_ColLevel_fmat_inv_mul
import Theorems.hex_a9.hex_b4.Thm_GlobalTheory_St_G_ColLevel_inModL_add
import Theorems.hex_5f.hex_91.Thm_GlobalTheory_St_G_ColLevel_inModL_coprime
import Theorems.hex_16.hex_fb.Thm_GlobalTheory_St_G_ColLevel_inModL_of_mul
import Theorems.hex_cb.hex_5d.Thm_GlobalTheory_St_G_ColLevel_mem_mL
import Theorems.hex_d7.hex_9c.Thm_GlobalTheory_St_G_ColLevel_proj_lift
import Theorems.hex_d9.hex_87.Thm_GlobalTheory_St_G_ColLevel_proj_span
import Theorems.hex_d0.hex_ea.Thm_GlobalTheory_St_G_ColLevel_span_ind
import Theorems.hex_f3.hex_39.Thm_GlobalTheory_St_G_ColLevel_sub_mulVec_in
import Theorems.hex_b1.hex_26.Thm_GlobalTheory_St_G_Inter_hat_comap
import Theorems.hex_72.hex_ce.Thm_GlobalTheory_St_G_MHat_embA_apply
import Theorems.hex_16.hex_4c.Thm_GlobalTheory_St_G_MHat_fmat_embA
import Theorems.hex_7d.hex_ea.Thm_GlobalTheory_St_G_MHat_hA_incl_embA
import Theorems.hex_56.hex_28.Thm_GlobalTheory_St_G_MHat_hA_sum
import Theorems.hex_9c.hex_56.Thm_GlobalTheory_St_G_MHat_hform_cols
import Theorems.hex_7c.hex_53.Thm_GlobalTheory_St_G_MHat_symm_inclE
import Theorems.hex_9e.hex_03.Thm_GlobalTheory_St_G_Proj_T_mul_tInv
import Theorems.hex_90.hex_fe.Thm_GlobalTheory_St_G_Proj_T_smul_pc
import Theorems.hex_8a.hex_92.Thm_GlobalTheory_St_G_Proj_adelicHermitian_anisotropic_self_eq_neg_norm
import Theorems.hex_f9.hex_6a.Thm_GlobalTheory_St_G_Proj_adelicHermitian_hyperbolicE_anisotropic_eq_zero
import Theorems.hex_e2.hex_17.Thm_GlobalTheory_St_G_Proj_adelicHermitian_hyperbolicF_anisotropic_eq_zero
import Theorems.hex_0b.hex_e4.Thm_GlobalTheory_St_G_Proj_frame_expand
import Theorems.hex_00.hex_ee.Thm_GlobalTheory_St_G_Proj_hE_z_int
import Theorems.hex_74.hex_3c.Thm_GlobalTheory_St_G_Proj_inAt_add
import Theorems.hex_17.hex_95.Thm_GlobalTheory_St_G_Proj_inAt_neg
import Theorems.hex_a0.hex_d9.Thm_GlobalTheory_St_G_Proj_inAt_of_mem
import Theorems.hex_4b.hex_bc.Thm_GlobalTheory_St_G_Proj_inAt_sum
import Theorems.hex_d9.hex_18.Thm_GlobalTheory_St_G_Proj_pc_apply
import Theorems.hex_cd.hex_22.Thm_GlobalTheory_St_G_Proj_pc_e
import Theorems.hex_3a.hex_f1.Thm_GlobalTheory_St_G_Proj_pc_f
import Theorems.hex_10.hex_2c.Thm_GlobalTheory_St_G_Proj_zR_mem
import Theorems.hex_69.hex_da.Thm_GlobalTheory_St_gramR_mul_inv
import Theorems.hex_25.hex_14.Thm_GlobalTheory_St_gram_entry
import Theorems.hex_d7.hex_ef.Thm_GlobalTheory_St_hT_qFr_qFr
import Theorems.hex_ff.hex_ab.Thm_GlobalTheory_St_hT_qFr_rest
import Theorems.hex_12.hex_34.Thm_GlobalTheory_St_hT_symm_zero
import Theorems.hex_eb.hex_a6.Thm_GlobalTheory_St_hform_crd_setting
import Theorems.hex_23.hex_51.Thm_GlobalTheory_St_hspace_gram_det_ne
import Theorems.hex_ce.hex_e9.Thm_GlobalTheory_T_adelicLattice_concreteData_eq_adelicSpan
import Theorems.hex_39.hex_50.Thm_GlobalTheory_T_columns_group_fixes_adelic_lattice_iff_columns_lattice
import Theorems.hex_3b.hex_3a.Thm_GlobalTheory_T_coordinateLattice_selfDual_isFullRank
import Theorems.hex_fd.hex_1f.Thm_GlobalTheory_T_integralFiniteAdeleIso_commutes_with_conjugation
import Theorems.hex_b6.hex_d3.Thm_P2M_GlobalTheory_St_G_ColLevel_embA_add__9ad1a36d8ec4
import Theorems.hex_b9.hex_e8.Thm_P2M_GlobalTheory_St_G_ColLevel_embA_smul__bca96227fa9a
import Theorems.hex_82.hex_06.Thm_P2M_GlobalTheory_St_G_ColLevel_embA_sub__63c568f596b7
import Theorems.hex_2c.hex_71.Thm_P2M_GlobalTheory_St_G_ColLevel_embA_zero__a23128231ccf
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.St.G.ColLevel
section Cols
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V)
  (ιA : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F ≃+* D.host.E ⊗[D.host.F] Ad D.host.F)
variable {X u wt ιA}
theorem act_frame {Fr : FrQ D wt} (hL : FrLink X u wt ιA Fr) {h : X.B.I.Gf} (hhK : h ∈ X.B.I.Kset)
    {M : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) (D.host.E ⊗[D.host.F] Ad D.host.F)}
    (hrep : ∀ x, X.B.I.fmat h *ᵥ embA X wt ιA x = embA X wt ιA (M *ᵥ x)) (i : Fin D.R.k) :
    ∃ l ∈ X.B.I.Lf, (X.B.I.fmat h - 1) *ᵥ (X.B.I.fmat (X.xu u) *ᵥ X.bw i) =
      embA X wt ιA ((M - 1) *ᵥ Fr.b i) - (X.B.g : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • l := by
  obtain ⟨l, hl, e⟩ := (mem_mL _).1 (hL.2.1 i)
  have e' : X.B.I.fmat (X.xu u) *ᵥ X.bw i = embA X wt ιA (Fr.b i) -
      (X.B.g : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • l := by rw [← e]; abel
  refine ⟨X.B.I.fmat h *ᵥ l - l, X.B.I.Lf.sub_mem (fmat_Lf hhK hl) hl, ?_⟩
  rw [e', Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.one_mulVec, embA_sub',
    Matrix.mulVec_sub, hrep, Matrix.mulVec_smul, smul_sub]
  abel
end Cols
end GlobalTheory.St.G.ColLevel
end
end
section
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.St.G.ColLevel
section Cols
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V)
  (ιA : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F ≃+* D.host.E ⊗[D.host.F] Ad D.host.F)
variable {X u wt ιA}
theorem third_bwd (hι : IsAdeleIso X ιA) {Fr : FrQ D wt} (hL : FrLink X u wt ιA Fr)
    (hΛ : ∀ x, x ∈ hat D.host.F (Mq wt) ↔ embA X wt ιA x ∈ X.B.I.Lf)
    {h : X.B.I.Gf} (hhK : h ∈ X.B.I.Kset)
    {M : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) (D.host.E ⊗[D.host.F] Ad D.host.F)}
    (hrep : ∀ x, X.B.I.fmat h *ᵥ embA X wt ιA x = embA X wt ιA (M *ᵥ x))
    (i : Fin D.R.k)
    (hv : InModL (hat D.host.F (Mq wt)) X.B.g (Fr.b '' {j | j.1 < i.1}) ((M - 1) *ᵥ Fr.b i)) :
    InMod X.B.I X.B.g (Set.range X.e0 ∪ X.bw '' {j | j.1 < i.1})
      ((X.B.I.fmat ((X.xu u)⁻¹ * h * X.xu u) - 1) *ᵥ X.bw i) := by
  have hxK : X.xu u ∈ X.B.I.Kset := X.xu_K u
  have hxi := Kset_inv hxK
  let Wb : Submodule (IntAf X.B.I.F X.B.I.E) (VA X.B.I) :=
    Submodule.span (IntAf X.B.I.F X.B.I.E) (X.bw '' {j | j.1 < i.1}) ⊔ mL X.B.I X.B.g
  have hmL : ∀ t ∈ X.B.I.Lf, (X.B.g : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • (X.B.I.fmat (X.xu u)⁻¹ *ᵥ t) ∈ Wb :=
    fun t ht => Submodule.mem_sup_right ((mem_mL _).2 ⟨_, fmat_Lf hxi ht, rfl⟩)
  obtain ⟨s, hs, z, hz, e⟩ := hv
  have hspan : X.B.I.fmat (X.xu u)⁻¹ *ᵥ embA X wt ιA s ∈ Wb := by
    refine span_ind (fun s => X.B.I.fmat (X.xu u)⁻¹ *ᵥ embA X wt ιA s ∈ Wb) ?_ ?_ ?_ ?_ hs
    · show _ ∈ Wb
      rw [embA_zero', Matrix.mulVec_zero]; exact Wb.zero_mem
    · intro a b ha hb
      show _ ∈ Wb
      rw [embA_add', Matrix.mulVec_add]; exact Wb.add_mem ha hb
    · intro r a ha
      have hr : ιA.symm (r : D.host.E ⊗[D.host.F] Ad D.host.F) ∈ IntAf X.B.I.F X.B.I.E :=
        (hι.2 _).2 (by rw [RingEquiv.apply_symm_apply]; exact r.2)
      show _ ∈ Wb
      rw [embA_smul', Matrix.mulVec_smul]
      exact Wb.smul_mem (⟨_, hr⟩ : IntAf X.B.I.F X.B.I.E) ha
    · rintro _ ⟨j, hj, rfl⟩
      obtain ⟨l, hl, e⟩ := (mem_mL _).1 (hL.2.1 j)
      have e' : embA X wt ιA (Fr.b j) = X.B.I.fmat (X.xu u) *ᵥ X.bw j +
          (X.B.g : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • l := by rw [← e]; abel
      show _ ∈ Wb
      rw [e', Matrix.mulVec_add, Matrix.mulVec_mulVec, fmat_inv_mul, Matrix.one_mulVec, Matrix.mulVec_smul]
      exact Wb.add_mem (Submodule.mem_sup_left (Submodule.subset_span ⟨j, hj, rfl⟩)) (hmL l hl)
  obtain ⟨l, hl, e2⟩ := act_frame hL hhK hrep i
  have e3 : (X.B.I.fmat ((X.xu u)⁻¹ * h * X.xu u) - 1) *ᵥ X.bw i =
      X.B.I.fmat (X.xu u)⁻¹ *ᵥ embA X wt ιA s +
        (X.B.g : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • (X.B.I.fmat (X.xu u)⁻¹ *ᵥ embA X wt ιA z) +
        -((X.B.g : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • (X.B.I.fmat (X.xu u)⁻¹ *ᵥ l)) := by
    have e4 : (X.B.I.fmat ((X.xu u)⁻¹ * h * X.xu u) - 1) *ᵥ X.bw i = X.B.I.fmat (X.xu u)⁻¹ *ᵥ
        ((X.B.I.fmat h - 1) *ᵥ (X.B.I.fmat (X.xu u) *ᵥ X.bw i)) := by
      rw [← conj_act, Matrix.mulVec_mulVec _ (X.B.I.fmat (X.xu u)⁻¹) (X.B.I.fmat (X.xu u)), fmat_inv_mul,
        Matrix.one_mulVec]
    have e5 : embA X wt ιA ((M - 1) *ᵥ Fr.b i) = embA X wt ιA s +
        (X.B.g : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • embA X wt ιA z := by
      rw [e, embA_add', embA_nat]
    rw [e4, e2, e5, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      sub_eq_add_neg]
  have hmem : (X.B.I.fmat ((X.xu u)⁻¹ * h * X.xu u) - 1) *ᵥ X.bw i ∈ Wb := by
    rw [e3]
    exact Wb.add_mem (Wb.add_mem hspan (hmL _ ((hΛ z).1 hz))) (Wb.neg_mem (hmL l hl))
  have hle : Wb ≤ Submodule.span (IntAf X.B.I.F X.B.I.E) (Set.range X.e0 ∪ X.bw '' {j | j.1 < i.1}) ⊔
      mL X.B.I X.B.g := sup_le_sup_right (Submodule.span_mono Set.subset_union_right) _
  exact hle hmem
end Cols
end GlobalTheory.St.G.ColLevel
end
end
section
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.St.G.ColLevel
section Cols
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V)
  (ιA : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F ≃+* D.host.E ⊗[D.host.F] Ad D.host.F)
variable {X u wt ιA}
theorem third_fwd (hι : IsAdeleIso X ιA) {Fr : FrQ D wt} (hL : FrLink X u wt ιA Fr)
    (hΛ : ∀ x, x ∈ hat D.host.F (Mq wt) ↔ embA X wt ιA x ∈ X.B.I.Lf)
    (hinj : Function.Injective (embA X wt ιA))
    {c : ℕ} (hcop : Nat.Coprime c X.B.g)
    {p : VA X.B.I →ₗ[X.B.I.E ⊗[X.B.I.F] Af X.B.I.F] VA X.B.I}
    (himg : ∀ y, ∃ x, p y = embA X wt ιA x)
    (hfix : ∀ x, p (embA X wt ιA x) = embA X wt ιA x)
    (hpL : ∀ y ∈ X.B.I.Lf, (c : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • p y ∈ X.B.I.Lf)
    (hpe : ∀ a, p (incl X.B.I (X.eR a)) = 0)
    {h : X.B.I.Gf} (hhK : h ∈ X.B.I.Kset)
    {M : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) (D.host.E ⊗[D.host.F] Ad D.host.F)}
    (hrep : ∀ x, X.B.I.fmat h *ᵥ embA X wt ιA x = embA X wt ιA (M *ᵥ x))
    (hstab : ∀ x ∈ hat D.host.F (Mq wt), M *ᵥ x ∈ hat D.host.F (Mq wt))
    (i : Fin D.R.k)
    (hv : InMod X.B.I X.B.g (Set.range X.e0 ∪ X.bw '' {j | j.1 < i.1})
      ((X.B.I.fmat ((X.xu u)⁻¹ * h * X.xu u) - 1) *ᵥ X.bw i)) :
    InModL (hat D.host.F (Mq wt)) X.B.g (Fr.b '' {j | j.1 < i.1}) ((M - 1) *ᵥ Fr.b i) := by
  obtain ⟨x, hx, ex⟩ := proj_span hι hL hΛ hinj himg hfix hpL hpe i hv
  obtain ⟨l, hl, e⟩ := act_frame hL hhK hrep i
  obtain ⟨z, hz, ez⟩ := proj_lift hΛ himg hpL hl
  rw [conj_act, e, map_sub, map_smul, hfix, smul_sub,
    smul_comm (c : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F), ← ez] at ex
  have e3 : (c : D.host.E ⊗[D.host.F] Ad D.host.F) • ((M - 1) *ᵥ Fr.b i) =
      x + (X.B.g : D.host.E ⊗[D.host.F] Ad D.host.F) • z := by
    apply hinj
    rw [embA_add', embA_nat, embA_nat, ex]
    abel
  have hw : (M - 1) *ᵥ Fr.b i ∈ hat D.host.F (Mq wt) := sub_mulVec_in (hstab _ (Fr.b_mem i)) (Fr.b_mem i)
  refine inModL_coprime hcop hw ?_
  rw [e3]
  exact inModL_add hx (inModL_of_mul hz)
end Cols
end GlobalTheory.St.G.ColLevel
end
end
section
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ContDiff
noncomputable section
namespace Formalism.MainNotions.S
section Params
open Formalism.BasicNotions
end Params
end Formalism.MainNotions.S
end
end
section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.St
variable {D : D7}
theorem qFrame_basis_gram : ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V), WittX X u wt → ∃ (Q : Matrix (Fin X.B.I.n) (Fin (D.R.N 0) ⊕ (Fin D.R.rS ⊕ Fin D.R.rS ⊕ Unit)) X.B.I.E) (Qi : Matrix (Fin (D.R.N 0) ⊕ (Fin D.R.rS ⊕ Fin D.R.rS ⊕ Unit)) (Fin X.B.I.n) X.B.I.E) (G' : Matrix (Fin D.R.rS ⊕ Fin D.R.rS ⊕ Unit) (Fin D.R.rS ⊕ Fin D.R.rS ⊕ Unit) X.B.I.E), Q * Qi = 1 ∧ Qi * Q = 1 ∧ (∀ j i, Q i (Sum.inl j) = X.crd (qFr wt j) i) ∧ (∀ a i, Q i (Sum.inr (Sum.inl a)) = X.eR a i) ∧ (∀ a i, Q i (Sum.inr (Sum.inr (Sum.inl a))) = X.fR a i) ∧ (∀ i, Q i (Sum.inr (Sum.inr (Sum.inr ()))) = X.zR u i) ∧ IsUnit G'.det ∧ (Q.map (starRingEnd X.B.I.E))ᵀ * X.B.I.J * Q = Matrix.fromBlocks ((Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)).map X.ιE.symm) 0 0 G' := by
  intro D X u wt hw
  classical
  let Q : Matrix (Fin X.B.I.n) (Fin (D.R.N 0) ⊕ (Fin D.R.rS ⊕ Fin D.R.rS ⊕ Unit)) X.B.I.E :=
    Matrix.of fun i k => X.crd (famQ X u wt k) i
  have hiso := hw.1

  have hM : (Q.map (starRingEnd X.B.I.E))ᵀ * X.B.I.J * Q =
      Matrix.fromBlocks ((Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)).map X.ιE.symm) 0 0 (gramR X u) := by
    ext k l
    rw [gram_entry]
    apply X.ιE.injective
    rw [show (fun i => Q i k) = X.crd (famQ X u wt k) from rfl, show (fun i => Q i l) = X.crd (famQ X u wt l) from rfl,
      hform_crd_setting]
    rcases k with a | k <;> rcases l with b | l
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.map_apply, RingEquiv.apply_symm_apply]
      exact hT_qFr_qFr wt hiso a b
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, map_zero]
      exact hT_qFr_rest X u wt hw a l
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, map_zero]
      exact hT_symm_zero (hT_qFr_rest X u wt hw b k)
    · simp only [Matrix.fromBlocks_apply₂₂, gramR, Matrix.of_apply, RingEquiv.apply_symm_apply]
      rfl

  have hA : ((Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)).map X.ιE.symm).det ≠ 0 := by
    have h1 : ((Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)).map X.ιE.symm).det =
        X.ιE.symm.toRingHom (Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)).det := by
      rw [RingHom.map_det]; rfl
    rw [h1]
    refine (map_ne_zero _).2 ?_
    unfold Formalism.L2.Forms.gramN
    rw [Matrix.det_reindex_self]
    exact hspace_gram_det_ne _
  have hG : IsUnit (gramR X u).det := Matrix.isUnit_det_of_right_inverse (gramR_mul_inv X u)
  have hMu : IsUnit ((Q.map (starRingEnd X.B.I.E))ᵀ * X.B.I.J * Q).det := by
    rw [hM, Matrix.det_fromBlocks_zero₂₁]
    exact (isUnit_iff_ne_zero.2 hA).mul hG

  have hcard : Fintype.card (Fin (D.R.N 0) ⊕ (Fin D.R.rS ⊕ Fin D.R.rS ⊕ Unit)) = X.B.I.n := by
    rw [X.n_eq, ← dimS_eq, Formalism.BasicNotions.Ranks.N_zero]
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    omega
  let σ := Fintype.equivFinOfCardEq hcard
  let P := Q.submatrix σ id
  have hQ : Q = P.submatrix σ.symm id := by
    ext i k; simp [P]
  have hconj : (Q.map (starRingEnd X.B.I.E))ᵀ = Qᴴ := by
    ext i k
    simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.map_apply]
    exact starRingEnd_apply _
  have hPJ : (Q.map (starRingEnd X.B.I.E))ᵀ * X.B.I.J * Q = Pᴴ * X.B.I.J.submatrix σ σ * P := by
    have hJ : X.B.I.J = (X.B.I.J.submatrix σ σ).submatrix σ.symm σ.symm := by
      simp [Matrix.submatrix_submatrix]
    rw [hconj, hQ, Matrix.conjTranspose_submatrix]
    conv_lhs => rw [hJ]
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
  have hP : IsUnit P.det := by
    rw [hPJ, Matrix.det_mul, Matrix.det_mul] at hMu
    exact isUnit_of_mul_isUnit_right hMu
  refine ⟨Q, (P⁻¹).submatrix id σ.symm, gramR X u, ?_, ?_, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ => rfl, hG, hM⟩
  · rw [hQ, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.mul_nonsing_inv _ hP,
      Matrix.submatrix_one_equiv]
  · rw [hQ, Matrix.submatrix_mul_equiv, Matrix.nonsing_inv_mul _ hP, Matrix.submatrix_id_id]
end GlobalTheory.St
end
end
section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.columnWittFrame_basis_blockGram : ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V), WittX X u wt → ∃ (Q : Matrix (Fin X.B.I.n) (Fin (D.R.N 0) ⊕ (Fin D.R.rS ⊕ Fin D.R.rS ⊕ Unit)) X.B.I.E) (Qi : Matrix (Fin (D.R.N 0) ⊕ (Fin D.R.rS ⊕ Fin D.R.rS ⊕ Unit)) (Fin X.B.I.n) X.B.I.E) (G' : Matrix (Fin D.R.rS ⊕ Fin D.R.rS ⊕ Unit) (Fin D.R.rS ⊕ Fin D.R.rS ⊕ Unit) X.B.I.E), Q * Qi = 1 ∧ Qi * Q = 1 ∧ (∀ j i, Q i (Sum.inl j) = X.crd (qFr wt j) i) ∧ (∀ a i, Q i (Sum.inr (Sum.inl a)) = X.eR a i) ∧ (∀ a i, Q i (Sum.inr (Sum.inr (Sum.inl a))) = X.fR a i) ∧ (∀ i, Q i (Sum.inr (Sum.inr (Sum.inr ()))) = X.zR u i) ∧ IsUnit G'.det ∧ (Q.map (starRingEnd X.B.I.E))ᵀ * X.B.I.J * Q = Matrix.fromBlocks ((Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)).map X.ιE.symm) 0 0 G' := by
  first | exact @GlobalTheory.St.qFrame_basis_gram | exact GlobalTheory.St.qFrame_basis_gram | (intros; apply GlobalTheory.St.qFrame_basis_gram <;> assumption)
end
section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.St.G.MHat
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
variable {D : D7}
theorem frame_indep (X : HidaSetting D) (u : D.what₂.Word) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V)
    (hW : WittX X u wt) {R : Type} [CommRing R] (φ : X.B.I.E →+* R) (c : Fin (D.R.N 0) → R)
    (h : ∀ i, ∑ j, c j * φ (X.crd (qFr wt j) i) = 0) : c = 0 := by
  obtain ⟨Q, Qi, G', -, hQiQ, hq, -, -, -, -, -⟩ := GlobalTheory.T.columnWittFrame_basis_blockGram D X u wt hW
  let v : (Fin (D.R.N 0) ⊕ (Fin D.R.rS ⊕ Fin D.R.rS ⊕ Unit)) → R := Sum.elim c 0
  have h0 : (Q.map φ) *ᵥ v = 0 := by
    funext i
    simp only [v, Matrix.mulVec, dotProduct, Matrix.map_apply, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    rw [← h i]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [hq, mul_comm]
  have h1 : v = 0 := by
    have hone : (Qi.map φ * Q.map φ) *ᵥ v = v := by
      rw [← Matrix.map_mul, hQiQ, Matrix.map_one φ (map_zero φ) (map_one φ), Matrix.one_mulVec]
    rw [← hone, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
  funext j
  have := congrFun h1 (Sum.inl j)
  simpa [v] using this
end GlobalTheory.St.G.MHat
end
end
section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.St.G.MHat
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
variable {D : D7}
theorem embA_injective (X : HidaSetting D) (u : D.what₂.Word) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V)
    (hW : WittX X u wt) (ιA : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F ≃+* D.host.E ⊗[D.host.F] Ad D.host.F) :
    Function.Injective (embA X wt ιA) := by
  intro a b hab
  have h := frame_indep X u wt hW (Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F))
    (fun j => ιA.symm (a j - b j)) (fun i => by
      have := congrFun hab i
      rw [embA_apply, embA_apply] at this
      simp only [map_sub, sub_mul, Finset.sum_sub_distrib, this, sub_self])
  funext j
  have := congrFun h j
  simpa [sub_eq_zero] using this
end GlobalTheory.St.G.MHat
end
end
section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.St.G.MHat
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
variable {D : D7}
theorem hform_qFr (X : HidaSetting D) (u : D.what₂.Word) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V)
    (hW : WittX X u wt) (i j : Fin (D.R.N 0)) :
    Formalism.UG.hform (starRingEnd X.B.I.E) X.B.I.J (X.crd (qFr wt i)) (X.crd (qFr wt j)) =
      X.ιE.symm (Formalism.L2.Forms.gramN D 0 (Nat.zero_le _) i j) := by
  obtain ⟨Q, Qi, G', -, -, hq, -, -, -, -, hG⟩ := GlobalTheory.T.columnWittFrame_basis_blockGram D X u wt hW
  have hc : ∀ j, X.crd (qFr wt j) = fun k => Q k (Sum.inl j) := fun j => funext fun k => (hq j k).symm
  rw [hc, hc, hform_cols, hG, Matrix.fromBlocks_apply₁₁, Matrix.map_apply]
end GlobalTheory.St.G.MHat
end
end
section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.St.G.MHat
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
variable {D : D7}
theorem hA_embA (X : HidaSetting D) (u : D.what₂.Word) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V)
    (hW : WittX X u wt) (ιA : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F ≃+* D.host.E ⊗[D.host.F] Ad D.host.F)
    (hι : IsAdeleIso X ιA) (x y : Fin (D.R.N 0) → D.host.E ⊗[D.host.F] Ad D.host.F) :
    ιA (hA X.B.I (embA X wt ιA x) (embA X wt ιA y)) =
      hR (Formalism.L2.Forms.sigD D) (Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)) (Ad D.host.F) x y := by
  unfold embA qA
  rw [hA_sum]
  simp only [hform_qFr X u wt hW, map_sum, map_mul, GlobalTheory.T.integralFiniteAdeleIso_commutes_with_conjugation D X ιA hι, RingEquiv.apply_symm_apply,
    hι.1]
  simp only [hR, Formalism.UG.hform, Matrix.map_apply]
end GlobalTheory.St.G.MHat
end
end
section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.St.G.MHat
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
variable {D : D7}
theorem hform_orth (X : HidaSetting D) (u : D.what₂.Word) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V)
    (hW : WittX X u wt) (j : Fin (D.R.N 0)) :
    (∀ a, Formalism.UG.hform (starRingEnd X.B.I.E) X.B.I.J (X.eR a) (X.crd (qFr wt j)) = 0) ∧
    (∀ a, Formalism.UG.hform (starRingEnd X.B.I.E) X.B.I.J (X.fR a) (X.crd (qFr wt j)) = 0) ∧
    Formalism.UG.hform (starRingEnd X.B.I.E) X.B.I.J (X.zR u) (X.crd (qFr wt j)) = 0 := by
  obtain ⟨Q, Qi, G', -, -, hq, he, hf, hz, -, hG⟩ := GlobalTheory.T.columnWittFrame_basis_blockGram D X u wt hW
  have hc : X.crd (qFr wt j) = fun k => Q k (Sum.inl j) := funext fun k => (hq j k).symm
  refine ⟨fun a => ?_, fun a => ?_, ?_⟩
  · have : X.eR a = fun k => Q k (Sum.inr (Sum.inl a)) := funext fun k => (he a k).symm
    rw [hc, this, hform_cols, hG, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
  · have : X.fR a = fun k => Q k (Sum.inr (Sum.inr (Sum.inl a))) := funext fun k => (hf a k).symm
    rw [hc, this, hform_cols, hG, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
  · have : X.zR u = fun k => Q k (Sum.inr (Sum.inr (Sum.inr ()))) := funext fun k => (hz k).symm
    rw [hc, this, hform_cols, hG, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
end GlobalTheory.St.G.MHat
end
end
section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.St.G.MHat
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
variable {D : D7}
theorem mem_hat_Mq (X : HidaSetting D) (u : D.what₂.Word) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V)
    (hW : WittX X u wt) (ιA : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F ≃+* D.host.E ⊗[D.host.F] Ad D.host.F)
    (hι : IsAdeleIso X ιA) (x : Fin (D.R.N 0) → D.host.E ⊗[D.host.F] Ad D.host.F) :
    x ∈ hat D.host.F (Mq wt) ↔ embA X wt ιA x ∈ X.B.I.Lf := by
  let Q' : Matrix (Fin X.B.I.n) (Fin (D.R.N 0)) D.host.E := Matrix.of fun i j => X.bas.repr (qFr wt j) i
  have hM : Mq wt = ((VS D).L0.comap ((Fintype.linearCombination D.host.E X.bas).restrictScalars (𝓞 D.host.E))).comap (Q'.mulVecLin.restrictScalars (𝓞 D.host.E)) := by
    ext c
    simp only [Mq, Submodule.mem_comap, LinearMap.restrictScalars_apply, Fintype.linearCombination_apply,
      Matrix.mulVecLin_apply]
    have hv : ∑ i, (Q' *ᵥ c) i • X.bas i = ∑ j, c j • qFr wt j := by
      calc ∑ i, (Q' *ᵥ c) i • X.bas i = ∑ i, ∑ j, c j • (X.bas.repr (qFr wt j) i • X.bas i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [Q', Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_smul, smul_smul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [mul_comm]
        _ = ∑ j, c j • ∑ i, X.bas.repr (qFr wt j) i • X.bas i := by
            rw [Finset.sum_comm]
            simp only [Finset.smul_sum]
        _ = ∑ j, c j • qFr wt j := by simp only [X.bas.sum_repr]
    rw [hv]
  have hinj : Function.Injective Q'.mulVec := by
    intro a b hab
    have h0 : Q' *ᵥ (a - b) = 0 := by rw [Matrix.mulVec_sub, hab, sub_self]
    have h := frame_indep X u wt hW (RingHom.id X.B.I.E) (fun j => X.ιE.symm ((a - b) j)) (fun i => by
      have h1 := congrFun h0 i
      simp only [Q', Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at h1
      have h2 : ∑ j, X.ιE.symm ((a - b) j) * (RingHom.id X.B.I.E) (X.crd (qFr wt j) i) =
          X.ιE.symm (∑ j, X.bas.repr (qFr wt j) i * (a - b) j) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, mul_comm]
        rfl
      rw [h2, h1, map_zero])
    funext j
    have := congrFun h j
    simpa [sub_eq_zero] using this
  rw [hM, (GlobalTheory.St.G.Inter.hat_comap _ _ _ _ Q' hinj _ (GlobalTheory.T.coordinateLattice_selfDual_isFullRank D X)).2 x, GlobalTheory.T.adelicLattice_concreteData_eq_adelicSpan D X ιA hι]
  have he : (fun i => ιA.symm ((Q'.map (Formalism.UG.inclE (F := D.host.F) (Ad D.host.F)) *ᵥ x) i)) = embA X wt ιA x := by
    funext i
    rw [embA_apply]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, symm_inclE X ιA hι, Q',
      Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm]
    rfl
  rw [he]
end GlobalTheory.St.G.MHat
end
end
section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.St.G.MHat
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
variable {D : D7}
theorem mhat_coords : ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V) (ιA : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F ≃+* D.host.E ⊗[D.host.F] Ad D.host.F), WittX X u wt → IsAdeleIso X ιA → (∀ x, x ∈ hat D.host.F (Mq wt) ↔ embA X wt ιA x ∈ X.B.I.Lf) ∧ (∀ x y, ιA (hA X.B.I (embA X wt ιA x) (embA X wt ιA y)) = hR (Formalism.L2.Forms.sigD D) (Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)) (Ad D.host.F) x y) ∧ Function.Injective (embA X wt ιA) ∧ (∀ x a, hA X.B.I (incl X.B.I (X.eR a)) (embA X wt ιA x) = 0 ∧ hA X.B.I (incl X.B.I (X.fR a)) (embA X wt ιA x) = 0) ∧ (∀ x, hA X.B.I (incl X.B.I (X.zR u)) (embA X wt ιA x) = 0) ∧ ∀ (h : Hfin X u) (y : Formalism.UG.UPts (Formalism.L2.Forms.sigD D) (Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)) (Ad D.host.F)), RepF X wt ιA (h : X.B.I.Gf) y → ∀ x, X.B.I.fmat (h : X.B.I.Gf) *ᵥ embA X wt ιA x = embA X wt ιA (y.1.1 *ᵥ x) := by
  intro D X u wt ιA hW hι
  refine ⟨mem_hat_Mq X u wt hW ιA hι, hA_embA X u wt hW ιA hι, embA_injective X u wt hW ιA, fun x a => ?_,
    fun x => ?_, fun h y hR x => fmat_embA X u wt ιA h y hR x⟩
  · rw [hA_incl_embA, hA_incl_embA]
    constructor
    · simp [(hform_orth X u wt hW _).1 a]
    · simp [(hform_orth X u wt hW _).2.1 a]
  · rw [hA_incl_embA]
    simp [(hform_orth X u wt hW _).2.2]
end GlobalTheory.St.G.MHat
end
end
section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.adelicColumnLattice_eq_spanPart_transportedFrame : ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V) (ιA : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F ≃+* D.host.E ⊗[D.host.F] Ad D.host.F), WittX X u wt → IsAdeleIso X ιA → (∀ x, x ∈ hat D.host.F (Mq wt) ↔ embA X wt ιA x ∈ X.B.I.Lf) ∧ (∀ x y, ιA (hA X.B.I (embA X wt ιA x) (embA X wt ιA y)) = hR (Formalism.L2.Forms.sigD D) (Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)) (Ad D.host.F) x y) ∧ Function.Injective (embA X wt ιA) ∧ (∀ x a, hA X.B.I (incl X.B.I (X.eR a)) (embA X wt ιA x) = 0 ∧ hA X.B.I (incl X.B.I (X.fR a)) (embA X wt ιA x) = 0) ∧ (∀ x, hA X.B.I (incl X.B.I (X.zR u)) (embA X wt ιA x) = 0) ∧ ∀ (h : Hfin X u) (y : Formalism.UG.UPts (Formalism.L2.Forms.sigD D) (Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)) (Ad D.host.F)), RepF X wt ιA (h : X.B.I.Gf) y → ∀ x, X.B.I.fmat (h : X.B.I.Gf) *ᵥ embA X wt ιA x = embA X wt ιA (y.1.1 *ᵥ x) := by
  first | exact @GlobalTheory.St.G.MHat.mhat_coords | exact GlobalTheory.St.G.MHat.mhat_coords | (intros; apply GlobalTheory.St.G.MHat.mhat_coords <;> assumption)
end
section
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.PoincareInHH.Cut
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
namespace Formalism.L2.SG.Pf.Level
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Coord
variable {D : D7} (X : HidaSetting D)
end Coord
end Formalism.L2.SG.Pf.Level
end
end
section
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.PoincareInHH.Cut
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
namespace Formalism.L2.SG.Pf.Level
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Coord
variable {D : D7} (X : HidaSetting D)
end Coord
end Formalism.L2.SG.Pf.Level
end
end
section
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.PoincareInHH.Cut
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
namespace Formalism.L2.SG.Pf.Level
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Coord
variable {D : D7} (X : HidaSetting D)
end Coord
end Formalism.L2.SG.Pf.Level
end
end
section
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.PoincareInHH.Cut
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
namespace Formalism.L2.SG.Pf.Level
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Coord
variable {D : D7} (X : HidaSetting D)
end Coord
end Formalism.L2.SG.Pf.Level
end
end
section
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.PoincareInHH.Cut
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
namespace Formalism.L2.SG.Pf.Level
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Cong
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
end Cong
end Formalism.L2.SG.Pf.Level
end
end
section
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.PoincareInHH.Cut
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
namespace Formalism.L2.SG.Pf.Level
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Cong
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
end Cong
end Formalism.L2.SG.Pf.Level
end
end
section
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.PoincareInHH.Cut
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
namespace Formalism.L2.SG.Pf.Level
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Coord
variable {D : D7} (X : HidaSetting D)
end Coord
end Formalism.L2.SG.Pf.Level
end
end
section
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.PoincareInHH.Cut
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
namespace Formalism.L2.SG.Pf.Level
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Coord
variable {D : D7} (X : HidaSetting D)
end Coord
end Formalism.L2.SG.Pf.Level
end
end
section
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.PoincareInHH.Cut
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
namespace Formalism.L2.SG.Pf.Level
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Coord
variable {D : D7} (X : HidaSetting D)
end Coord
end Formalism.L2.SG.Pf.Level
end
end
section
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.PoincareInHH.Cut
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
namespace Formalism.L2.SG.Pf.Level
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Proj
variable {D : D7} (X : HidaSetting D)
end Proj
end Formalism.L2.SG.Pf.Level
end
end
section
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.PoincareInHH.Cut
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
namespace Formalism.L2.SG.Pf.Level
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Proj
variable {D : D7} (X : HidaSetting D)
end Proj
end Formalism.L2.SG.Pf.Level
end
end
section
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.PoincareInHH.Cut
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
namespace Formalism.L2.SG.Pf.Level
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Proj
variable {D : D7} (X : HidaSetting D)
end Proj
end Formalism.L2.SG.Pf.Level
end
end
section
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.PoincareInHH.Cut
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
namespace Formalism.L2.SG.Pf.Level
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Proj
variable {D : D7} (X : HidaSetting D)
end Proj
end Formalism.L2.SG.Pf.Level
end
end
section
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.PoincareInHH.Cut
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
namespace Formalism.L2.SG.Pf.Level
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Proj
variable {D : D7} (X : HidaSetting D)
end Proj
end Formalism.L2.SG.Pf.Level
end
end
section
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.PoincareInHH.Cut
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
namespace Formalism.L2.SG.Pf.Level
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Proj
variable {D : D7} (X : HidaSetting D)
end Proj
end Formalism.L2.SG.Pf.Level
end
end
section
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.PoincareInHH.Cut
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
namespace Formalism.L2.SG.Pf.Level
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Proj
variable {D : D7} (X : HidaSetting D)
end Proj
end Formalism.L2.SG.Pf.Level
end
end
section
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.PoincareInHH.Cut
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
namespace Formalism.L2.SG.Pf.Level
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Coord
variable {D : D7} (X : HidaSetting D)
end Coord
end Formalism.L2.SG.Pf.Level
end
end
section
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.PoincareInHH.Cut
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
namespace Formalism.L2.SG.Pf.Level
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Coord
variable {D : D7} (X : HidaSetting D)
end Coord
end Formalism.L2.SG.Pf.Level
end
end
section
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.PoincareInHH.Cut
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
namespace Formalism.L2.SG.Pf.Level
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Coord
variable {D : D7} (X : HidaSetting D)
end Coord
end Formalism.L2.SG.Pf.Level
end
end
section
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.PoincareInHH.Cut
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
namespace Formalism.L2.SG.Pf.Level
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Coord
variable {D : D7} (X : HidaSetting D)
end Coord
end Formalism.L2.SG.Pf.Level
end
end
section
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.PoincareInHH.Cut
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
namespace Formalism.L2.SG.Pf.Level
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Coord
variable {D : D7} (X : HidaSetting D)
end Coord
end Formalism.L2.SG.Pf.Level
end
end
section
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.PoincareInHH.Cut
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
namespace Formalism.L2.SG.Pf.Level
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Coord
variable {D : D7} (X : HidaSetting D)
end Coord
end Formalism.L2.SG.Pf.Level
end
end
section
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.PoincareInHH.Cut
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
namespace Formalism.L2.SG.Pf.Level
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Coord
variable {D : D7} (X : HidaSetting D)
end Coord
end Formalism.L2.SG.Pf.Level
end
end
section
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.PoincareInHH.Cut
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
namespace Formalism.L2.SG.Pf.Level
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Coord
variable {D : D7} (X : HidaSetting D)
end Coord
end Formalism.L2.SG.Pf.Level
end
end
section
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.PoincareInHH.Cut
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
namespace Formalism.L2.SG.Pf.Level
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Coord
variable {D : D7} (X : HidaSetting D)
end Coord
end Formalism.L2.SG.Pf.Level
end
end
section
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.PoincareInHH.Cut
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
namespace Formalism.L2.SG.Pf.Level
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Coord
variable {D : D7} (X : HidaSetting D)
end Coord
end Formalism.L2.SG.Pf.Level
end
end
section
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.St.G.Proj
section Helpers
open Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.Pf.Level Formalism.L2.SG.Pf
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
theorem T_pc_Lf (y : VA X.B.I) (hy : y ∈ X.B.I.Lf) :
    (((D.mem u).A.T : ℕ) : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • pc X u y ∈ X.B.I.Lf := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x, rfl⟩ := hy
    show (((D.mem u).A.T : ℕ) : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • pc X u (incl X.B.I x) ∈ X.B.I.Lf
    rw [T_smul_pc]
    refine add_mem (natsmul_mem X _ (prA_Lf X _ (incl_mem_Lf X _ x.2))) ?_
    obtain ⟨a, ha⟩ := hE_z_int X u x.2
    rw [hA_incl, show Formalism.UG.hform (starRingEnd X.B.I.E) X.B.I.J (X.zR u) (x : Fin X.B.I.n → X.B.I.E) = hE X (X.zR u) x from rfl,
      ← ha, ← incl_smul]
    refine incl_mem_Lf X _ ?_
    have := X.B.I.L.smul_mem a (zR_mem X u)
    rwa [← IsScalarTower.algebraMap_smul X.B.I.E a] at this
  | zero => simp
  | add y z _ _ hy hz => rw [map_add, smul_add]; exact add_mem hy hz
  | smul c y _ hy =>
    rw [Subring.smul_def, map_smul, smul_comm]
    exact X.B.I.Lf.smul_mem c hy
end Helpers
end GlobalTheory.St.G.Proj
end
end
section
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.PoincareInHH.Cut
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
namespace Formalism.L2.SG.Pf.Level
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Cong
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
end Cong
end Formalism.L2.SG.Pf.Level
end
end
section
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.St.G.Proj
section Helpers
open Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.Pf.Level Formalism.L2.SG.Pf
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
theorem T_sub_mem (hT : (D.mem u).A.T ≡ 1 [MOD X.B.g]) {y : VA X.B.I} (hy : y ∈ X.B.I.Lf) :
    (((D.mem u).A.T : ℕ) : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • y - y ∈ mL X.B.I X.B.g := by
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd.1 hT.symm)
  have hg : (X.B.g : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • y ∈ mL X.B.I X.B.g := unitaryCongruence.smul_mem_mL X.B.I hy
  have e : (((D.mem u).A.T : ℕ) : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • y - y =
      k • ((X.B.g : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • y) := by
    rw [natsmul_eq, natsmul_eq, ← natCast_zsmul, ← natCast_zsmul y X.B.g, smul_smul, mul_comm k, ← hk, sub_smul, Nat.cast_one, one_smul]
  rw [e]
  exact zsmul_mem hg k
end Helpers
end GlobalTheory.St.G.Proj
end
end
section
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.St.G.Proj
section Helpers
open Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.Pf.Level Formalism.L2.SG.Pf
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
theorem inAt_natsmul (t : ℕ) {x : VA X.B.I} (hx : InAt X.B.I X.B.g X.B.g x) :
    InAt X.B.I X.B.g X.B.g ((t : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • x) := by
  obtain ⟨c, hc, hcx⟩ := hx
  exact ⟨c, hc, by rw [smul_comm]; exact natsmul_mem X _ hcx⟩
end Helpers
end GlobalTheory.St.G.Proj
end
end
section
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.St.G.Proj
section Helpers
open Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.Pf.Level Formalism.L2.SG.Pf
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
theorem T_pc_sub_mem (hT : (D.mem u).A.T ≡ 1 [MOD X.B.g]) {y : VA X.B.I} (hy : y ∈ X.B.I.Lf)
    (hef : ∀ a, InAt X.B.I X.B.g X.B.g (hA X.B.I (incl X.B.I (X.eR a)) y • incl X.B.I (X.fR a)) ∧
      InAt X.B.I X.B.g X.B.g (hA X.B.I (incl X.B.I (X.fR a)) y • incl X.B.I (X.eR a)))
    (hz : InAt X.B.I X.B.g X.B.g (hA X.B.I (incl X.B.I (X.zR u)) y • incl X.B.I (X.zR u))) :
    (((D.mem u).A.T : ℕ) : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • pc X u y - y ∈ mL X.B.I X.B.g := by
  have hW : (((D.mem u).A.T : ℕ) : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • pc X u y - y ∈ X.B.I.Lf :=
    sub_mem (T_pc_Lf X u y hy) hy
  have e : (((D.mem u).A.T : ℕ) : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • pc X u y - y =
      ((((D.mem u).A.T : ℕ) : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • y - y) +
      (-((((D.mem u).A.T : ℕ) : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) •
          ∑ a, hA X.B.I (incl X.B.I (X.fR a)) y • incl X.B.I (X.eR a)) +
        (-((((D.mem u).A.T : ℕ) : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) •
          ∑ a, hA X.B.I (incl X.B.I (X.eR a)) y • incl X.B.I (X.fR a)) +
        hA X.B.I (incl X.B.I (X.zR u)) y • incl X.B.I (X.zR u))) := by
    rw [T_smul_pc, prA_apply, smul_sub, smul_sub]
    abel
  have hin : InAt X.B.I X.B.g X.B.g
      ((((D.mem u).A.T : ℕ) : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • pc X u y - y) := by
    rw [e]
    exact inAt_add X (inAt_of_mem X (T_sub_mem X u hT hy))
      (inAt_add X (inAt_neg X (inAt_natsmul X _ (inAt_sum X _ _ fun a _ => (hef a).2)))
        (inAt_add X (inAt_neg X (inAt_natsmul X _ (inAt_sum X _ _ fun a _ => (hef a).1))) hz))
  obtain ⟨m, hm, hmW⟩ := hin
  exact bez_vec X (mL X.B.I X.B.g) le_rfl hW hm hmW
end Helpers
end GlobalTheory.St.G.Proj
end
end
section
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.St.G.Proj
section Helpers
open Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.Pf.Level Formalism.L2.SG.Pf
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
theorem orthogonalProjection_anisotropic_eq_zero : pc X u (incl X.B.I (X.zR u)) = 0 := by
  rw [pc_apply, prA_fix X _ (adelicHermitian_hyperbolicE_anisotropic_eq_zero X u) (adelicHermitian_hyperbolicF_anisotropic_eq_zero X u), adelicHermitian_anisotropic_self_eq_neg_norm, smul_smul, neg_mul, T_mul_tInv]
  simp
end Helpers
end GlobalTheory.St.G.Proj
end
end
section
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem GlobalTheory.St.G.g_proj : ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V) (ιA : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F ≃+* D.host.E ⊗[D.host.F] Ad D.host.F), WittX X u wt → IsAdeleIso X ιA → ∃ (c : ℕ) (p : VA X.B.I →ₗ[X.B.I.E ⊗[X.B.I.F] Af X.B.I.F] VA X.B.I), c ≡ 1 [MOD X.B.g] ∧ (∀ y, ∃ x, p y = embA X wt ιA x) ∧ (∀ x, p (embA X wt ιA x) = embA X wt ιA x) ∧ (∀ y ∈ X.B.I.Lf, (c : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • p y ∈ X.B.I.Lf) ∧ (∀ a, p (incl X.B.I (X.eR a)) = 0 ∧ p (incl X.B.I (X.fR a)) = 0) ∧ p (incl X.B.I (X.zR u)) = 0 ∧ ∀ y ∈ X.B.I.Lf, (∀ a, InAt X.B.I X.B.g X.B.g (hA X.B.I (incl X.B.I (X.eR a)) y • incl X.B.I (X.fR a)) ∧ InAt X.B.I X.B.g X.B.g (hA X.B.I (incl X.B.I (X.fR a)) y • incl X.B.I (X.eR a))) → InAt X.B.I X.B.g X.B.g (hA X.B.I (incl X.B.I (X.zR u)) y • incl X.B.I (X.zR u)) → (c : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • p y - y ∈ mL X.B.I X.B.g := by
  intro D X u wt ιA hW hI
  obtain ⟨Q, Qi, G', hQ, -, hq, he, hf, hz, -, -⟩ := GlobalTheory.T.columnWittFrame_basis_blockGram D X u wt hW
  obtain ⟨-, -, -, hef, hzq, -⟩ := GlobalTheory.T.adelicColumnLattice_eq_spanPart_transportedFrame D X u wt ιA hW hI
  have hfix : ∀ x, Proj.pc X u (embA X wt ιA x) = embA X wt ιA x := fun x => by
    rw [Proj.pc_apply, Formalism.L2.SG.Pf.Level.prA_fix X _ (fun a => (hef x a).1) (fun a => (hef x a).2), hzq]
    simp
  have hT : (D.mem u).A.T ≡ 1 [MOD X.B.g] := by
    rw [X.g_eq]
    exact D.T_modEq_of_dvd u (dvd_trans (dvd_pow_self _ two_ne_zero) D.gg_dvd_modT)
  refine ⟨(D.mem u).A.T, Proj.pc X u, hT, ?_, hfix, Proj.T_pc_Lf X u,
    fun a => ⟨Proj.pc_e X u a, Proj.pc_f X u a⟩, Proj.orthogonalProjection_anisotropic_eq_zero X u, ?_⟩
  · intro y
    obtain ⟨w, s, t, r, rfl⟩ := Proj.frame_expand X u wt Q Qi hQ hq he hf hz y
    refine ⟨fun j => ιA (w j), ?_⟩
    have hqj : ∀ j, Proj.pc X u (qA X wt j) = qA X wt j := fun j => by
      have h := hfix (Pi.single j 1)
      have e : embA X wt ιA (Pi.single j 1) = qA X wt j := by
        simp [embA, Pi.single_apply]
      rwa [e] at h
    simp only [map_add, map_sum, map_smul, Proj.pc_e, Proj.pc_f, Proj.orthogonalProjection_anisotropic_eq_zero, hqj, smul_zero,
      Finset.sum_const_zero, add_zero]
    simp [embA]
  · intro y hy h1 h2
    exact Proj.T_pc_sub_mem X u hT hy h1 h2
end
end
section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.exists_coprime_projection_adelic_lattice_into_columns : ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V) (ιA : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F ≃+* D.host.E ⊗[D.host.F] Ad D.host.F), WittX X u wt → IsAdeleIso X ιA → ∃ (c : ℕ) (p : VA X.B.I →ₗ[X.B.I.E ⊗[X.B.I.F] Af X.B.I.F] VA X.B.I), c ≡ 1 [MOD X.B.g] ∧ (∀ y, ∃ x, p y = embA X wt ιA x) ∧ (∀ x, p (embA X wt ιA x) = embA X wt ιA x) ∧ (∀ y ∈ X.B.I.Lf, (c : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • p y ∈ X.B.I.Lf) ∧ (∀ a, p (incl X.B.I (X.eR a)) = 0 ∧ p (incl X.B.I (X.fR a)) = 0) ∧ p (incl X.B.I (X.zR u)) = 0 ∧ ∀ y ∈ X.B.I.Lf, (∀ a, InAt X.B.I X.B.g X.B.g (hA X.B.I (incl X.B.I (X.eR a)) y • incl X.B.I (X.fR a)) ∧ InAt X.B.I X.B.g X.B.g (hA X.B.I (incl X.B.I (X.fR a)) y • incl X.B.I (X.eR a))) → InAt X.B.I X.B.g X.B.g (hA X.B.I (incl X.B.I (X.zR u)) y • incl X.B.I (X.zR u)) → (c : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • p y - y ∈ mL X.B.I X.B.g := by
  first | exact @GlobalTheory.St.G.g_proj | exact GlobalTheory.St.G.g_proj | (intros; apply GlobalTheory.St.G.g_proj <;> assumption)
end
section
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.St.G.ColLevel
theorem level_link : ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V) (ιA : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F ≃+* D.host.E ⊗[D.host.F] Ad D.host.F), WittX X u wt → IsAdeleIso X ιA → ∀ (hK : X.LevelSubgroupCharacter) (Fr : FrQ D wt), FrLink X u wt ιA Fr → ∀ (h : Hfin X u) (y : Formalism.UG.UPts (Formalism.L2.Forms.sigD D) (Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)) (Ad D.host.F)), RepF X wt ιA (h : X.B.I.Gf) y → (h ∈ Ku X u hK ↔ Fr.InK y.1) := by
  intro D X u wt ιA hW hι hK Fr hL h y hR
  obtain ⟨hΛ, -, hinj, -, -, hrepA⟩ := GlobalTheory.T.adelicColumnLattice_eq_spanPart_transportedFrame D X u wt ιA hW hι
  have hrep := hrepA h y hR
  obtain ⟨c, p, hc, himg, hfix, hpL, hpe, -, -⟩ := GlobalTheory.T.exists_coprime_projection_adelic_lattice_into_columns D X u wt ιA hW hι
  have hst := GlobalTheory.T.columns_group_fixes_adelic_lattice_iff_columns_lattice D X u wt ιA hW hι h y hR
  have hcop : Nat.Coprime c X.B.g := by
    have := hc.gcd_eq
    simpa [Nat.Coprime] using this
  have hxK : X.xu u ∈ X.B.I.Kset := X.xu_K u
  have hG : ∀ (S : Set (Fin (D.R.N 0) → D.host.E ⊗[D.host.F] Ad D.host.F)) x,
      InModL (hat D.host.F (Mq wt)) (D.host.g 0 * D.host.g 1) S x ↔
        InModL (hat D.host.F (Mq wt)) X.B.g S x := by
    intro S x; rw [X.g_eq]
  have hh : ∀ t ∈ fixSet X u, X.B.I.fmat (h : X.B.I.Gf) *ᵥ incl X.B.I t = incl X.B.I t := h.2
  constructor
  · intro hk
    have hk' : (X.xu u)⁻¹ * (h : X.B.I.Gf) * X.xu u ∈ X.K2 := hk
    obtain ⟨hκ, -, -, h3⟩ := hk'
    have hhK : (h : X.B.I.Gf) ∈ X.B.I.Kset := by
      have e : (h : X.B.I.Gf) = X.xu u * ((X.xu u)⁻¹ * (h : X.B.I.Gf) * X.xu u) * (X.xu u)⁻¹ := by group
      rw [e]
      exact Kset_mul (Kset_mul hxK hκ) (Kset_inv hxK)
    obtain ⟨hs1, hs2⟩ := hst.1 hhK
    refine ⟨hs1, hs2, fun i => (hG _ _).2 ?_⟩
    exact third_fwd hι hL hΛ hinj hcop himg hfix hpL (fun a => (hpe a).1) hhK hrep
      (fun x hx => (hs1 x).1 hx) i (h3 i)
  · rintro ⟨hs1, hs2, hs3⟩
    have hhK : (h : X.B.I.Gf) ∈ X.B.I.Kset := hst.2 ⟨hs1, hs2⟩
    have hκ : (X.xu u)⁻¹ * (h : X.B.I.Gf) * X.xu u ∈ X.B.I.Kset :=
      Kset_mul (Kset_mul (Kset_inv hxK) hhK) hxK
    have hgoal : (X.xu u)⁻¹ * (h : X.B.I.Gf) * X.xu u ∈ X.K2 := by
      refine ⟨hκ, fun a => ?_, ?_, fun i => ?_⟩
      · have hfe : X.B.I.fmat (X.xu u) *ᵥ incl X.B.I (X.eR a) = incl X.B.I (X.eR a) := (X.xu_fix u a).1
        have hfi : X.B.I.fmat (X.xu u)⁻¹ *ᵥ incl X.B.I (X.eR a) = incl X.B.I (X.eR a) := by
          conv_lhs => rw [← hfe]
          rw [Matrix.mulVec_mulVec, fmat_inv_mul, Matrix.one_mulVec]
        have hf := conj_fix (X.xu u) (h : X.B.I.Gf) (hh (X.eR a) (Or.inl (Or.inl ⟨a, rfl⟩)))
        rw [hfi] at hf
        exact Submodule.mem_sup_right (fix_cong hκ hf (X.vectorsInLattice.1 a).1 (X.basisApprox a).1)
      · have hf := conj_fix (X.xu u) (h : X.B.I.Gf) (hh (X.zR u) (Or.inr rfl))
        obtain ⟨cz, hcz, hm⟩ := X.xu_z u
        refine Submodule.mem_sup_right (fix_cong hκ hf X.vectorsInLattice.2.1 ⟨cz, hcz, ?_⟩)
        rw [← neg_sub, smul_neg]
        exact Submodule.neg_mem _ hm
      · exact third_bwd hι hL hΛ hhK hrep i ((hG _ _).1 (hs3 i))
    exact hgoal
end GlobalTheory.St.G.ColLevel
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V) (ιA : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F ≃+* D.host.E ⊗[D.host.F] Ad D.host.F), WittX X u wt → IsAdeleIso X ιA → ∀ (hK : X.LevelSubgroupCharacter) (Fr : FrQ D wt), FrLink X u wt ιA Fr → ∀ (h : Hfin X u) (y : Formalism.UG.UPts (Formalism.L2.Forms.sigD D) (Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)) (Ad D.host.F)), RepF X wt ιA (h : X.B.I.Gf) y → (h ∈ Ku X u hK ↔ Fr.InK y.1) := by
  first | exact @GlobalTheory.St.G.ColLevel.level_link | exact GlobalTheory.St.G.ColLevel.level_link | (intros; apply GlobalTheory.St.G.ColLevel.level_link <;> assumption)
