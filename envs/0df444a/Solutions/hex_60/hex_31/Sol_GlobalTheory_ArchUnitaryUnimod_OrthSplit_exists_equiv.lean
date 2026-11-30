-- Prove2me | solution 1 for GlobalTheory.ArchUnitaryUnimod.OrthSplit.exists_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:05:46.723563+00:00
-- url     : https://prove2.me/submissions/ca44ae3f-0993-49a0-a4a0-66d59674c33f

import Mathlib
import Definitions.hex_0a.hex_66.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_AdelicUnitaryHaarMeasure
import Definitions.hex_9c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantHaarAdelicUnitaryGroupHermiti
import Definitions.hex_24.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianFormFiniteZerosOnLineCmExt
import Definitions.hex_50.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ArchimedeanUnitaryGroupStabilisersUnimodular
import Theorems.hex_fd.hex_62.Thm_GlobalTheory_ArchUnitaryUnimod_OrthSplit_form_ext
import Theorems.hex_cc.hex_29.Thm_GlobalTheory_ArchUnitaryUnimod_OrthSplit_preserves
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


section
open MeasureTheory NumberField IsDedekindDomain Matrix Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicUnimod
  GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryHaarMeasure
open Formalism.UG (UJ cT cT_mul)
open scoped TensorProduct NNReal
noncomputable section
namespace GlobalTheory.ArchUnitaryUnimod
section Blocks
variable {A : Type} [CommRing A] {n m k : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Fintype k] [DecidableEq k] {σ : A →+* A} {J : Matrix n n A}
  {B : Matrix n m A} {C : Matrix m n A} {X : Matrix n k A} {Y : Matrix k n A}
private theorem cT_one_global_interpolation {p : Type} [Fintype p] [DecidableEq p] : cT σ (1 : Matrix p p A) = 1 := by
  unfold Formalism.UG.cT
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [Matrix.one_apply_ne hij, Matrix.one_apply_ne (Ne.symm hij)]
private theorem mem_UJ_iff' {p : Type} [Fintype p] [DecidableEq p] {K : Matrix p p A} {g : GL p A} :
    g ∈ UJ σ K ↔ cT σ (g : Matrix p p A) * K * g = K := Iff.rfl
end Blocks
section Points
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  (R : Type) [CommRing R] [Algebra F R] [TopologicalSpace R] [IsTopologicalRing R]
end Points
end GlobalTheory.ArchUnitaryUnimod
end
end

set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Matrix Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicUnimod
  GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryHaarMeasure
open Formalism.UG (UJ cT cT_mul)
open scoped TensorProduct NNReal
noncomputable section
open GlobalTheory GlobalTheory.ArchUnitaryUnimod
variable {A : Type} [CommRing A] {n m k : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Fintype k] [DecidableEq k] {σ : A →+* A} {J : Matrix n n A}
  {B : Matrix n m A} {C : Matrix m n A} {X : Matrix n k A} {Y : Matrix k n A}
namespace GlobalTheory.ArchUnitaryUnimod
namespace OrthSplit
theorem _root_.solution [TopologicalSpace A] [IsTopologicalRing A] (h : OrthSplit σ J B C X Y)
    (S : Subgroup (UJ σ J)) (hS : ∀ g, g ∈ S ↔ mat g * X = X) :
    Nonempty (UJ σ (cT σ B * J * B) ≃ₜ* S) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, hJ⟩ := id h
  have e1 : ∀ {p : Type} (Z : Matrix m p A), C * (B * Z) = Z := fun Z => by
    rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  have e3 : ∀ {p : Type} (Z : Matrix k p A), C * (X * Z) = 0 := fun Z => by
    rw [← Matrix.mul_assoc, h3, Matrix.zero_mul]
  have hext : ∀ g : Matrix m m A, h.ext g = B * g * C + X * Y := fun _ => rfl
  have memU : ∀ g : Matrix m m A, cT σ g * (cT σ B * J * B) * g = cT σ B * J * B →
      cT σ (h.ext g) * J * h.ext g = J := by
    intro g hg
    have e0 := h.form_ext 1
    rw [map_one] at e0
    simp only [cT_one_global_interpolation, Matrix.one_mul, Matrix.mul_one] at e0
    rw [h.form_ext g, hg, ← e0]
  have fixX : ∀ g : Matrix m m A, h.ext g * X = X := by
    intro g
    rw [hext, Matrix.add_mul, Matrix.mul_assoc (B * g) C X, h3, Matrix.mul_zero, zero_add, Matrix.mul_assoc, h5,
      Matrix.mul_one]
  have memU' : ∀ g : Matrix n n A, cT σ g * J * g = J → g * X = X →
      cT σ (C * g * B) * (cT σ B * J * B) * (C * g * B) = cT σ B * J * B := by
    intro g hg hgX
    have e := h.preserves hg hgX
    calc cT σ (C * g * B) * (cT σ B * J * B) * (C * g * B)
        = cT σ (B * (C * g * B)) * J * (B * (C * g * B)) := by rw [_root_.Formalism.UG.cT_mul σ B (C * g * B)]; simp only [Matrix.mul_assoc]
      _ = cT σ B * (cT σ g * J * g) * B := by rw [e, _root_.Formalism.UG.cT_mul]; simp only [Matrix.mul_assoc]
      _ = cT σ B * J * B := by rw [hg]
  have presU : ∀ s : S, B * (C * mat (s : UJ σ J) * B) = mat (s : UJ σ J) * B := fun s =>
    h.preserves (mem_UJ_iff'.1 (s : UJ σ J).2) ((hS _).1 s.2)
  have hsi : ∀ s : S, mat (s : UJ σ J) * mat ((s⁻¹ : S) : UJ σ J) = 1 := fun s =>
    ((s : UJ σ J) : GL n A).mul_inv
  have his : ∀ s : S, mat ((s⁻¹ : S) : UJ σ J) * mat (s : UJ σ J) = 1 := fun s =>
    ((s : UJ σ J) : GL n A).inv_mul
  let gm : S → GL m A := fun s => ⟨C * mat (s : UJ σ J) * B, C * mat ((s⁻¹ : S) : UJ σ J) * B, by
      rw [Matrix.mul_assoc (C * mat (s : UJ σ J)) B, presU s⁻¹, ← Matrix.mul_assoc, Matrix.mul_assoc C, hsi,
        Matrix.mul_one, h1], by
      rw [Matrix.mul_assoc (C * mat ((s⁻¹ : S) : UJ σ J)) B, presU s, ← Matrix.mul_assoc, Matrix.mul_assoc C, his,
        Matrix.mul_one, h1]⟩
  refine ⟨{ toFun := fun u => ⟨⟨Units.map h.ext (u : GL m A), mem_UJ_iff'.2 (by
                rw [Units.coe_map]; exact memU _ (mem_UJ_iff'.1 u.2))⟩, (hS _).2 (by
                show (Units.map h.ext (u : GL m A) : Matrix n n A) * X = X
                rw [Units.coe_map]; exact fixX _)⟩
            invFun := fun s => ⟨gm s, mem_UJ_iff'.2 (memU' _ (mem_UJ_iff'.1 (s : UJ σ J).2) ((hS _).1 s.2))⟩
            left_inv := ?_, right_inv := ?_, map_mul' := ?_, continuous_toFun := ?_, continuous_invFun := ?_ }⟩
  · intro u
    apply Subtype.ext
    apply Units.ext
    show C * (B * ((u : GL m A) : Matrix m m A) * C + X * Y) * B = ((u : GL m A) : Matrix m m A)
    simp only [Matrix.mul_add, Matrix.mul_assoc, e1, e3, h1, Matrix.mul_one, add_zero]
  · intro s
    apply Subtype.ext
    apply Subtype.ext
    apply Units.ext
    show B * (C * mat (s : UJ σ J) * B) * C + X * Y = mat (s : UJ σ J)
    calc B * (C * mat (s : UJ σ J) * B) * C + X * Y = mat (s : UJ σ J) * B * C + mat (s : UJ σ J) * X * Y := by
          rw [presU s, (hS _).1 s.2]
      _ = mat (s : UJ σ J) * (B * C + X * Y) := by simp only [Matrix.mul_add, Matrix.mul_assoc]
      _ = mat (s : UJ σ J) := by rw [h2, Matrix.mul_one]
  · intro u v
    apply Subtype.ext
    apply Subtype.ext
    apply Units.ext
    exact map_mul h.ext ((u : GL m A) : Matrix m m A) ((v : GL m A) : Matrix m m A)
  · refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    rw [Units.continuous_iff]
    have hu : Continuous fun u : UJ σ (cT σ B * J * B) => ((u : GL m A) : Matrix m m A) :=
      Units.continuous_val.comp continuous_subtype_val
    have hui : Continuous fun u : UJ σ (cT σ B * J * B) => (((u : GL m A)⁻¹ : GL m A) : Matrix m m A) :=
      Units.continuous_coe_inv.comp continuous_subtype_val
    exact ⟨((continuous_const.matrix_mul hu).matrix_mul continuous_const).add continuous_const,
      ((continuous_const.matrix_mul hui).matrix_mul continuous_const).add continuous_const⟩
  · refine Continuous.subtype_mk ?_ _
    rw [Units.continuous_iff]
    have hs : Continuous fun s : S => (((s : UJ σ J) : GL n A) : Matrix n n A) :=
      Units.continuous_val.comp (continuous_subtype_val.comp continuous_subtype_val)
    have hsi' : Continuous fun s : S => ((((s : UJ σ J) : GL n A)⁻¹ : GL n A) : Matrix n n A) :=
      Units.continuous_coe_inv.comp (continuous_subtype_val.comp continuous_subtype_val)
    exact ⟨(continuous_const.matrix_mul hs).matrix_mul continuous_const,
      (continuous_const.matrix_mul hsi').matrix_mul continuous_const⟩
end OrthSplit
end GlobalTheory.ArchUnitaryUnimod
