-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.LeviSmoothness.besselOf.dens_bessel_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:47:56.517736+00:00
-- url     : https://prove2.me/submissions/6481f1e0-1668-44cb-8e1a-17fc899b70b1

import Definitions.hex_db.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_FixK
import Definitions.hex_41.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_ColumnAlgebra_PiColElAdd
import Definitions.hex_fb.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormalizedAbsCharacterization
import Definitions.hex_86.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterAnnihilatorIntegerLatticeStatement
import Definitions.hex_e9.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsScaledNontrivialCharacterStatement
import Definitions.hex_d6.hex_b6.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_BesselEstimates_ValLtOneOfNabs
import Theorems.hex_64.hex_97.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_besselOf_bessel_finite
import Theorems.hex_cf.hex_5e.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_besselOf_isLat_sup
import Theorems.hex_72.hex_bb.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_besselOf_val_lt_one_of_nabs
import Theorems.hex_bb.hex_1c.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_besselOf_isLat_Mz
import Theorems.hex_9a.hex_45.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_besselOf_smul_mem_Mz
import Theorems.hex_68.hex_32.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_besselOf_exists_sep
import Theorems.hex_d3.hex_25.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_besselOf_B_smul_smul
import Theorems.hex_83.hex_65.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_besselOf_B_colEl
import Theorems.hex_59.hex_f6.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_besselOf_B_scal
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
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
import Theorems.hex_b9.hex_47.Thm_PositivityTheory_RgUd_Form_ColumnElementGluing_avg_eigen
import Theorems.hex_86.hex_17.Thm_PositivityTheory_RgUd_Form_ColumnElementGluing_conj_circle_mul_self
import Theorems.hex_ff.hex_3f.Thm_PositivityTheory_RgUd_Form_ColumnElementGluing_continuous_blkAt
import Theorems.hex_72.hex_20.Thm_PositivityTheory_RgUd_Form_ColumnElementGluing_scalAt_comm_blkAt
import Theorems.hex_6c.hex_70.Thm_PositivityTheory_RgUd_Form_ColumnElementGluing_scalAt_conj_colEl
import Theorems.hex_48.hex_9e.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_alg_B_colEl
import Theorems.hex_77.hex_82.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_alg_avg_selfadj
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
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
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



set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir ValuativeRel
open scoped Pointwise
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.LeviSmoothness PositivityTheory.RgUd.Form.LeviSmoothness.besselOf
open PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.ColumnElementGluing PositivityTheory.RgUd.Form.LeviSmoothness
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {ψ : AddChar k Circle} {m N : ℕ} {h : m + 2 ≤ N} {V : Type} [AddCommGroup V] [Module ℂ V]
  {π : Representation ℂ (GL (Fin N) k) V} {s : ℝ} {B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}
namespace PositivityTheory.RgUd.Form.LeviSmoothness.besselOf
theorem _root_.solution (hB : Lv ψ h π s B)
    (hstab : ∀ (K : Subgroup (GL (Fin (m + 1)) k)), IsOpen (K : Set (GL (Fin (m + 1)) k)) →
      ∀ {A₀ : AddSubgroup (Fin (m + 1) → k)}, IsLat A₀ →
      ∃ A₁, IsLat A₁ ∧ A₀ ≤ A₁ ∧ ∀ v w, FixK (by omega) π K v → FixK (by omega) π K w → ∀ A, IsLat A → A₁ ≤ A →
        ((A₀.relIndex A : ℕ) : ℂ) * B (avg ψ h π (xi0 k m) A v) w =
          ((A₀.relIndex A₁ : ℕ) : ℂ) * B (avg ψ h π (xi0 k m) A₁ v) w) {A₀ : AddSubgroup (Fin (m + 1) → k)} (hA₀ : IsLat A₀)
    {B' : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hD : IsDens ψ h π A₀ B B') (z : kˣ) (hz : nabs k z < 1) (v : V) :
    Summable fun i : ℕ => nabs k z ^ (-((i : ℝ) * (m + 1) * s)) *
      (B' (π (scalAt k (m + 1) N (by omega) (z ^ i)) v) (π (scalAt k (m + 1) N (by omega) (z ^ i)) v)).re := by
  have h1 : m + 1 ≤ N := by omega
  let S : Subgroup (GL (Fin N) k) :=
    { carrier := {g | π g v = v}
      mul_mem' := fun {a b} (ha : π a v = v) (hb : π b v = v) =>
        show π (a * b) v = v by rw [map_mul, Module.End.mul_apply, hb, ha]
      one_mem' := show π 1 v = v by rw [map_one, Module.End.one_apply]
      inv_mem' := fun {a} (ha : π a v = v) => show π a⁻¹ v = v by
        conv_lhs => rw [← ha]
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] }
  let K : Subgroup (GL (Fin (m + 1)) k) := S.comap (blkAt k (m + 1) N h1)
  have hK : IsOpen (K : Set (GL (Fin (m + 1)) k)) := (hB.smooth v).preimage (ColumnElementGluing.continuous_blkAt (m + 1) N h1)
  have hvK : FixK h1 π K v := fun g hg => hg
  obtain ⟨A₁, hA₁, -, hst⟩ := hstab K hK hA₀
  have hzv : valuation k (z : k) < 1 := val_lt_one_of_nabs hz
  obtain ⟨d, hd, hdM⟩ := exists_sep hB.cont hB.ne m hzv
  have hM : IsLat (Mz ψ m (z : k)) := isLat_Mz hB.cont hB.ne m z.ne_zero
  let A : AddSubgroup (Fin (m + 1) → k) := A₁ ⊔ Mz ψ m (z : k)
  have hA : IsLat A := isLat_sup hA₁ hM
  have h1A : A₁ ≤ A := le_sup_left
  have hMA : Mz ψ m (z : k) ≤ A := le_sup_right
  have hzO : (z : k) ∈ 𝒪[k] := (Valuation.mem_integer_iff _ _).2 hzv.le
  let σ : ℕ → GL (Fin N) k := fun i => scalAt k (m + 1) N h1 (z ^ i)
  have hfix : ∀ i, FixK h1 π K (π (σ i) v) := by
    intro i g hg
    show π (blkAt k (m + 1) N h1 g) (π (scalAt k (m + 1) N h1 (z ^ i)) v) = π (scalAt k (m + 1) N h1 (z ^ i)) v
    rw [← Module.End.mul_apply, ← map_mul, ← ColumnElementGluing.scalAt_comm_blkAt h1 (z ^ i) g, map_mul, Module.End.mul_apply,
      hvK g hg]
  let a : ℕ → V := fun i => avg ψ h π (xi0 k m) A (π (σ i) v)
  have hval : ∀ i, B' (π (σ i) v) (π (σ i) v) = ((A₀.relIndex A : ℕ) : ℂ) * B (a i) (π (σ i) v) := by
    intro i
    obtain ⟨A₂, hA₂, -, hv2⟩ := hD (π (σ i) v) (π (σ i) v)
    have hA3 : IsLat (A ⊔ A₂) := isLat_sup hA hA₂
    rw [hv2 (A ⊔ A₂) hA3 le_sup_right, hst _ _ (hfix i) (hfix i) (A ⊔ A₂) hA3 (h1A.trans le_sup_left),
      ← hst _ _ (hfix i) (hfix i) A hA h1A]
  let u : ℕ → V := fun i => π (σ i)⁻¹ (a i)
  have hσu : ∀ i, π (σ i) (u i) = a i := fun i => by
    show π (σ i) (π (σ i)⁻¹ (a i)) = a i
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  have hsc : ∀ i (x y : V), B (π (σ i) x) (π (σ i) y) = ((nabs k z ^ ((i : ℝ) * (m + 1) * s) : ℝ) : ℂ) * B x y :=
    fun i x y => B_scal hB z i x y
  have hcpos : ∀ i : ℕ, 0 < nabs k z ^ ((i : ℝ) * (m + 1) * s) := fun i => Real.rpow_pos_of_pos (nabs_pos' k z) _
  have hself : ∀ i, B (u i) v = B (u i) (u i) := by
    intro i
    have e : B (a i) (π (σ i) v) = B (a i) (avg ψ h π (xi0 k m) A (π (σ i) v)) :=
      alg.avg_selfadj hB (xi0 k m) hA (π (σ i) v) (π (σ i) v)
    change B (a i) (π (σ i) v) = B (a i) (a i) at e
    rw [← hσu i, hsc, hsc] at e
    exact mul_left_cancel₀ (by exact_mod_cast (hcpos i).ne') e
  have heig : ∀ i (y : Fin (m + 1) → k), ((z ^ i : kˣ) : k) • y ∈ A →
      π (colEl k m N h y) (u i) = ((ψ (xi0 k m ⬝ᵥ ((z ^ i : kˣ) : k) • y) : Circle) : ℂ) • u i := by
    intro i y hy
    show π (colEl k m N h y) (π (σ i)⁻¹ (a i)) = _ • π (σ i)⁻¹ (a i)
    have hc := ColumnElementGluing.scalAt_conj_colEl h (z ^ i) y
    have hc' : colEl k m N h y * (σ i)⁻¹ = (σ i)⁻¹ * colEl k m N h (((z ^ i : kˣ) : k) • y) := by
      show colEl k m N h y * (scalAt k (m + 1) N h1 (z ^ i))⁻¹ =
        (scalAt k (m + 1) N h1 (z ^ i))⁻¹ * colEl k m N h (((z ^ i : kˣ) : k) • y)
      rw [← hc]; group
    rw [← Module.End.mul_apply, ← map_mul, hc', map_mul, Module.End.mul_apply]
    have e := ColumnElementGluing.avg_eigen ψ h π hB.cont hB.smooth (xi0 k m) A hA (π (σ i) v) _ hy
    change π (colEl k m N h (((z ^ i : kˣ) : k) • y)) (a i) = _ at e
    rw [e, map_smul]
  have horth0 : ∀ i j, i < j → B (u i) (u j) = 0 := by
    intro i j hij
    obtain ⟨l, rfl⟩ : ∃ l, j = i + (l + 1) := ⟨j - i - 1, by omega⟩
    have hzl : valuation k ((z : k) ^ (l + 1)) < 1 := by
      rw [map_pow]; exact pow_lt_one₀ zero_le hzv (by omega)
    have h1z : valuation k (1 - (z : k) ^ (l + 1)) = 1 := Valuation.map_one_sub_of_lt _ hzl
    have h1z0 : (1 - (z : k) ^ (l + 1)) ≠ 0 := by
      intro e; rw [e, map_zero] at h1z; exact zero_ne_one h1z
    let c : k := (1 - (z : k) ^ (l + 1))⁻¹
    have hcO : c ∈ 𝒪[k] := (Valuation.mem_integer_iff _ _).2 (by simp only [c, map_inv₀, h1z, inv_one]; exact le_rfl)
    let w : Fin (m + 1) → k := Pi.single (Fin.last m) (c * d)
    have hwM : w ∈ Mz ψ m (z : k) := hdM c hcO
    let y : Fin (m + 1) → k := (((z ^ i)⁻¹ : kˣ) : k) • w
    have hy1 : ((z ^ i : kˣ) : k) • y = w := by
      simp only [y, smul_smul, Units.mul_inv, one_smul]
    have hy2 : ((z ^ (i + (l + 1)) : kˣ) : k) • y = ((z : k) ^ (l + 1)) • w := by
      simp only [y, smul_smul]
      congr 1
      push_cast
      rw [pow_add, mul_assoc, mul_comm ((z : k) ^ (l + 1)), ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ z.ne_zero),
        one_mul]
    have e1 := heig i y (hy1 ▸ hMA hwM)
    have e2 := heig (i + (l + 1)) y (hy2 ▸ hMA (smul_mem_Mz (pow_mem hzO _) hwM))
    rw [hy1] at e1
    rw [hy2] at e2
    have hinv := B_colEl hB y (u i) (u (i + (l + 1)))
    rw [e1, e2, B_smul_smul] at hinv
    have hxw : xi0 k m ⬝ᵥ w = c * d := by simp [w, xi0]
    have hxw2 : xi0 k m ⬝ᵥ ((z : k) ^ (l + 1)) • w = (z : k) ^ (l + 1) * (c * d) := by
      rw [dotProduct_smul, hxw, smul_eq_mul]
    rw [hxw, hxw2] at hinv
    have hsplit : c * d = (z : k) ^ (l + 1) * (c * d) + d := by
      have : c * (1 - (z : k) ^ (l + 1)) = 1 := inv_mul_cancel₀ h1z0
      linear_combination d * this
    set β : Circle := ψ ((z : k) ^ (l + 1) * (c * d))
    have hα : ((ψ (c * d) : Circle) : ℂ) = (β : ℂ) * ((ψ d : Circle) : ℂ) := by
      rw [hsplit, AddChar.map_add_eq_mul]; push_cast; rfl
    rw [hα] at hinv
    have hb1 : starRingEnd ℂ (β : ℂ) * (β : ℂ) = 1 := ColumnElementGluing.conj_circle_mul_self β
    have hd1 : ((ψ d : Circle) : ℂ) ≠ 1 := fun e => hd (Subtype.ext (by simpa using e))
    have : ((ψ d : Circle) : ℂ) * B (u i) (u (i + (l + 1))) = B (u i) (u (i + (l + 1))) := by
      linear_combination hinv - (((ψ d : Circle) : ℂ) * B (u i) (u (i + (l + 1)))) * hb1
    have : (((ψ d : Circle) : ℂ) - 1) * B (u i) (u (i + (l + 1))) = 0 := by linear_combination this
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hd1)
  have horth : ∀ i j, i ≠ j → B (u i) (u j) = 0 := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hl | hl
    · exact horth0 i j hl
    · rw [hB.psd.1 (u j) (u i), horth0 j i hl, map_zero]
  have hterm : ∀ i : ℕ, nabs k z ^ (-((i : ℝ) * (m + 1) * s)) * (B' (π (σ i) v) (π (σ i) v)).re =
      (A₀.relIndex A : ℝ) * (B (u i) (u i)).re := by
    intro i
    rw [hval i, ← hσu i, hsc i, hself i]
    rw [show ((A₀.relIndex A : ℕ) : ℂ) * (((nabs k z ^ ((i : ℝ) * (m + 1) * s) : ℝ) : ℂ) * B (u i) (u i)) =
      (((A₀.relIndex A : ℝ) * nabs k z ^ ((i : ℝ) * (m + 1) * s) : ℝ) : ℂ) * B (u i) (u i) by push_cast; ring]
    rw [Complex.re_ofReal_mul, Real.rpow_neg (nabs_pos' k z).le]
    have := (hcpos i).ne'
    field_simp
  refine summable_of_sum_range_le (c := (A₀.relIndex A : ℝ) * (B v v).re) (fun i => ?_) (fun I => ?_)
  · exact le_of_le_of_eq (mul_nonneg (Nat.cast_nonneg _) (hB.psd.2 _)) (hterm i).symm
  · calc ∑ i ∈ Finset.range I, nabs k z ^ (-((i : ℝ) * (m + 1) * s)) *
          (B' (π (σ i) v) (π (σ i) v)).re
        = ∑ i ∈ Finset.range I, (A₀.relIndex A : ℝ) * (B (u i) (u i)).re := Finset.sum_congr rfl fun i _ => hterm i
      _ = (A₀.relIndex A : ℝ) * ∑ i ∈ Finset.range I, (B (u i) (u i)).re := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (bessel_finite B hB.psd u v hself horth I) (Nat.cast_nonneg _)
end PositivityTheory.RgUd.Form.LeviSmoothness.besselOf
