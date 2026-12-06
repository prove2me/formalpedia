-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Iwa.exists_selfDual
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:22:24.724516+00:00
-- url     : https://prove2.me/submissions/120f6c72-38a2-4245-9015-4f9f53ef6a35

import Definitions.hex_1d.hex_41.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_VaceigenDual
import Definitions.hex_b8.hex_71.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasFrame
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_cb.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsSubConjNotMem
import Definitions.hex_ac.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DisjointSpanPerpLat
import Definitions.hex_2f.hex_09.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedCohomology_ExistsSelfDual
import Theorems.hex_20.hex_4a.Thm_GlobalTheory_AdelicU_SelfDual_inclR_mem_intLoc
import Theorems.hex_2d.hex_d3.Thm_GlobalTheory_SelfDualLatticeCompare_trace_field
import Theorems.hex_96.hex_6e.Thm_GlobalTheory_UnramConjUnit_exists_sub_conj_notMem
import Theorems.hex_3f.hex_c1.Thm_PositivityTheory_ThK_Vac_herm_det
import Theorems.hex_f1.hex_72.Thm_PositivityTheory_ThK_Vac_sigma_sigma
import Theorems.hex_cb.hex_87.Thm_PositivityTheory_ThK_Vac_skew_det
import Theorems.hex_94.hex_2f.Thm_PositivityTheory_ThKG_Loc_Iwa_hE_smul
import Theorems.hex_d4.hex_a6.Thm_PositivityTheory_ThKG_Loc_Iwa_inD_mul
import Theorems.hex_46.hex_99.Thm_PositivityTheory_ThKG_Loc_Iwa_inD_trace
import Theorems.hex_22.hex_81.Thm_PositivityTheory_ThKG_Loc_Iwa_mem_int
import Theorems.hex_fc.hex_72.Thm_PositivityTheory_ThKG_Loc_Iwa_selfDual_of
import Theorems.hex_97.hex_dd.Thm_PositivityTheory_ThKG_Loc_Iwa_unramAt
import Theorems.hex_31.hex_ee.Thm_PositivityTheory_ThKH_Iwas_exists_gen
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.AdelicU
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
section Lattice
variable (F : Type) [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E] {n : ℕ}
variable {F}
omit [NumberField E]
end Lattice
end GlobalTheory.AdelicU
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
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Iwa
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels PositivityTheory.ThK PositivityTheory.ThKH.Iwas
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {v : Pl F}
theorem solution {B : Base F E} (hB : B.IsGood σ) {Y : Spc F E n} {r s : ℕ} (hY : Y.IsHerm σ B r s ∨ Y.IsSkew σ B r s)
    (v : Pl F) : ∃ ξ : E, ξ ≠ 0 ∧ IsHermND σ (ξ • Y.Jᵀ) ∧ IsSelfDualAt σ (ξ • Y.Jᵀ) Y.L v := by
  have hdet : ∀ ξ : E, ξ ≠ 0 → (ξ • Y.Jᵀ).det ≠ 0 := fun ξ h => by
    rw [Matrix.det_smul, Matrix.det_transpose]
    exact mul_ne_zero (pow_ne_zero _ h) (hY.elim (fun h => (Vac.herm_det h).ne_zero) fun h => (Vac.skew_det h).ne_zero)
  rcases hY with hY | hY
  · refine ⟨1, one_ne_zero, ⟨fun i j => by simp [hY.herm], hdet 1 one_ne_zero⟩,
      selfDual_of (hdet 1 one_ne_zero) hY.lat (fun y hy x hx => SelfDual.inclR_mem_intLoc v ?_) (s := 1)
        ((Ideal.ne_top_iff_one _).1 v.isPrime.ne_top) fun y hy => ?_⟩
    · rw [hE_smul, one_mul]; exact ⟨⟨_, (hY.dual y).1 hy x hx⟩, rfl⟩
    · simp only [OneMemClass.coe_one, map_one, one_smul]
      refine (hY.dual y).2 fun x hx => ?_
      obtain ⟨o, ho⟩ := hy x hx
      rw [hE_smul, one_mul] at ho
      rw [← ho]; exact o.isIntegral_coe
  · obtain ⟨t, dd, s₀, hd, hs, hsv⟩ := GlobalTheory.UnramConjUnit.exists_sub_conj_notMem hB.cm v (unramAt hB v)
    obtain ⟨δ, hδ0, hδ, hmax⟩ := exists_gen (E := F) v
    have hσ := Vac.sigma_sigma hB.cm
    have hdd : (dd : E) ≠ 0 := fun h => hsv (by
      have : (s₀ : F) = 0 := (algebraMap F E).injective (by rw [hs, h, mul_zero, map_zero])
      rw [show s₀ = 0 from Subtype.ext this]; exact zero_mem _)
    have hδE : algebraMap F E δ ≠ 0 := (map_ne_zero _).2 hδ0
    have hξ : (dd : E) / algebraMap F E δ ≠ 0 := div_ne_zero hdd hδE
    have hv0 : v.valuation F δ ≠ 0 := (Valuation.ne_zero_iff _).2 hδ0
    refine ⟨_, hξ, ⟨fun i j => ?_, hdet _ hξ⟩, selfDual_of (hdet _ hξ) hY.lat (fun y hy x hx => ?_) hsv fun y hy => ?_⟩
    · simp only [Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul, map_mul, map_div₀, AlgHom.commutes, hY.skew, hd,
        map_sub, hσ]
      ring
    · rw [hE_smul]
      have hz : InD (form σ Y.J y x) := (hY.dual y).1 hy x hx
      generalize form σ Y.J y x = z at hz
      have a1 := hmax _ (inD_trace hz t)
      have a2 := hmax _ (inD_trace hz 1)
      have e : (dd : E) / algebraMap F E δ * z = (Algebra.trace F E (t * z) / δ) • ((1 : 𝓞 E) : E) -
          (Algebra.trace F E ((1 : 𝓞 E) * z) / δ) • ((RingOfIntegers.mapRingHom (σ : E →+* E) t : 𝓞 E) : E) := by
        have : ((RingOfIntegers.mapRingHom (σ : E →+* E) t : 𝓞 E) : E) = σ t := rfl
        have o1 : ((1 : 𝓞 E) : E) = 1 := rfl
        simp only [Algebra.smul_def, map_div₀, GlobalTheory.SelfDualLatticeCompare.trace_field hB.cm, this, hd, map_mul, o1, one_mul]
        field_simp
        ring
      have key : ∀ (c : F) (o : 𝓞 E), v.valuation F c ≤ v.valuation F δ →
          inclR (Fv F v) ((c / δ) • (o : E)) ∈ intLoc F E v := fun c o hc => by
        have := tmul_mem_intLoc (mem_int (v := v) (t := c / δ) (by rw [map_div₀]; exact div_le_one_of_le₀ hc zero_le)) o
        convert this using 1
        change (1 : Fv F v) ⊗ₜ[F] ((c / δ) • (o : E)) = _
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.algebraMap_eq_smul_one]
      rw [e, map_sub]
      exact sub_mem (key _ _ a1) (key _ _ a2)
    · refine (hY.dual _).2 fun x hx => ?_
      obtain ⟨o, ho⟩ := hy x hx
      rw [hE_smul] at ho
      have e : form σ Y.J (algebraMap F E s₀ • y) x = algebraMap F E δ * ((dd * o : 𝓞 E) : E) := by
        have : (o : E) = (dd : E) / algebraMap F E δ * form σ Y.J y x := ho
        have o2 : ((dd * o : 𝓞 E) : E) = (dd : E) * (o : E) := rfl
        rw [form, smul_dotProduct, smul_eq_mul, hs, o2, this, form]
        field_simp
      rw [e]
      exact inD_mul hδ _
