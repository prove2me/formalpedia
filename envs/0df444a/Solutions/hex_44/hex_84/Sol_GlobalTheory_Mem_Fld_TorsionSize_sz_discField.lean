-- Prove2me | solution 1 for GlobalTheory.Mem.Fld.TorsionSize.sz_discField
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:24:25.867494+00:00
-- url     : https://prove2.me/submissions/f88fc3a7-1b16-4d51-ac59-345463f1f1f0

import Mathlib
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_80.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_JointQ
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_ab.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTorsionParamLattice
import Definitions.hex_95.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiscFieldEqTorsionField
import Definitions.hex_7e.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvdDiscrTorsionField
import Definitions.hex_d1.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnramInIffDifferentIdealEqTop
import Definitions.hex_c9.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AbelianUnramIn
import Definitions.hex_32.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIsRayIntermediateField
import Definitions.hex_b7.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsImagQuadraticHost
import Definitions.hex_ba.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NatCastMulFinrankMemDifferentIdeal
import Definitions.hex_73.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_LogRootDiscrLeOfNatCastMemDifferentIdeal
import Definitions.hex_ad.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HeckeIdealEqOfRay
import Definitions.hex_74.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimeDvdNatCastMem
import Definitions.hex_93.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FieldDatumSizeLogDiscriminant
import Theorems.hex_44.hex_56.Thm_Formalism_BasicNotions_Host_sqrtMinusD_sq
import Theorems.hex_f3.hex_16.Thm_GlobalTheory_FieldSize_exists_hostK
import Theorems.hex_dd.hex_3d.Thm_GlobalTheory_Mem_DiscRoot_discField_eq_torsionField
import Theorems.hex_08.hex_6d.Thm_GlobalTheory_Mem_Fld_TorsionSize_card_GL_le
import Theorems.hex_02.hex_db.Thm_GlobalTheory_Mem_Fld_TorsionSize_invariantField
import Theorems.hex_57.hex_40.Thm_GlobalTheory_Mem_Fld_TorsionSize_isGalois_torsion
import Theorems.hex_69.hex_89.Thm_GlobalTheory_Mem_Fld_TorsionSize_log_le_twenty
import Theorems.hex_bf.hex_6d.Thm_GlobalTheory_Mem_Fld_TorsionSize_log_rootDiscr_le
import Theorems.hex_d0.hex_b5.Thm_GlobalTheory_Mem_Fld_hilbertField_le_torsionField
import Theorems.hex_41.hex_fe.Thm_GlobalTheory_Mem_TorsionDegree_finrank_torsionField_le
import Theorems.hex_b7.hex_0a.Thm_GlobalTheory_Mem_TorsionRam_dvd_discr_torsionField
import Theorems.hex_3e.hex_cc.Thm_GlobalTheory_Published_mem_adjoin_sqrtNegNat_iff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Mem GlobalTheory.Mem.Fld GlobalTheory.FieldSize
open scoped IntermediateField
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Fld GlobalTheory.Mem.Fld.TorsionSize
theorem solution : RayField → ∀ (P : Pre) (δ : FieldDat P),
    Sz δ.M' (Real.log P.host.d + 20) (3 * Real.log P.host.d + 20) := by
  intro hR P δ
  obtain ⟨K, _, _, hK, hdK, hd4, -, hO, -⟩ := exists_hostK P.R P.host
  obtain ⟨_, _, L, hL, hF, -, hg⟩ := δ.good
  unfold FieldDat.M'
  set d := P.host.d with hd
  set A := δ.curve
  have hd0 : 0 < d := by omega
  have hs : P.host.φ₀ P.host.sqrtMinusD ∈ K := by
    obtain ⟨a, ha⟩ := (hO _).1 ⟨(-1, 2), rfl⟩
    have : P.host.φ₀ P.host.sqrtMinusD = ((a : K) : ℂ) := by
      rw [ha]; push_cast; ring
    rw [this]; exact (a : K).2
  have hKe : ℚ⟮GlobalTheory.Published.sqrtNegNat d⟯ = K := by
    ext z
    rw [GlobalTheory.Published.mem_adjoin_sqrtNegNat_iff (K := K) hd0 hK (x := ⟨_, hs⟩)
      (Subtype.ext (by
        push_cast
        rw [← map_pow, P.host.sqrtMinusD_sq]; simp [hd]))]
    exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun h => ⟨⟨z, h⟩, rfl⟩⟩
  have hL' : ∀ z : ℂ, z ∈ L.lattice ↔ ∃ a : 𝓞 K, ((a : K) : ℂ) = z := by
    intro z
    rw [hL z, hKe]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨⟨z, h1⟩, (isIntegral_algHom_iff (K.val.toRingHom.toIntAlgHom)
        Subtype.val_injective).1 h2⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨(a : K).2, (isIntegral_algHom_iff (K.val.toRingHom.toIntAlgHom)
        Subtype.val_injective).2 a.2⟩
  have hH : hilbertField d δ.jField = K ⊔ ℚ⟮(GlobalTheory.latticeCurve L).j⟯ := by
    rw [hilbertField, hKe, ← hF]
  rw [DiscRoot.discField_eq_torsionField]
  have hKH : K ≤ hilbertField d δ.jField := hH ▸ le_sup_left
  letI : Algebra K (hilbertField d δ.jField) := (IntermediateField.inclusion hKH).toAlgebra
  obtain ⟨_, _, hu, hdeg⟩ := invariantField hR K hK hd4 L hL' _ hH fun _ => rfl
  obtain ⟨hfin, hM⟩ := TorsionDegree.finrank_torsionField_le d δ.jField A
  haveI : NumberField (torsionField d A) := ⟨⟩
  have hHM := hilbertField_le_torsionField d A
  letI : Algebra (hilbertField d δ.jField) (torsionField d A) :=
    (IntermediateField.inclusion hHM).toAlgebra
  haveI : IsGalois (hilbertField d δ.jField) (torsionField d A) :=
    isGalois_torsion δ.jField (hilbertField d δ.jField) (torsionField d A) A le_sup_right hHM rfl
  have hdn : (discr K).natAbs = d := by rw [hdK]; simp
  have hrd := log_rootDiscr_le K (hilbertField d δ.jField) (torsionField d A) d hd0 hK hdn hu
    (TorsionRam.dvd_discr_torsionField d δ.jField A hg)
  have hM' := hM.trans (Nat.mul_le_mul_left _ card_GL_le)
  have hrel : Module.finrank (hilbertField d δ.jField) (torsionField d A) ≤ 20736 := by
    rw [← Module.finrank_mul_finrank ℚ (hilbertField d δ.jField) (torsionField d A)] at hM'
    exact Nat.le_of_mul_le_mul_left hM' Module.finrank_pos
  rw [← Module.finrank_mul_finrank ℚ K (hilbertField d δ.jField), hK] at hM'
  rw [hdn] at hdeg
  have hdR : (0 : ℝ) < d := Nat.cast_pos.2 hd0
  have hlog : 0 ≤ Real.log d := Real.log_natCast_nonneg d
  have key : ∀ m : ℕ, 0 < m → m ≤ d * 2 ^ 20 → Real.log m ≤ Real.log d + 20 := by
    intro m h0 hm
    have h1 : Real.log m ≤ Real.log (d * 2 ^ 20) :=
      Real.log_le_log (Nat.cast_pos.2 h0) (by exact_mod_cast hm)
    rw [Real.log_mul hdR.ne' (by positivity)] at h1
    have := log_le_twenty (x := 2 ^ 20) (by positivity) le_rfl
    linarith
  have hM2 : Module.finrank ℚ (torsionField d A) ≤ d * 2 ^ 20 :=
    hM'.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hdeg)).trans
      (by clear * -; omega))
  refine ⟨hfin, key _ Module.finrank_pos hM2, hrd.trans ?_⟩
  have := key (6 * d * Module.finrank (hilbertField d δ.jField) (torsionField d A))
    (Nat.mul_pos (by omega) Module.finrank_pos)
    ((Nat.mul_le_mul_left _ hrel).trans (by clear * -; omega))
  linarith
