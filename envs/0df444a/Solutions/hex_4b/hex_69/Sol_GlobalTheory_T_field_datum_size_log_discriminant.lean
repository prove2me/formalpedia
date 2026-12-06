-- Prove2me | solution 1 for GlobalTheory.T.field_datum_size_log_discriminant
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:08:24.021661+00:00
-- url     : https://prove2.me/submissions/0e4cf38b-f68f-4e07-925b-86d2efc8d297

import Mathlib
import Definitions.hex_93.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FieldDatumSizeLogDiscriminant
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_80.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_JointQ
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_bf.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FieldDatumSizeLogDiscriminantStatement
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
import Theorems.hex_31.hex_1c.Thm_GlobalTheory_Mem_TorsionRam_dvd_or_dvd
import Theorems.hex_3e.hex_cc.Thm_GlobalTheory_Published_mem_adjoin_sqrtNegNat_iff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Published GlobalTheory.Mem GlobalTheory.Mem.Fld
open scoped nonZeroDivisors IntermediateField
namespace GlobalTheory.Mem.TorsionRam
open WeierstrassCurve WeierstrassCurve.Affine
theorem dvd_or_dvd_of_eq (d : ℕ) (F H M : IntermediateField ℚ ℂ) [NumberField F] [NumberField H] [NumberField M]
    (A : WeierstrassCurve F) (h1 : F ≤ H)
    (hM : M = H ⊔ IntermediateField.adjoin ℚ (torsionCoords (A.baseChange ℂ) 12)) (hA : HasGoodReductionOutside d A)
    (p : ℕ) (hp : p.Prime) (h : p ∣ (discr M).natAbs) : p ∣ 6 * d ∨ p ∣ (discr H).natAbs := by
  have h2 : H ≤ M := le_sup_left.trans hM.ge
  have h3 : IntermediateField.adjoin ℚ (torsionCoords (A.baseChange ℂ) 12) ≤ M := le_sup_right.trans hM.ge
  let : Algebra F H := (IntermediateField.inclusion h1).toRingHom.toAlgebra
  let : Algebra H M := (IntermediateField.inclusion h2).toRingHom.toAlgebra
  let : Algebra F M := (IntermediateField.inclusion (h1.trans h2)).toRingHom.toAlgebra
  have : IsScalarTower F H M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower F H ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower F M ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower H M ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine dvd_or_dvd A (fun z hz => ⟨⟨z, h3 (IntermediateField.subset_adjoin ℚ _ hz)⟩, rfl⟩) ?_ d hA p hp h
  intro T hH hS z
  let T' : IntermediateField ℚ ℂ := (T.map (algebraMap M ℂ)).toIntermediateField fun q => by
    rw [eq_ratCast]
    exact SubfieldClass.ratCast_mem _ q
  have h4 : M ≤ T' := by
    refine hM.le.trans
      (sup_le (fun a ha => ⟨_, hH ⟨a, ha⟩, rfl⟩) (IntermediateField.adjoin_le_iff.2 fun a ha => ?_))
    exact ⟨⟨a, h3 (IntermediateField.subset_adjoin ℚ _ ha)⟩, hS _ ha, rfl⟩
  obtain ⟨t, ht, e⟩ := h4 z.2
  rwa [← show t = z from Subtype.ext e]
end GlobalTheory.Mem.TorsionRam
end
section
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Published GlobalTheory.Mem GlobalTheory.Mem.Fld
open scoped nonZeroDivisors IntermediateField
namespace GlobalTheory.Mem.TorsionRam
open WeierstrassCurve WeierstrassCurve.Affine
theorem dvd_discr_torsionField : ∀ (d : ℕ) (F : IntermediateField ℚ ℂ) [NumberField F] (A : WeierstrassCurve F)
    [A.IsElliptic] [NumberField (hilbertField d F)] [NumberField (torsionField d A)], HasGoodReductionOutside d A →
    ∀ p : ℕ, p.Prime → p ∣ (discr (torsionField d A)).natAbs →
      p ∣ 6 * d ∨ p ∣ (discr (hilbertField d F)).natAbs :=
  fun d F _ A _ _ _ hA => dvd_or_dvd_of_eq d F _ _ A le_sup_right rfl hA
end GlobalTheory.Mem.TorsionRam
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Mem GlobalTheory.Mem.Fld GlobalTheory.FieldSize
open scoped IntermediateField
namespace GlobalTheory.Mem.Fld.TorsionSize
theorem sz_discField : RayField → ∀ (P : Pre) (δ : FieldDat P),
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
end GlobalTheory.Mem.Fld.TorsionSize
end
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
set_option maxHeartbeats 1000000
theorem solution : RayField → ∀ (P : Pre) (δ : FieldDat P), Sz δ.M' (Real.log P.host.d + 20) (3 * Real.log P.host.d + 20) := by
  first | exact @GlobalTheory.Mem.Fld.TorsionSize.sz_discField | exact GlobalTheory.Mem.Fld.TorsionSize.sz_discField | (intros; apply GlobalTheory.Mem.Fld.TorsionSize.sz_discField <;> assumption)
