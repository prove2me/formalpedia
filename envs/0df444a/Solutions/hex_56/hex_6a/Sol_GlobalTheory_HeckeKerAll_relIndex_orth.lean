-- Prove2me | solution 1 for GlobalTheory.HeckeKerAll.relIndex_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:07:16.145499+00:00
-- url     : https://prove2.me/submissions/eaa9a2ce-0061-4317-a8d0-3a83ffab5b5e

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_7d.hex_63.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_HeckeKerZero
import Definitions.hex_8b.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsNsmulOfDvd
import Theorems.hex_cb.hex_ff.Thm_GlobalTheory_HeckeKerAll_index_ker_le_card
import Theorems.hex_da.hex_9d.Thm_GlobalTheory_HeckeKerAll_exists_nsmul_of_dvd
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.HeckeKerAll
open GlobalTheory.HeckeTate GlobalTheory.HeckeKerModel
namespace GlobalTheory.HeckeKerAll
theorem _root_.solution {M : Type} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M] (B : M →+ M →+ ℤ)
    (hB : Function.Bijective B) {m : ℕ} (hm : m ≠ 0) (C D : AddSubgroup M)
    (hC : (nsmulAddMonoidHom (α := M) m).range ≤ C) (hD : ∀ x, x ∈ D ↔ ∀ y ∈ C, (m : ℤ) ∣ B x y) :
    (nsmulAddMonoidHom (α := M) m).range.relIndex C * (nsmulAddMonoidHom (α := M) m).range.relIndex D =
      m ^ Module.finrank ℤ M := by
  classical
  have : NeZero m := ⟨hm⟩
  set K := (nsmulAddMonoidHom (α := M) m).range with hK_eq
  have hK : K.index = m ^ Module.finrank ℤ M := AddSubgroup.index_range_nsmul M m
  have hN : m ^ Module.finrank ℤ M ≠ 0 := pow_ne_zero _ hm
  have hKD : K ≤ D := by
    rintro _ ⟨w, rfl⟩
    rw [hD]
    intro y _
    simp [map_nsmul]
  have e1 := AddSubgroup.relIndex_mul_index hC
  have e2 := AddSubgroup.relIndex_mul_index hKD
  rw [hK] at e1 e2
  have hC0 : C.index ≠ 0 := fun h => hN (by rw [← e1, h, mul_zero])
  have hKC0 : K.relIndex C ≠ 0 := fun h => hN (by rw [← e1, h, zero_mul])
  have i1 : D.index ≤ K.relIndex C := by
    have : (K.addSubgroupOf C).FiniteIndex := ⟨hKC0⟩
    let g : M → (C →+ ZMod m) := fun x => (Int.castAddHom (ZMod m)).comp ((B x).comp C.subtype)
    have hg : ∀ x, K.addSubgroupOf C ≤ (g x).ker := by
      rintro x ⟨c, hc⟩ hcK
      rw [AddSubgroup.mem_addSubgroupOf] at hcK
      obtain ⟨w, hw⟩ := hcK
      have hw' : m • w = c := hw
      rw [AddMonoidHom.mem_ker]
      simp only [g, AddMonoidHom.comp_apply, AddSubgroup.coe_subtype, Int.coe_castAddHom]
      rw [← hw']
      simp [map_nsmul]
    let F1 : M →+ (C ⧸ K.addSubgroupOf C →+ ZMod m) :=
      AddMonoidHom.mk' (fun x => QuotientAddGroup.lift _ (g x) (hg x)) (by
        intro x y
        refine AddMonoidHom.ext fun q => QuotientAddGroup.induction_on q fun c => ?_
        simp [g])
    have hk : F1.ker = D := by
      ext x
      rw [AddMonoidHom.mem_ker, hD]
      constructor
      · intro h y hy
        have := DFunLike.congr_fun h ((⟨y, hy⟩ : C) : C ⧸ K.addSubgroupOf C)
        simpa [F1, g, ZMod.intCast_zmod_eq_zero_iff_dvd] using this
      · intro h
        refine AddMonoidHom.ext fun q => QuotientAddGroup.induction_on q fun c => ?_
        simpa [F1, g, ZMod.intCast_zmod_eq_zero_iff_dvd] using h c c.2
    rw [← hk]
    calc F1.ker.index ≤ Nat.card (C ⧸ K.addSubgroupOf C) := index_ker_le_card F1
      _ = K.relIndex C := by rw [AddSubgroup.relIndex, AddSubgroup.index_eq_card]
  have i2 : K.relIndex D ≤ C.index := by
    have : C.FiniteIndex := ⟨hC0⟩
    let g : D → (M →+ ZMod m) := fun d => (Int.castAddHom (ZMod m)).comp (B d)
    have hg : ∀ d : D, C ≤ (g d).ker := by
      intro d y hy
      rw [AddMonoidHom.mem_ker]
      simpa [g, ZMod.intCast_zmod_eq_zero_iff_dvd] using (hD d).1 d.2 y hy
    let F2 : D →+ (M ⧸ C →+ ZMod m) :=
      AddMonoidHom.mk' (fun d => QuotientAddGroup.lift C (g d) (hg d)) (by
        intro d e
        refine AddMonoidHom.ext fun q => QuotientAddGroup.induction_on q fun y => ?_
        simp [g])
    have hk : F2.ker = K.addSubgroupOf D := by
      ext d
      rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf]
      constructor
      · intro h
        obtain ⟨z, hz⟩ := exists_nsmul_of_dvd B hB hm (x := (d : M)) fun y => by
          have := DFunLike.congr_fun h (y : M ⧸ C)
          simpa [F2, g, ZMod.intCast_zmod_eq_zero_iff_dvd] using this
        exact ⟨z, hz⟩
      · rintro ⟨w, hw⟩
        refine AddMonoidHom.ext fun q => QuotientAddGroup.induction_on q fun y => ?_
        simp only [F2, g, AddMonoidHom.mk'_apply, QuotientAddGroup.lift_mk, AddMonoidHom.comp_apply,
          Int.coe_castAddHom, AddMonoidHom.zero_apply]
        rw [← hw]
        simp [map_nsmul]
    calc K.relIndex D = F2.ker.index := by rw [hk]; rfl
      _ ≤ Nat.card (M ⧸ C) := index_ker_le_card F2
      _ = C.index := (AddSubgroup.index_eq_card _).symm
  apply le_antisymm
  · calc K.relIndex C * K.relIndex D ≤ K.relIndex C * C.index := Nat.mul_le_mul_left _ i2
      _ = _ := e1
  · calc m ^ Module.finrank ℤ M = K.relIndex D * D.index := e2.symm
      _ ≤ K.relIndex D * K.relIndex C := Nat.mul_le_mul_left _ i1
      _ = _ := Nat.mul_comm _ _
end GlobalTheory.HeckeKerAll
