-- Prove2me | solution 1 for UpperTheory.V.UnitaryThreeInertia.universal_diagonal_of_triangular_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T00:45:21.292406+00:00
-- url     : https://prove2.me/submissions/986364a7-99a2-4c24-ad47-a2ae3daacebc

import Definitions.hex_ed.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_FiniteResidue
import Definitions.hex_6e.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_IsUnitOrIsUnitOfAddOne
import Definitions.hex_66.hex_4d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_FinCrit
import Definitions.hex_06.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_DiagEq
import Definitions.hex_2d.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_WPresEx
import Definitions.hex_2d.hex_61.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_UniversalDiagonalOfTriangularPoints
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_ac.hex_a4.Thm_UpperTheory_V_Pr_finCrit
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
import Theorems.hex_a0.hex_4b.Thm_UpperTheory_V_UnitaryThreeInertia_diag_eq_of_tri
import Theorems.hex_04.hex_90.Thm_UpperTheory_V_UnitaryThreeInertia_exists_adapted
import Theorems.hex_be.hex_91.Thm_UpperTheory_V_UnitaryThreeInertia_isPt_push
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia UpperTheory.V.Pr
private theorem rz_off {O A : Type} [CommRing O] [IsLocalRing O] {G Γ ι : Type} [Group G] [Group Γ]
    (F : Frame O G Γ ι) [CommRing A] [Algebra O A] (g : Γ) {a b : Fin 3} (h : wt a b ≠ 0) :
    (F.rz A g).mat a b = 0 := by
  have hab : a ≠ b := by
    rintro rfl
    simp [wt] at h
  simp [Frame.rz, r0, GG.mat, GG.map, tor_val, Matrix.diagonal_apply_ne _ hab]
private theorem eq_of_wt {a b : Fin 3} (h : wt a b = 0) : a = b := by
  simp only [wt, wt1] at h
  apply Fin.ext
  omega
end

set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia UpperTheory.V.Pr
namespace UpperTheory.V.UnitaryThreeInertia
theorem _root_.solution :
    ∀ {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] [CharZero O] [Finite (ResidueField O)]
      {G Γ ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
      [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] [TotallyDisconnectedSpace Γ] [Finite ι] (F : Frame O G Γ ι), F.Ok →
    F.Cl1 → ∀ (g₁ : Γ), F.Marked g₁ → ∀ {R : Type} [CommRing R] [Algebra O R] [IsCO O R] (u : Γ →* GG 3 R), F.IsUniv g₁ u →
    (∀ (A : Type) [CommRing A] [Algebra O A] [IsCD O A], (∀ a ∈ maximalIdeal O, algebraMap O A a = 0) → ∀ r : Γ →* GG 3 A, F.IsPt g₁ r → Upper F.η r ∨ Lower F.η r) →
      Module.Finite O (wpart O u 0) := by
  intro O _ _ _ _ _ _ G Γ ι _ _ _ _ _ _ _ _ _ _ _ _ _ F hOk hCl g₁ hg₁ R _ _ _ u hu htri
  obtain ⟨W, hW, -⟩ := exists_adapted F hOk g₁ hg₁ u hu
  rw [← hW.part 0]
  have key : ∀ {A : Type} [CommRing A] [Algebra O A] (f : R →ₐ[O] A) (g : Γ) (a b : Fin 3),
      f ((u g).mat a b - ((F.rz R) g).mat a b) = ((push f u) g).mat a b - ((F.rz A) g).mat a b := by
    intro A _ _ f g a b
    simp [push, Frame.rz, GG.mat, GG.map]
  refine finCrit O R W ?_ ?_
  · intro i
    obtain ⟨g, a, b, -, -, hz⟩ := hW.var i
    rw [hz]
    have h1 := hu.pt.red g a b
    have h2 : ((F.rz R) g).mat = ((r0 F.η F.Ψ) g).mat.map ⇑(algebraMap O R) := by
      simp [Frame.rz, GG.mat, GG.map]
    rw [h2]
    simpa using h1
  · intro A _ _ _ f hf hA
    letI iLA : IsLocalRing A := inferInstance
    haveI iDA : IsDomain A := inferInstance
    haveI iNA : IsNoetherianRing A := inferInstance
    haveI : IsLocalHom (algebraMap O A) := IsCD.isLocalHom
    haveI := hf
    have hpt : F.IsPt g₁ (push f u) := isPt_push F f g₁ u hu.pt
    have htr := htri A hA (push f u) hpt
    have hdiag : ∀ (g : Γ) (a : Fin 3), ((push f u) g).mat a a = ((F.rz A) g).mat a a :=
      @diag_eq_of_tri O _ _ _ _ _ _ G Γ ι _ _ _ _ _ _ _ _ _ _ _ _ _ F hOk hCl g₁ hg₁ A _ iDA iLA iNA _ _
        (push f u) hpt htr
    refine ⟨?_, ?_⟩
    · intro i hi
      obtain ⟨g, a, b, -, hw, hz⟩ := hW.var i
      rw [hi] at hw
      obtain rfl := eq_of_wt hw.symm
      rw [hz, key, hdiag, sub_self]
    · rcases htr with hU | hL
      · left
        intro i hi
        obtain ⟨g, a, b, hg, hw, hz⟩ := hW.var i
        rw [hw] at hi
        rw [hz, key, hU g (MonoidHom.mem_ker.mpr hg) a b hi, rz_off (A := A) F g hi.ne, sub_self]
      · right
        intro i hi
        obtain ⟨g, a, b, hg, hw, hz⟩ := hW.var i
        rw [hw] at hi
        rw [hz, key, hL g (MonoidHom.mem_ker.mpr hg) a b hi, rz_off (A := A) F g hi.ne', sub_self]
end UpperTheory.V.UnitaryThreeInertia
