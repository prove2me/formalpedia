-- Prove2me | solution 1 for PeterfalviProblem.mem_commSubgroup_inv_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:53:23.892024+00:00
-- url     : https://prove2.me/submissions/76ae09fb-5914-4249-ba4e-eb735c354621

import Definitions.hex_1f.hex_95.Def_PeterfalviProblem_Algebra_InverseClosedSubgroup
import Definitions.hex_11.hex_00.Def_PeterfalviProblem_Proof_FieldLayers
import Definitions.hex_a8.hex_fa.Def_PeterfalviProblem_Proof_CommutingSubgroup
import Theorems.hex_ed.hex_44.Thm_PeterfalviProblem_commute_inv_pow_of_normOne
import Theorems.hex_3d.hex_ff.Thm_PeterfalviProblem_mem_commSubgroup_of_square
import Theorems.hex_c1.hex_57.Thm_PeterfalviProblem_conjGen_def
import Theorems.hex_18.hex_d6.Thm_PeterfalviProblem_layerFieldHom_apply
import Theorems.hex_32.hex_03.Thm_PeterfalviProblem_mem_normOneUnits_iff_isSquare
import Theorems.hex_04.hex_a8.Thm_PeterfalviProblem_normOneMulAction_apply
import Theorems.hex_8a.hex_0d.Thm_PeterfalviProblem_normOneUnits_pow_cube
import Theorems.hex_9b.hex_38.Thm_PeterfalviProblem_normOneVal_inv
import Theorems.hex_a7.hex_0f.Thm_PeterfalviProblem_normOneVal_mul
import Theorems.hex_3e.hex_a6.Thm_PeterfalviProblem_normOneVal_pow
attribute [local simp] PeterfalviProblem.conjGen_def
attribute [local simp] PeterfalviProblem.layerFieldHom_apply
attribute [local simp] PeterfalviProblem.normOneMulAction_apply
attribute [local simp] PeterfalviProblem.normOneVal_inv
attribute [local simp] PeterfalviProblem.normOneVal_mul
attribute [local simp] PeterfalviProblem.normOneVal_pow



set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
namespace PeterfalviProblem
theorem _root_.solution (data : Witness p q G) (hp : p = 3) (hq : q ≠ 0)
    (hqodd : Odd q) {e : ℕ} (he : Odd e)
    (hexp : ∀ w ∈ data.U, conjGen data * w = w ^ e * conjGen data)
    {s : GaloisField p q} (hs : s ∈ commSubgroup data e) (hs0 : s ≠ 0) :
    (s ^ e)⁻¹ ∈ commSubgroup data e := by
  refine mem_commSubgroup_of_square data hp hq hqodd he hs0 ?_
  intro v hvsq hv0
  subst hp
  obtain ⟨u0, hu0⟩ : ∃ u0 : normOneUnits 3 q, normOneVal u0 = v :=
    ⟨⟨Units.mk0 v hv0, (mem_normOneUnits_iff_isSquare rfl hq _).mpr (by simpa using hvsq)⟩, rfl⟩
  have hcube : normOneVal u0 ^ (e * e * e) = normOneVal u0 := by
    have hu := normOneUnits_pow_cube data rfl hexp u0
    calc normOneVal u0 ^ (e * e * e) = normOneVal (u0 ^ (e * e * e)) := by rw [normOneVal_pow]
      _ = normOneVal u0 := by rw [hu]
  have hue : normOneVal (u0 ^ (e * e)) ^ e = v := by
    rw [normOneVal_pow, ← pow_mul, hcube, hu0]
  have hue2 : normOneVal (u0 ^ (e * e)) ^ (e * e) = v ^ e := by
    have hexp4 : e * e * (e * e) = e * e * e * e := by ring
    rw [normOneVal_pow, ← pow_mul, hexp4, pow_mul, hcube, hu0]
  have hres := commute_inv_pow_of_normOne data rfl hexp hs (u0 ^ (e * e))
  rw [hue, hue2] at hres
  have harg : (s ^ e)⁻¹ * (s * v) ^ e = v ^ e := by
    rw [mul_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hs0), one_mul]
  rw [harg]
  exact hres
end PeterfalviProblem
