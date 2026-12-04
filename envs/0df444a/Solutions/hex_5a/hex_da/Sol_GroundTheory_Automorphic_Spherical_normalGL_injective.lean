-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.normalGL_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:36:52.821125+00:00
-- url     : https://prove2.me/submissions/bd4fbcc7-bfc6-428d-a485-5aa667d7ccb4

import Mathlib
import Definitions.hex_74.hex_40.Def_GroundTheory_AutomorphicForms_Satake
import Definitions.hex_ec.hex_86.Def_GroundTheory_AutomorphicForms_GL2_GJUnramifiedDegree
import Definitions.hex_87.hex_42.Def_GroundTheory_AutomorphicForms_GL2_GJUnramifiedCosets
import Theorems.hex_8f.hex_26.Thm_GroundTheory_Automorphic_Spherical_eq_of_bdd_digitSum_sub
import Theorems.hex_4d.hex_43.Thm_GroundTheory_Automorphic_Spherical_normalGL_mem_borel
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply
import Theorems.hex_b1.hex_4b.Thm_GroundTheory_Automorphic_Parabolic_EntryBound_mul
import Theorems.hex_3c.hex_4b.Thm_GroundTheory_Automorphic_Parabolic_uniformizer_ne_zero
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_d4.hex_46.Thm_GroundTheory_Automorphic_Spherical_Bdd_neg
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_73.hex_1b.Thm_GroundTheory_Automorphic_Spherical_bdd_of_mem
import Theorems.hex_0d.hex_6f.Thm_GroundTheory_Automorphic_Spherical_bdd_zpow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open MeasureTheory Matrix GLnLocal Iwasawa HeckeAlgebra AddMonoidAlgebra
open ValuativeRel (valuation)
open scoped ValuativeRel Pointwise
open GroundTheory.Automorphic.Spherical
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
local notation "ϖ" => (GLnLocal.uniformizer F : F)
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution (l : Fin n → ℕ) :
    Function.Injective fun c : NormalData F l =>
      (QuotientGroup.mk (normalGL F l c) : GL (Fin n) F ⧸ integralGL F n) := by
  intro c c' h
  have hϖ : ϖ ≠ 0 := Cartan.uniformizer_ne_zero F
  have hk : (normalGL F l c)⁻¹ * normalGL F l c' ∈ integralGL F n := QuotientGroup.eq.1 h
  set b := normalGL F l c with hbdef
  set b' := normalGL F l c' with hb'def
  set k := b⁻¹ * b' with hkdef
  have hb : b ∈ Iwasawa.borel F n := normalGL_mem_borel l c
  have hb' : b' ∈ Iwasawa.borel F n := normalGL_mem_borel l c'
  have hbU : (b : Matrix (Fin n) (Fin n) F).IsUpperTriangular := (Iwasawa.mem_borel F n).1 hb
  have hkB : k ∈ Iwasawa.borel F n := (Iwasawa.borel F n).mul_mem ((Iwasawa.borel F n).inv_mem hb) hb'
  have hkU : (k : Matrix (Fin n) (Fin n) F).IsUpperTriangular := (Iwasawa.mem_borel F n).1 hkB
  have hkO : ∀ i j, k i j ∈ 𝒪[F] := ((mem_integralGL_iff F n).1 hk).1
  have hbk : (b' : Matrix (Fin n) (Fin n) F) = (b : Matrix (Fin n) (Fin n) F) * k := by
    rw [← Units.val_mul, hkdef, mul_inv_cancel_left]
  have hbd : ∀ i, (b : Matrix (Fin n) (Fin n) F) i i = ϖ ^ l i := fun i => by
    rw [hbdef, coe_normalGL, normalMat_self]
  have hb'd : ∀ i, (b' : Matrix (Fin n) (Fin n) F) i i = ϖ ^ l i := fun i => by
    rw [hb'def, coe_normalGL, normalMat_self]
  have hkdiag : ∀ j, k j j = 1 := by
    intro j
    rw [hkdef, mul_apply_self_of_mem_borel F n ((Iwasawa.borel F n).inv_mem hb) hb',
      inv_apply_self_of_mem_borel F n hb]
    rw [hbd, hb'd, inv_mul_cancel₀ (pow_ne_zero _ hϖ)]
  have key : ∀ d : ℕ, ∀ i j : Fin n, ∀ hij : i < j, (j : ℕ) - i = d →
      k i j = 0 ∧ c ⟨(i, j), hij⟩ = c' ⟨(i, j), hij⟩ := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
    intro i j hij hd
    have hsum : (b' : Matrix (Fin n) (Fin n) F) i j =
        ϖ ^ l i * k i j + (b : Matrix (Fin n) (Fin n) F) i j := by
      rw [hbk, Matrix.mul_apply, Fintype.sum_eq_add i j (ne_of_lt hij)]
      · rw [hbd, hkdiag, mul_one]
      · rintro m ⟨hmi, hmj⟩
        rcases lt_or_gt_of_ne hmi with hm | hm
        · rw [hbU hm, zero_mul]
        · rcases lt_or_gt_of_ne hmj with hm' | hm'
          · have hmj' : (j : ℕ) - m < d := by
              have := Fin.lt_def.1 hm
              have := Fin.lt_def.1 hm'
              omega
            rw [(ih _ hmj' m j hm' rfl).1, mul_zero]
          · rw [hkU hm', mul_zero]
    rw [hbdef, hb'def, coe_normalGL, coe_normalGL, normalMat_of_lt l c' hij,
      normalMat_of_lt l c hij] at hsum
    have hbdd : Bdd F (l i) (digitSum F (l i) (c ⟨(i, j), hij⟩) -
        digitSum F (l i) (c' ⟨(i, j), hij⟩)) := by
      rw [hsum]
      have := ((bdd_zpow (F := F) (l i)).mul (bdd_of_mem (hkO i j))).neg
      rw [add_zero, zpow_natCast] at this
      convert this using 1
      ring
    have hc := eq_of_bdd_digitSum_sub (l i) hbdd
    refine ⟨?_, hc⟩
    have hdc : digitSum F (l i) (c ⟨(i, j), hij⟩) = digitSum F (l i) (c' ⟨(i, j), hij⟩) := by
      rw [hc]
    have h0 : ϖ ^ l i * k i j = 0 := by linear_combination -hsum - hdc
    exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ hϖ)
  funext p
  obtain ⟨⟨i, j⟩, hij⟩ := p
  exact (key _ i j hij rfl).2
end GroundTheory.Automorphic.Spherical
