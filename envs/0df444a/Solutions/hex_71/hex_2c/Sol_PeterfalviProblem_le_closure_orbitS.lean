-- Prove2me | solution 1 for PeterfalviProblem.le_closure_orbitS
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:49:13.940046+00:00
-- url     : https://prove2.me/submissions/9d3a92f8-ea01-4651-a324-ed83482fadb5

import Definitions.hex_11.hex_00.Def_PeterfalviProblem_Proof_FieldLayers
import Definitions.hex_7c.hex_af.Def_PeterfalviProblem_Proof_FrobeniusPower
import Theorems.hex_f3.hex_92.Thm_PeterfalviProblem_mem_orbitS_iff
import Theorems.hex_ec.hex_bc.Thm_PeterfalviProblem_Paley_addClosure_paleySet_eq_top
import Theorems.hex_c1.hex_57.Thm_PeterfalviProblem_conjGen_def
import Theorems.hex_ee.hex_0b.Thm_PeterfalviProblem_fieldHom_range
import Theorems.hex_18.hex_d6.Thm_PeterfalviProblem_layerFieldHom_apply
import Theorems.hex_32.hex_03.Thm_PeterfalviProblem_mem_normOneUnits_iff_isSquare
import Theorems.hex_04.hex_a8.Thm_PeterfalviProblem_normOneMulAction_apply
import Theorems.hex_9b.hex_38.Thm_PeterfalviProblem_normOneVal_inv
import Theorems.hex_a7.hex_0f.Thm_PeterfalviProblem_normOneVal_mul
import Theorems.hex_3e.hex_a6.Thm_PeterfalviProblem_normOneVal_pow
import Theorems.hex_cb.hex_00.Thm_PeterfalviProblem_q_odd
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
theorem _root_.solution (data : Witness p q G) (hp : p = 3) :
    data.P ≤ Subgroup.closure {s | s ∈ orbitS data ∧ s * data.s ∈ orbitS data} := by
  classical
  let : Fintype (GaloisField p q) := Fintype.ofFinite _
  have hq0 : q ≠ 0 := data.q_prime.pos.ne'
  have hcard : Fintype.card (GaloisField p q) = p ^ q := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p q hq0
  have hqodd : Odd q := q_odd data hp
  have hq3 : 3 ≤ q := by
    have h2 : 2 ≤ q := data.q_prime.two_le
    rcases hqodd with ⟨k, hk⟩
    omega
  have : CharP (GaloisField p q) p := by
    rw [← Algebra.charP_iff (ZMod p) (GaloisField p q) p]
    exact ZMod.charP p
  have h3 : ringChar (GaloisField p q) = 3 := by
    rw [ringChar.eq (GaloisField p q) p, hp]
  have h4 : Fintype.card (GaloisField p q) % 4 = 3 := by
    rw [hcard, hp]
    obtain ⟨k, hk⟩ := hqodd
    subst hk
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have h9 : 9 < Fintype.card (GaloisField p q) := by
    rw [hcard, hp]
    calc (9 : ℕ) < 3 ^ 3 := by norm_num
      _ ≤ 3 ^ q := Nat.pow_le_pow_right (by norm_num) hq3
  set K : Subgroup G := Subgroup.closure {s | s ∈ orbitS data ∧ s * data.s ∈ orbitS data} with hK
  -- every element of the Paley set maps into the generating set
  have hmemK : ∀ a : GaloisField p q, a ∈ Paley.paleySet (GaloisField p q) →
      fieldHom data (Multiplicative.ofAdd a) ∈ K := by
    rintro a ⟨ha0, hasq, ha10, ha1sq⟩
    refine Subgroup.subset_closure ⟨?_, ?_⟩
    · rw [mem_orbitS_iff]
      refine ⟨⟨Units.mk0 a ha0, (mem_normOneUnits_iff_isSquare hp hq0 _).mpr (by simpa using
        hasq)⟩, ?_⟩
      simp [fieldHom]
    · have hmul : fieldHom data (Multiplicative.ofAdd a) * data.s =
          fieldHom data (Multiplicative.ofAdd (a + 1)) := by
        rw [Witness.s, primeLineGenerator, fieldHom]
        simp only [MonoidHom.coe_comp, Function.comp_apply]
        rw [← map_mul data.sigma, ← map_mul SemidirectProduct.inl, ← ofAdd_add]
      rw [hmul, mem_orbitS_iff]
      refine ⟨⟨Units.mk0 (a + 1) ha10, (mem_normOneUnits_iff_isSquare hp hq0 _).mpr (by simpa using
        ha1sq)⟩, ?_⟩
      simp [fieldHom]
  -- the preimage of `K` is an additive subgroup of the field containing the Paley set
  let A : AddSubgroup (GaloisField p q) :=
    { carrier := {a | fieldHom data (Multiplicative.ofAdd a) ∈ K}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, ofAdd_add, map_mul] at *
        exact K.mul_mem ha hb
      neg_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq, ofAdd_neg, map_inv] at *
        exact K.inv_mem ha }
  have hAtop : A = ⊤ := by
    rw [eq_top_iff, ← Paley.addClosure_paleySet_eq_top (F := GaloisField p q) h3 h4 h9,
      AddSubgroup.closure_le]
    exact hmemK
  intro x hx
  rw [← fieldHom_range data] at hx
  obtain ⟨a, rfl⟩ := hx
  have hmem : Multiplicative.toAdd a ∈ A := hAtop ▸ AddSubgroup.mem_top _
  exact hmem
end PeterfalviProblem
