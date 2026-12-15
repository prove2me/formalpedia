-- Prove2me | solution 1 for HarrowNielsenRobust.property_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-15T12:58:19.359916+00:00
-- url     : https://prove2.me/submissions/3bdce464-1e37-4424-90af-edfc4ef95042

import Mathlib
import Definitions.hex_3a.hex_2e.Def_HarrowNielsenRobust_Robustness

open Matrix ComplexOrder Kronecker
open scoped ENNReal NNReal

namespace HarrowNielsenRobust

lemma adU_comp_adU {n : Type*} [Fintype n] (A B : Matrix n n ℂ) :
    adU A ∘ₗ adU B = adU (A * B) := by
  ext X : 1
  simp only [adU, LinearMap.coe_comp, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply,
    Matrix.conjTranspose_mul, Matrix.mul_assoc]

lemma adU_one {n : Type*} [Fintype n] [DecidableEq n] : adU (1 : Matrix n n ℂ) = LinearMap.id := by
  ext X : 1
  simp [adU]

lemma adU_comp_depol_comp {n : Type*} [Fintype n] [DecidableEq n] (W Z : Matrix n n ℂ)
    (hW : W ∈ Matrix.unitaryGroup n ℂ) (hZ : Z ∈ Matrix.unitaryGroup n ℂ) :
    adU W ∘ₗ depol n ∘ₗ adU Z = depol n := by
  ext X : 1
  have hZ' : Zᴴ * Z = 1 := Matrix.mem_unitaryGroup_iff'.mp hZ
  have hW' : W * Wᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hW
  have htr : (Z * X * Zᴴ).trace = X.trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hZ', Matrix.one_mul]
  simp only [adU, depol, LinearMap.coe_comp, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply,
    htr, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hW']

lemma isSeparableOp_local {a b : Type*} [Fintype a] [Fintype b]
    (UA VA : Matrix a a ℂ) (UB VB : Matrix b b ℂ) (F : MatrixMap (a × b) (a × b) ℂ)
    (h : IsSeparableOp F) : IsSeparableOp (adU (UA ⊗ₖ UB) ∘ₗ F ∘ₗ adU (VA ⊗ₖ VB)) := by
  obtain ⟨N, K, L, hKL⟩ := h
  refine ⟨N, fun j => UA * K j * VA, fun j => UB * L j * VB, fun X => ?_⟩
  simp only [adU, LinearMap.coe_comp, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply, hKL,
    Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.mul_kronecker_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
    Matrix.mul_assoc]

lemma sep_transfer {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (E : MatrixMap (a × b) (a × b) ℂ) (UA VA : Matrix a a ℂ) (UB VB : Matrix b b ℂ)
    (hUA : UA ∈ Matrix.unitaryGroup a ℂ) (hVA : VA ∈ Matrix.unitaryGroup a ℂ)
    (hUB : UB ∈ Matrix.unitaryGroup b ℂ) (hVB : VB ∈ Matrix.unitaryGroup b ℂ) (c : ℂ)
    (h : IsSeparableOp (E + c • depol (a × b))) :
    IsSeparableOp (adU (UA ⊗ₖ UB) ∘ₗ E ∘ₗ adU (VA ⊗ₖ VB) + c • depol (a × b)) := by
  have hW : UA ⊗ₖ UB ∈ Matrix.unitaryGroup (a × b) ℂ := Matrix.kronecker_mem_unitary hUA hUB
  have hZ : VA ⊗ₖ VB ∈ Matrix.unitaryGroup (a × b) ℂ := Matrix.kronecker_mem_unitary hVA hVB
  have key := isSeparableOp_local UA VA UB VB _ h
  rwa [LinearMap.add_comp, LinearMap.comp_add, LinearMap.smul_comp, LinearMap.comp_smul,
    adU_comp_depol_comp _ _ hW hZ] at key

end HarrowNielsenRobust

open HarrowNielsenRobust in
theorem solution {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Nonempty a] [Nonempty b] (E : MatrixMap (a × b) (a × b) ℂ) (hE : IsChannel E)
    (UA VA : Matrix a a ℂ) (UB VB : Matrix b b ℂ)
    (hUA : UA ∈ Matrix.unitaryGroup a ℂ) (hVA : VA ∈ Matrix.unitaryGroup a ℂ)
    (hUB : UB ∈ Matrix.unitaryGroup b ℂ) (hVB : VB ∈ Matrix.unitaryGroup b ℂ) :
    randomRob (adU (UA ⊗ₖ UB) ∘ₗ E ∘ₗ adU (VA ⊗ₖ VB)) = randomRob E := by
  unfold randomRob relRob
  refine iInf_congr fun t => iInf_congr_Prop ?_ fun _ => rfl
  constructor
  · intro h
    have key := sep_transfer _ UAᴴ VAᴴ UBᴴ VBᴴ (Unitary.star_mem hUA)
      (Unitary.star_mem hVA) (Unitary.star_mem hUB) (Unitary.star_mem hVB) _ h
    have hW : UAᴴ * UA = 1 := Matrix.mem_unitaryGroup_iff'.mp hUA
    have hWB : UBᴴ * UB = 1 := Matrix.mem_unitaryGroup_iff'.mp hUB
    have hZ : VA * VAᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hVA
    have hZB : VB * VBᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hVB
    rwa [← LinearMap.comp_assoc, ← LinearMap.comp_assoc, adU_comp_adU, LinearMap.comp_assoc,
      LinearMap.comp_assoc, adU_comp_adU, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      hW, hWB, hZ, hZB, Matrix.one_kronecker_one, adU_one, LinearMap.id_comp,
      LinearMap.comp_id] at key
  · exact sep_transfer E UA VA UB VB hUA hVA hUB hVB _
