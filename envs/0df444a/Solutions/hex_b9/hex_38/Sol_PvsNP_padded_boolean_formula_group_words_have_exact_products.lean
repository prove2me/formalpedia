-- Prove2me | solution 1 for PvsNP.padded_boolean_formula_group_words_have_exact_products
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T20:21:45.307846+00:00
-- url     : https://prove2.me/submissions/7ce5d7dc-e94a-48cb-88d1-481851cc64c5

import Definitions.hex_71.hex_98.Def_PvsNP_PaddedGroupFormulaInterface

namespace PvsNP.PaddedGroupFormula

variable {G : Type*} [Group G]

theorem inverseWord_product (word : List G) :
    (inverseWord word).prod = word.prod⁻¹ := by
  induction word with
  | nil => simp [inverseWord]
  | cons g tail ih =>
      change (inverseWord (g :: tail)).prod = (g * tail.prod)⁻¹
      rw [inverseWord, List.reverse_cons, List.map_append, List.prod_append]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      change (inverseWord tail).prod * g⁻¹ = (g * tail.prod)⁻¹
      rw [ih, mul_inv_rev]

theorem commutatorWord_product (left right : List G) :
    (commutatorWord left right).prod = commutator left.prod right.prod := by
  simp [commutatorWord, commutator, List.prod_append, inverseWord_product, mul_assoc]

theorem block_product (len : ℕ) (value : G) : (block len value).prod = value := by
  simp [block]

theorem block_length {len : ℕ} (positive : 0 < len) (value : G) :
    (block len value).length = len := by
  simp [block]
  omega

theorem compile_length (split : G → G × G) {depth : ℕ} (tree : Tree depth) (goal : G) :
    (compile split tree goal).1.length = 5 ^ depth ∧
      (compile split tree goal).2.length = 5 ^ depth := by
  induction tree generalizing goal with
  | leaf _ => simp [compile]
  | @and depth left right ihLeft ihRight =>
      have positive : 0 < 5 ^ depth := by positivity
      simp [compile, inverseWord, commutatorWord, block_length positive, ihLeft, ihRight, pow_succ]
      omega
  | @or depth left right ihLeft ihRight =>
      have positive : 0 < 5 ^ depth := by positivity
      simp [compile, inverseWord, commutatorWord, block_length positive, ihLeft, ihRight, pow_succ]
      omega

private theorem and_gate (u v : Bool) (a b g : G) (split : commutator a b = g) :
    commutator (if u then a else 1) (if v then b else 1) = if u && v then g else 1 := by
  cases u <;> cases v <;> simp_all [commutator, mul_assoc]

private theorem opposite_gate (v : Bool) (g : G) :
    (if v then g else 1)⁻¹ * g = if v then 1 else g := by
  cases v <;> simp

private theorem swap_test (v : Bool) (g : G) :
    (if v then 1 else g) = (if !v then g else 1) := by
  cases v <;> rfl

private theorem demorgan (u v : Bool) : (!u && !v) = !(u || v) := by
  cases u <;> cases v <;> rfl

private theorem restore_polarity (v : Bool) (g : G) :
    ((if !v then 1 else g) = if v then g else 1) ∧
      (if !v then g else 1) = if v then 1 else g := by
  cases v <;> exact ⟨rfl, rfl⟩

theorem compile_product (split : G → G × G) (allowed : G → Prop)
    (split_spec : ∀ g, allowed g →
      allowed (split g).1 ∧ allowed (split g).2 ∧
        commutator (split g).1 (split g).2 = g)
    {depth : ℕ} (tree : Tree depth) (goal : G) (membership : allowed goal) :
    (compile split tree goal).1.prod = (if truth tree then goal else 1) ∧
      (compile split tree goal).2.prod = (if truth tree then 1 else goal) := by
  induction tree generalizing goal with
  | leaf answer => cases answer <;> simp [compile, truth]
  | @and depth left right ihLeft ihRight =>
      obtain ⟨allowedL, allowedR, product⟩ := split_spec goal membership
      have leftTruth := (ihLeft _ allowedL).1
      have rightTruth := (ihRight _ allowedR).1
      have core : (commutatorWord (compile split left (split goal).1).1
          (compile split right (split goal).2).1).prod =
          (if truth left && truth right then goal else 1) := by
        rw [commutatorWord_product, leftTruth, rightTruth]
        exact and_gate _ _ _ _ _ product
      simp only [compile, truth, List.prod_append, inverseWord_product, block_product, core, mul_one]
      exact ⟨rfl, opposite_gate (truth left && truth right) goal⟩
  | @or depth left right ihLeft ihRight =>
      obtain ⟨allowedL, allowedR, product⟩ := split_spec goal membership
      have leftFalse := (ihLeft _ allowedL).2
      have rightFalse := (ihRight _ allowedR).2
      have core : (commutatorWord (compile split left (split goal).1).2
          (compile split right (split goal).2).2).prod =
          (if !(truth left || truth right) then goal else 1) := by
        rw [commutatorWord_product, leftFalse, rightFalse]
        rw [swap_test (truth left), swap_test (truth right)]
        have gate := and_gate (!truth left) (!truth right) (split goal).1 (split goal).2 goal product
        simpa only [demorgan] using gate
      simp only [compile, truth, List.prod_append, inverseWord_product, block_product, core,
        mul_one, opposite_gate]
      exact restore_polarity (truth left || truth right) goal

end PvsNP.PaddedGroupFormula

theorem solution {G : Type} [Group G] (split : G → G × G) (allowed : G → Prop)
    (split_spec : ∀ g, allowed g →
      allowed (split g).1 ∧ allowed (split g).2 ∧
        PvsNP.PaddedGroupFormula.commutator (split g).1 (split g).2 = g)
    {depth : ℕ} (tree : PvsNP.PaddedGroupFormula.Tree depth) (goal : G)
    (membership : allowed goal) :
    ((PvsNP.PaddedGroupFormula.compile split tree goal).1.length = 5 ^ depth ∧
      (PvsNP.PaddedGroupFormula.compile split tree goal).2.length = 5 ^ depth) ∧
    ((PvsNP.PaddedGroupFormula.compile split tree goal).1.prod =
      (if PvsNP.PaddedGroupFormula.truth tree then goal else 1) ∧
      (PvsNP.PaddedGroupFormula.compile split tree goal).2.prod =
      (if PvsNP.PaddedGroupFormula.truth tree then 1 else goal)) := by
  exact ⟨PvsNP.PaddedGroupFormula.compile_length split tree goal,
    PvsNP.PaddedGroupFormula.compile_product split allowed split_spec tree goal membership⟩
