-- Prove2me | solution 1 for SimpleOmega94.formalOmega_square_le_matMulExp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T06:50:13.470502+00:00
-- url     : https://prove2.me/submissions/33073c17-183c-4f6a-a8d7-3dd870221051

import Definitions.hex_07.hex_5d.Def_OAI_SpectralBooks_MatrixExponent
import Definitions.hex_f6.hex_7f.Def_mme_omega

set_option autoImplicit false

universe u

open OAI.MatrixMultiplication.Arithmetic OAI.LinearAlgebra.SpectralBooks
open MvPolynomial PiTensorProduct BigOperators

namespace SimpleOmega94.BlockRecursion

variable {F : Type u} [Field F]

/-! ## Lower bound `n^2 ≤ tensorRank (MMTensor F n n n)` -/

private lemma mmTensor_coord_identity {n r : ℕ}
    (f : Fin r → ∀ s : Fin 3, MME.MMSpace F n n n s)
    (hf : MME.MMTensor F n n n = ∑ q : Fin r, tprod F (f q))
    (p₁ p₂ p₃ : Fin n × Fin n) :
    ∑ q : Fin r, f q 0 p₁ * f q 1 p₂ * f q 2 p₃ =
      if p₁.1 = p₃.2 ∧ p₁.2 = p₂.1 ∧ p₂.2 = p₃.1 then 1 else 0 := by
  let proj : ∀ s : Fin 3, MME.MMSpace F n n n s →ₗ[F] F := fun s =>
    match s with
    | ⟨0, _⟩ => LinearMap.proj p₁
    | ⟨1, _⟩ => LinearMap.proj p₂
    | ⟨2, _⟩ => LinearMap.proj p₃
  let φ : PiTensorProduct F (MME.MMSpace F n n n) →ₗ[F] F :=
    (constantBaseRingEquiv (Fin 3) F).toLinearMap ∘ₗ PiTensorProduct.map proj
  have hφ_tprod : ∀ g : ∀ s : Fin 3, MME.MMSpace F n n n s,
      φ (tprod F g) = g 0 p₁ * g 1 p₂ * g 2 p₃ := by
    intro g
    simp [φ, proj, PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod, Fin.prod_univ_three]
  have hL : φ (∑ q : Fin r, tprod F (f q)) =
      ∑ q : Fin r, f q 0 p₁ * f q 1 p₂ * f q 2 p₃ := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun q _ => hφ_tprod (f q)
  have hR : φ (MME.MMTensor F n n n) =
      if p₁.1 = p₃.2 ∧ p₁.2 = p₂.1 ∧ p₂.2 = p₃.1 then 1 else 0 := by
    rw [MME.MMTensor, map_sum]
    simp_rw [map_sum, hφ_tprod]
    by_cases hcond : p₁.1 = p₃.2 ∧ p₁.2 = p₂.1 ∧ p₂.2 = p₃.1
    · rcases p₁ with ⟨i1, j1⟩
      rcases p₂ with ⟨j2, k2⟩
      rcases p₃ with ⟨k3, i3⟩
      rcases hcond with ⟨h1, h2, h3⟩
      dsimp only at h1 h2 h3
      subst h1; subst h2; subst h3
      rw [if_pos ⟨rfl, rfl, rfl⟩]
      rw [Finset.sum_eq_single i1]
      · rw [Finset.sum_eq_single j1]
        · rw [Finset.sum_eq_single k2]
          · simp
          · intro k _ hk; simp [Ne.symm hk]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro j _ hj
          refine Finset.sum_eq_zero fun k _ => ?_
          simp [Ne.symm hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
        simp [Ne.symm hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hcond]
      rcases p₁ with ⟨i1, j1⟩
      rcases p₂ with ⟨j2, k2⟩
      rcases p₃ with ⟨k3, i3⟩
      dsimp only at hcond
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
        Finset.sum_eq_zero fun k _ => ?_
      simp only [Pi.single_apply, Prod.mk.injEq]
      by_cases hi : i1 = i <;> by_cases hj : j1 = j <;> by_cases hk : k2 = k <;>
        by_cases hj2 : j2 = j <;> by_cases hk3 : k3 = k <;> by_cases hi3 : i3 = i <;>
        simp [hi, hj, hk, hj2, hk3, hi3]
      exfalso; apply hcond
      exact ⟨hi.trans hi3.symm, hj.trans hj2.symm, hk.trans hk3.symm⟩
  rw [← hL, ← hf, hR]

private lemma sq_le_of_decomp {n r : ℕ}
    (f : Fin r → ∀ s : Fin 3, MME.MMSpace F n n n s)
    (hf : MME.MMTensor F n n n = ∑ q : Fin r, tprod F (f q)) :
    n ^ 2 ≤ r := by
  by_cases hn : n = 0
  · subst hn; simp
  have hpos : 0 < n := Nat.pos_of_ne_zero hn
  let z0 : Fin n := ⟨0, hpos⟩
  let L : (Fin n × Fin n → F) →ₗ[F] (Fin r → F) :=
    { toFun := fun x q => ∑ p : Fin n × Fin n, x p * f q 0 p
      map_add' := fun x y => by
        ext q; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        ext q; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by ring }
  have hinj : Function.Injective L := by
    intro x y hxy
    ext ⟨i, j⟩
    have hcoeff : ∀ p : Fin n × Fin n,
        ∑ q : Fin r, f q 0 p * (f q 1 (j, z0) * f q 2 (z0, i)) =
          if p = (i, j) then 1 else 0 := by
      intro p
      have h := mmTensor_coord_identity f hf p (j, z0) (z0, i)
      have hmul : ∑ q : Fin r, f q 0 p * (f q 1 (j, z0) * f q 2 (z0, i)) =
          ∑ q : Fin r, f q 0 p * f q 1 (j, z0) * f q 2 (z0, i) :=
        Finset.sum_congr rfl fun q _ => by ring
      rw [hmul, h]
      by_cases hp : p = (i, j)
      · subst hp; simp
      · rw [if_neg hp, if_neg]
        rintro ⟨h1, h2, _⟩
        exact hp (Prod.ext h1 h2)
    have hrec : ∀ z : Fin n × Fin n → F,
        ∑ q : Fin r, L z q * (f q 1 (j, z0) * f q 2 (z0, i)) = z (i, j) := by
      intro z
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul]
      rw [Finset.sum_comm]
      have : ∀ p : Fin n × Fin n,
          ∑ q : Fin r, z p * f q 0 p * (f q 1 (j, z0) * f q 2 (z0, i)) =
            z p * (if p = (i, j) then 1 else 0) := by
        intro p
        rw [← hcoeff p, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => by ring
      simp_rw [this]
      rw [Finset.sum_eq_single (i, j)]
      · simp
      · intro p _ hp; simp [hp]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hx := hrec x
    have hy := hrec y
    rw [hxy] at hx
    exact hx.symm.trans hy
  have hfin := LinearMap.finrank_le_finrank_of_injective hinj
  simp only [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin] at hfin
  calc n ^ 2 = n * n := by ring
    _ ≤ r := hfin

private lemma tensorRank_MMTensor_mem {n : ℕ} :
    ∃ f : Fin (MME.tensorRank (MME.MMTensor F n n n)) → ∀ s : Fin 3, MME.MMSpace F n n n s,
      MME.MMTensor F n n n = ∑ q, tprod F (f q) := by
  have hne : { r | ∃ f : Fin r → ∀ s : Fin 3, MME.MMSpace F n n n s,
      MME.MMTensor F n n n = ∑ q, tprod F (f q) }.Nonempty := by
    let e : Fin (n * n * n) ≃ (Fin n × Fin n) × Fin n :=
      finProdFinEquiv.symm.trans (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl _))
    let G : (Fin n × Fin n) × Fin n → ∀ s : Fin 3, MME.MMSpace F n n n s := fun idx s =>
      match s with
      | ⟨0, _⟩ => (Pi.single (idx.1.1, idx.1.2) 1 : Fin n × Fin n → F)
      | ⟨1, _⟩ => (Pi.single (idx.1.2, idx.2) 1 : Fin n × Fin n → F)
      | ⟨2, _⟩ => (Pi.single (idx.2, idx.1.1) 1 : Fin n × Fin n → F)
    refine ⟨n * n * n, fun idx => G (e idx), ?_⟩
    rw [Equiv.sum_comp e (fun p => tprod F (G p)), MME.MMTensor,
      ← Finset.sum_product', ← Finset.sum_product', Finset.univ_product_univ,
      Finset.univ_product_univ]
    rfl
  exact Nat.sInf_mem hne

/-- Bilinear matrix identity in `MvPolynomial I F` from a rank-`r` tensor
decomposition of `MMTensor F n n n`. -/
private lemma mm_bilinear_identity {n r : ℕ}
    (f : Fin r → ∀ s : Fin 3, MME.MMSpace F n n n s)
    (hf : MME.MMTensor F n n n = ∑ q : Fin r, tprod F (f q))
    {I : Type*} (A B : Fin n → Fin n → MvPolynomial I F) (i k : Fin n) :
    ∑ q : Fin r, C (f q 2 (k, i)) *
        ((∑ a : Fin n, ∑ b : Fin n, C (f q 0 (a, b)) * A a b) *
         (∑ c : Fin n, ∑ d : Fin n, C (f q 1 (c, d)) * B c d)) =
      ∑ j : Fin n, A i j * B j k := by
  have hexpand : ∀ q : Fin r,
      C (f q 2 (k, i)) *
        ((∑ a : Fin n, ∑ b : Fin n, C (f q 0 (a, b)) * A a b) *
         (∑ c : Fin n, ∑ d : Fin n, C (f q 1 (c, d)) * B c d)) =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        C (f q 0 (a, b) * f q 1 (c, d) * f q 2 (k, i)) * (A a b * B c d) := by
    intro q
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [map_mul, map_mul]
    ring
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  have hswap : ∀ a : Fin n,
      (∑ q : Fin r, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        C (f q 0 (a, b) * f q 1 (c, d) * f q 2 (k, i)) * (A a b * B c d)) =
      ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        C (∑ q : Fin r, f q 0 (a, b) * f q 1 (c, d) * f q 2 (k, i)) * (A a b * B c d) := by
    intro a
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [map_sum, Finset.sum_mul]
  simp_rw [hswap]
  have hcoord : ∀ a b c d : Fin n,
      (∑ q : Fin r, f q 0 (a, b) * f q 1 (c, d) * f q 2 (k, i)) =
        if a = i ∧ b = c ∧ d = k then 1 else 0 :=
    fun a b c d => mmTensor_coord_identity f hf (a, b) (c, d) (k, i)
  simp_rw [hcoord]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single k]
      · simp
      · intro d _ hd; simp [hd]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro c _ hc
      refine Finset.sum_eq_zero fun d _ => ?_
      simp [Ne.symm hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ =>
      Finset.sum_eq_zero fun d _ => ?_
    simp [ha]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ## Straight-line program combinators -/

private lemma list_map_sum_toList {α β : Type*} [AddCommMonoid β]
    (s : Finset α) (g : α → β) :
    (s.toList.map g).sum = ∑ x ∈ s, g x := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

private structure ProgState (F : Type u) (I : Type*) where
  regs : ℕ
  prog : Program F I regs

private def pushGate {I : Type*} (s : ProgState F I) (g : Gate F I (Fin s.regs)) :
    ProgState F I :=
  ⟨s.regs + 1, .step s.prog g⟩

private def pushZero {I : Type*} (s : ProgState F I) (g : Gate F I (Fin s.regs)) :
    Fin (pushGate s g).regs :=
  (0 : Fin (s.regs + 1))

private def pushSucc {I : Type*} (s : ProgState F I) (g : Gate F I (Fin s.regs))
    (k : Fin s.regs) : Fin (pushGate s g).regs :=
  k.succ

omit [Field F] in
private lemma pushGate_cost {I : Type*} (s : ProgState F I) (g : Gate F I (Fin s.regs)) :
    (pushGate s g).prog.cost = s.prog.cost + g.cost := rfl

private lemma pushGate_reg_zero {I : Type*} (s : ProgState F I) (g : Gate F I (Fin s.regs)) :
    registerPolynomial (pushGate s g).prog (pushZero s g) =
      gatePolynomial g (registerPolynomial s.prog) := rfl

private lemma pushGate_reg_succ {I : Type*} (s : ProgState F I) (g : Gate F I (Fin s.regs))
    (k : Fin s.regs) :
    registerPolynomial (pushGate s g).prog (pushSucc s g k) = registerPolynomial s.prog k := rfl

private structure LinCombRes (F : Type u) (I : Type*) (r0 : ℕ) where
  state : ProgState F I
  emb : Fin r0 → Fin state.regs
  out : Fin state.regs

/-- Build a linear combination `∑ (c, r) ∈ l, C c * reg s r` on top of `s`,
adding at most `2 * l.length` to the program cost and preserving all existing registers. -/
private lemma exists_buildLinComb {I : Type*} :
    ∀ (s : ProgState F I) (l : List (F × Fin s.regs)),
    ∃ (res : LinCombRes F I s.regs),
      res.state.prog.cost ≤ s.prog.cost + 2 * l.length ∧
      (∀ idx : Fin s.regs, registerPolynomial res.state.prog (res.emb idx) =
        registerPolynomial s.prog idx) ∧
      registerPolynomial res.state.prog res.out =
        (l.map fun p => C p.1 * registerPolynomial s.prog p.2).sum := by
  intro s l
  induction l with
  | nil =>
    let s1 := pushGate s (.constant 0)
    refine ⟨⟨s1, pushSucc s (.constant 0), pushZero s (.constant 0)⟩,
      by simp [s1, pushGate_cost, Gate.cost], fun idx => rfl,
      by simp [s1, pushGate_reg_zero, gatePolynomial]⟩
  | cons p rest ih =>
    rcases p with ⟨c, r⟩
    obtain ⟨⟨s1, emb1, acc1⟩, hcost, hemb, hacc⟩ := ih
    dsimp only at hcost hemb hacc
    let s2 := pushGate s1 (.constant c)
    let r2 : Fin s2.regs := pushSucc s1 (.constant c) (emb1 r)
    let c2 : Fin s2.regs := pushZero s1 (.constant c)
    let acc2 : Fin s2.regs := pushSucc s1 (.constant c) acc1
    let s3 := pushGate s2 (.mul c2 r2)
    let prod3 : Fin s3.regs := pushZero s2 (.mul c2 r2)
    let acc3 : Fin s3.regs := pushSucc s2 (.mul c2 r2) acc2
    let s4 := pushGate s3 (.add prod3 acc3)
    let emb4 : Fin s.regs → Fin s4.regs := fun idx =>
      pushSucc s3 _ (pushSucc s2 _ (pushSucc s1 _ (emb1 idx)))
    refine ⟨⟨s4, emb4, pushZero s3 (.add prod3 acc3)⟩, ?_, ?_, ?_⟩
    · simp only [s4, s3, s2, pushGate_cost, Gate.cost, List.length_cons]
      omega
    · intro idx
      exact hemb idx
    · have h1 : registerPolynomial s1.prog (emb1 r) = registerPolynomial s.prog r := hemb r
      have hc2 : registerPolynomial s2.prog c2 = C c := rfl
      have hr2 : registerPolynomial s2.prog r2 = registerPolynomial s.prog r := h1
      have hacc2 : registerPolynomial s2.prog acc2 = registerPolynomial s1.prog acc1 := rfl
      have hprod3 : registerPolynomial s3.prog prod3 = C c * registerPolynomial s.prog r := by
        rw [pushGate_reg_zero]; simp only [gatePolynomial, hc2, hr2]
      have hacc3 : registerPolynomial s3.prog acc3 = registerPolynomial s1.prog acc1 := hacc2
      have h4 : registerPolynomial s4.prog (pushZero s3 (.add prod3 acc3)) =
          C c * registerPolynomial s.prog r + registerPolynomial s1.prog acc1 := by
        rw [pushGate_reg_zero]; simp only [gatePolynomial, hprod3, hacc3]
      rw [h4, hacc]
      simp

private structure InlineRes (F : Type u) (I₁ : Type*) (r0 r₂ : ℕ) where
  state : ProgState F I₁
  emb : Fin r0 → Fin state.regs
  out : Fin r₂ → Fin state.regs

/-- Inline a program `q : Program F I₂ r₂` on top of `s : ProgState F I₁`,
substituting each input `x : I₂` with register `sub x : Fin s.regs`. -/
private lemma exists_inlineProgram {I₁ I₂ : Type*} :
    ∀ {r₂ : ℕ} (s : ProgState F I₁) (q : Program F I₂ r₂) (sub : I₂ → Fin s.regs),
    ∃ (res : InlineRes F I₁ s.regs r₂),
      res.state.prog.cost ≤ s.prog.cost + q.cost ∧
      (∀ idx : Fin s.regs, registerPolynomial res.state.prog (res.emb idx) =
        registerPolynomial s.prog idx) ∧
      (∀ j : Fin r₂, registerPolynomial res.state.prog (res.out j) =
        MvPolynomial.bind₁ (fun x => registerPolynomial s.prog (sub x))
          (registerPolynomial q j)) := by
  intro r₂ s q sub
  induction q with
  | nil =>
    exact ⟨⟨s, id, Fin.elim0⟩, by simp [Program.cost], fun _ => rfl, fun j => Fin.elim0 j⟩
  | step q' g ih =>
    obtain ⟨⟨s1, emb1, out1⟩, hcost1, hemb1, hout1⟩ := ih
    dsimp only at hcost1 hemb1 hout1
    cases g with
    | constant c =>
      let s2 := pushGate s1 (.constant c)
      refine ⟨⟨s2, fun idx => pushSucc s1 _ (emb1 idx),
        Fin.cases (pushZero s1 (.constant c)) (fun j => pushSucc s1 _ (out1 j))⟩, ?_, ?_, ?_⟩
      · simp only [s2, pushGate_cost, Program.cost, Gate.cost]; omega
      · intro idx; exact hemb1 idx
      · intro j
        refine Fin.cases ?_ ?_ j
        · simp [s2, pushGate_reg_zero, registerPolynomial, gatePolynomial]
        · intro k; exact hout1 k
    | input x =>
      refine ⟨⟨s1, emb1, Fin.cases (emb1 (sub x)) out1⟩, ?_, hemb1, ?_⟩
      · simp only [Program.cost, Gate.cost]; omega
      · intro j
        refine Fin.cases ?_ ?_ j
        · simp [registerPolynomial, gatePolynomial, hemb1]
        · intro k; exact hout1 k
    | add a b =>
      let s2 := pushGate s1 (.add (out1 a) (out1 b))
      refine ⟨⟨s2, fun idx => pushSucc s1 _ (emb1 idx),
        Fin.cases (pushZero s1 _) (fun j => pushSucc s1 _ (out1 j))⟩, ?_, ?_, ?_⟩
      · simp only [s2, pushGate_cost, Program.cost, Gate.cost]; omega
      · intro idx; exact hemb1 idx
      · intro j
        refine Fin.cases ?_ ?_ j
        · simp [s2, pushGate_reg_zero, registerPolynomial, gatePolynomial, hout1, map_add]
        · intro k; exact hout1 k
    | sub a b =>
      let s2 := pushGate s1 (.sub (out1 a) (out1 b))
      refine ⟨⟨s2, fun idx => pushSucc s1 _ (emb1 idx),
        Fin.cases (pushZero s1 _) (fun j => pushSucc s1 _ (out1 j))⟩, ?_, ?_, ?_⟩
      · simp only [s2, pushGate_cost, Program.cost, Gate.cost]; omega
      · intro idx; exact hemb1 idx
      · intro j
        refine Fin.cases ?_ ?_ j
        · simp [s2, pushGate_reg_zero, registerPolynomial, gatePolynomial, hout1, map_sub]
        · intro k; exact hout1 k
    | mul a b =>
      let s2 := pushGate s1 (.mul (out1 a) (out1 b))
      refine ⟨⟨s2, fun idx => pushSucc s1 _ (emb1 idx),
        Fin.cases (pushZero s1 _) (fun j => pushSucc s1 _ (out1 j))⟩, ?_, ?_, ?_⟩
      · simp only [s2, pushGate_cost, Program.cost, Gate.cost]; omega
      · intro idx; exact hemb1 idx
      · intro j
        refine Fin.cases ?_ ?_ j
        · simp [s2, pushGate_reg_zero, registerPolynomial, gatePolynomial, hout1, map_mul]
        · intro k; exact hout1 k

private structure ExtRes (F : Type u) (I : Type*) (r0 : ℕ) where
  state : ProgState F I
  emb : Fin r0 → Fin state.regs

/-- Build input registers for a list of inputs at cost 0. -/
private lemma exists_pushInputs {I : Type*} :
    ∀ (l : List I) (s : ProgState F I),
    ∃ (res : ExtRes F I s.regs),
      res.state.prog.cost = s.prog.cost ∧
      (∀ idx : Fin s.regs, registerPolynomial res.state.prog (res.emb idx) =
        registerPolynomial s.prog idx) ∧
      ∀ x ∈ l, ∃ idx : Fin res.state.regs, registerPolynomial res.state.prog idx = X x := by
  intro l
  induction l with
  | nil => intro s; exact ⟨⟨s, id⟩, by simp⟩
  | cons x xs ih =>
    intro s
    let s1 := pushGate s (.input x)
    obtain ⟨rest, hcost, hemb, hout⟩ := ih s1
    refine ⟨⟨rest.state, fun idx => rest.emb (pushSucc s (.input x) idx)⟩, ?_, ?_, ?_⟩
    · rw [hcost]; simp [s1, pushGate_cost, Gate.cost]
    · intro idx; exact hemb (pushSucc s (.input x) idx)
    · intro y hy
      rcases List.mem_cons.mp hy with hyx | hy'
      · rw [hyx]
        exact ⟨rest.emb (pushZero s (.input x)),
          (hemb (pushZero s (.input x))).trans rfl⟩
      · exact hout y hy'

/-- Build a family of linear combinations indexed by a list `keys : List α`. -/
private lemma exists_buildLinCombFamily {I α : Type*} (k : ℕ) :
    ∀ (keys : List α) (s : ProgState F I) (terms : α → List (F × Fin s.regs)),
    (∀ a ∈ keys, (terms a).length ≤ k) →
    ∃ (res : ExtRes F I s.regs),
      res.state.prog.cost ≤ s.prog.cost + 2 * k * keys.length ∧
      (∀ idx : Fin s.regs, registerPolynomial res.state.prog (res.emb idx) =
        registerPolynomial s.prog idx) ∧
      ∀ a ∈ keys, ∃ idx : Fin res.state.regs,
        registerPolynomial res.state.prog idx =
          ((terms a).map fun p => C p.1 * registerPolynomial s.prog p.2).sum := by
  intro keys
  induction keys with
  | nil => intro s _ _; exact ⟨⟨s, id⟩, by simp⟩
  | cons a as ih =>
    intro s terms hlen
    obtain ⟨⟨s1, emb1, outA⟩, h1, hemb1, hout1⟩ := exists_buildLinComb s (terms a)
    dsimp only at h1 hemb1 hout1
    let terms' : α → List (F × Fin s1.regs) :=
      fun b => (terms b).map fun p => (p.1, emb1 p.2)
    have hlen' : ∀ b ∈ as, (terms' b).length ≤ k := fun b hb => by
      simp only [terms', List.length_map]
      exact hlen b (List.mem_cons_of_mem a hb)
    obtain ⟨rest, h2, hemb2, hout2⟩ := ih s1 terms' hlen'
    refine ⟨⟨rest.state, fun idx => rest.emb (emb1 idx)⟩, ?_, ?_, ?_⟩
    · have hka := hlen a (List.mem_cons_self ..)
      simp only [List.length_cons]
      have : 2 * k * (as.length + 1) = 2 * k + 2 * k * as.length := by ring
      omega
    · intro idx
      exact (hemb2 (emb1 idx)).trans (hemb1 idx)
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact ⟨rest.emb outA, (hemb2 outA).trans hout1⟩
      · obtain ⟨idx, hidx⟩ := hout2 b hb'
        refine ⟨idx, hidx.trans ?_⟩
        simp only [terms', List.map_map]
        congr 1
        refine List.map_congr_left fun p _ => ?_
        change C p.1 * registerPolynomial s1.prog (emb1 p.2) = C p.1 * registerPolynomial s.prog p.2
        rw [hemb1 p.2]

/-- Base `1 × 1` matrix multiplication algorithm of cost `1`. -/
private def algoOne : MatrixAlgorithm F 1 1 1 where
  registers := 3
  program :=
    let p0 : Program F (MatrixInput 1 1 1) 0 := .nil
    let p1 := Program.step p0 (.input (Sum.inl (0, 0)))
    let p2 := Program.step p1 (.input (Sum.inr (0, 0)))
    Program.step p2 (.mul (Fin.succ 0) 0)
  output := fun _ _ => 0

private lemma algoOne_correct : FormalCorrect (algoOne (F := F)) := by
  intro i k
  fin_cases i; fin_cases k
  change (X (Sum.inl (0, 0)) : MvPolynomial (MatrixInput 1 1 1) F) * X (Sum.inr (0, 0)) =
    ∑ j : Fin 1, X (Sum.inl (0, j)) * X (Sum.inr (j, 0))
  simp

omit [Field F] in
private lemma algoOne_cost : (algoOne (F := F)).cost = 1 := rfl

/-- Padding: a formally correct `m × m` algorithm restricts to any `N ≤ m` at no extra cost. -/
private lemma exists_padded_algorithm {N m : ℕ} (hNm : N ≤ m)
    (P : MatrixAlgorithm F m m m) (hP : FormalCorrect P) :
    ∃ Q : MatrixAlgorithm F N N N, FormalCorrect Q ∧ Q.cost ≤ P.cost := by
  let s0 := pushGate (⟨0, .nil⟩ : ProgState F (MatrixInput N N N)) (.constant 0)
  let zeroReg0 : Fin s0.regs := pushZero ⟨0, .nil⟩ (.constant 0)
  let allIn : List (MatrixInput N N N) := (Finset.univ : Finset (MatrixInput N N N)).toList
  obtain ⟨sIn, hsIn_cost, hsIn_emb, hsIn_out⟩ := exists_pushInputs allIn s0
  have hzero : registerPolynomial sIn.state.prog (sIn.emb zeroReg0) = 0 := by
    rw [hsIn_emb zeroReg0]; simp [s0, zeroReg0, pushGate_reg_zero, gatePolynomial]
  have hin : ∀ x : MatrixInput N N N, ∃ idx : Fin sIn.state.regs,
      registerPolynomial sIn.state.prog idx = X x :=
    fun x => hsIn_out x (by simp [allIn])
  choose inReg hinReg using hin
  let sub : MatrixInput m m m → Fin sIn.state.regs := fun inp =>
    match inp with
    | Sum.inl (i, j) =>
      if h : i.1 < N ∧ j.1 < N then inReg (Sum.inl (⟨i.1, h.1⟩, ⟨j.1, h.2⟩)) else sIn.emb zeroReg0
    | Sum.inr (j, k) =>
      if h : j.1 < N ∧ k.1 < N then inReg (Sum.inr (⟨j.1, h.1⟩, ⟨k.1, h.2⟩)) else sIn.emb zeroReg0
  obtain ⟨inlined, h1, _, hinlined_out⟩ := exists_inlineProgram sIn.state P.program sub
  let outFn : Fin N → Fin N → Fin inlined.state.regs := fun i k =>
    inlined.out (P.output ⟨i.1, lt_of_lt_of_le i.2 hNm⟩ ⟨k.1, lt_of_lt_of_le k.2 hNm⟩)
  refine ⟨⟨inlined.state.regs, inlined.state.prog, outFn⟩, ?_, ?_⟩
  · intro i k
    simp only [outFn]
    rw [hinlined_out, hP, map_sum]
    have hterm : ∀ j : Fin m,
        MvPolynomial.bind₁ (fun x => registerPolynomial sIn.state.prog (sub x))
          (X (Sum.inl (⟨i.1, lt_of_lt_of_le i.2 hNm⟩, j)) *
           X (Sum.inr (j, ⟨k.1, lt_of_lt_of_le k.2 hNm⟩))) =
        if hj : j.1 < N then
          X (Sum.inl (i, ⟨j.1, hj⟩)) * X (Sum.inr (⟨j.1, hj⟩, k))
        else 0 := by
      intro j
      rw [map_mul, bind₁_X_right, bind₁_X_right]
      by_cases hj : j.1 < N
      · rw [dif_pos hj]
        simp only [sub, i.2, k.2, hj, and_self, ↓reduceDIte, hinReg]
      · rw [dif_neg hj]
        simp only [sub, hj, and_false, false_and, ↓reduceDIte, hzero, mul_zero]
    simp_rw [hterm]
    have hsplit : (∑ j : Fin m, if hj : j.1 < N then
        X (Sum.inl (i, ⟨j.1, hj⟩)) * X (Sum.inr (⟨j.1, hj⟩, k)) else
        (0 : MvPolynomial (MatrixInput N N N) F)) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < N),
        if hj : j.1 < N then X (Sum.inl (i, ⟨j.1, hj⟩)) * X (Sum.inr (⟨j.1, hj⟩, k)) else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j.1 < N <;> simp [hj]
    rw [hsplit]
    refine Finset.sum_nbij (fun j : Fin m => if hj : j.1 < N then ⟨j.1, hj⟩ else ⟨0, lt_of_le_of_lt (Nat.zero_le _) i.2⟩)
      ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_univ _
    · intro j₁ hj₁ j₂ hj₂ hEq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
      simp only [dif_pos hj₁, dif_pos hj₂, Fin.mk.injEq] at hEq
      exact Fin.ext hEq
    · intro j _
      refine ⟨⟨j.1, lt_of_lt_of_le j.2 hNm⟩, ?_, ?_⟩
      · simp [j.2]
      · simp [j.2]
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp [hj]
  · have h0 : s0.prog.cost = 0 := rfl
    change inlined.state.prog.cost ≤ P.program.cost
    omega

set_option maxHeartbeats 400000 in
/-- One block-recursion step: given a rank-`r` tensor decomposition of `MMTensor F n n n`
and a formally correct `m × m` algorithm `P`, construct a formally correct `(n * m) × (n * m)`
algorithm of cost at most `r * P.cost + 6 * r * n^2 * m^2`. -/
private lemma block_recursion_step {n r m : ℕ}
    (f : Fin r → ∀ s : Fin 3, MME.MMSpace F n n n s)
    (hf : MME.MMTensor F n n n = ∑ q : Fin r, tprod F (f q))
    (P : MatrixAlgorithm F m m m) (hP : FormalCorrect P) :
    ∃ Q : MatrixAlgorithm F (n * m) (n * m) (n * m),
      FormalCorrect Q ∧ Q.cost ≤ r * P.cost + 6 * r * n ^ 2 * m ^ 2 := by
  let e : Fin n × Fin m ≃ Fin (n * m) := finProdFinEquiv
  let I := MatrixInput (n * m) (n * m) (n * m)
  let allIn : List I := (Finset.univ : Finset I).toList
  obtain ⟨sIn, hsIn_cost, _, hsIn_out⟩ := exists_pushInputs allIn (⟨0, .nil⟩ : ProgState F I)
  have hin : ∀ x : I, ∃ idx : Fin sIn.state.regs, registerPolynomial sIn.state.prog idx = X x :=
    fun x => hsIn_out x (by simp [allIn])
  choose inReg hinReg using hin
  let pairsN : List (Fin n × Fin n) := (Finset.univ : Finset (Fin n × Fin n)).toList
  let pairsM : List (Fin m × Fin m) := (Finset.univ : Finset (Fin m × Fin m)).toList
  have hpairsN_len : pairsN.length = n * n := by simp [pairsN]
  have hpairsM_len : pairsM.length = m * m := by simp [pairsM]
  have hsum_pairsN : ∀ (g : Fin n × Fin n → MvPolynomial I F),
      (pairsN.map g).sum = ∑ a : Fin n, ∑ b : Fin n, g (a, b) := by
    intro g
    rw [list_map_sum_toList, Fintype.sum_prod_type]
  have buildProducts : ∀ (t : ℕ) (ht : t ≤ r),
      ∃ (s : ProgState F I) (emb : Fin sIn.state.regs → Fin s.regs)
        (W : Fin t → Fin m → Fin m → Fin s.regs),
        s.prog.cost ≤ t * (P.cost + 4 * n ^ 2 * m ^ 2) ∧
        (∀ idx, registerPolynomial s.prog (emb idx) = registerPolynomial sIn.state.prog idx) ∧
        (∀ (q : Fin t) (i' k' : Fin m),
          registerPolynomial s.prog (W q i' k') =
            ∑ j' : Fin m,
              (∑ a : Fin n, ∑ b : Fin n,
                C (f ⟨q.1, lt_of_lt_of_le q.2 ht⟩ 0 (a, b)) * X (Sum.inl (e (a, i'), e (b, j')))) *
              (∑ c : Fin n, ∑ d : Fin n,
                C (f ⟨q.1, lt_of_lt_of_le q.2 ht⟩ 1 (c, d)) * X (Sum.inr (e (c, j'), e (d, k'))))) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨sIn.state, id, fun q => Fin.elim0 q, ?_, fun _ => rfl, fun q => Fin.elim0 q⟩
      rw [hsIn_cost]; simp [Program.cost]
    | succ t ih =>
      intro ht
      obtain ⟨s1, emb1, W1, hcost1, hemb1, hW1⟩ := ih (Nat.le_of_succ_le ht)
      let qLast : Fin r := ⟨t, ht⟩
      let termsU : Fin m × Fin m → List (F × Fin s1.regs) := fun ij =>
        pairsN.map fun ab => (f qLast 0 ab, emb1 (inReg (Sum.inl (e (ab.1, ij.1), e (ab.2, ij.2)))))
      have hlenU : ∀ ij ∈ pairsM, (termsU ij).length ≤ n * n := fun ij _ => by
        simp [termsU, hpairsN_len]
      obtain ⟨sU, hcU, hsU_emb, hsU_out⟩ := exists_buildLinCombFamily (n * n) pairsM s1 termsU hlenU
      have hU_ex : ∀ ij : Fin m × Fin m, ∃ idx : Fin sU.state.regs,
          registerPolynomial sU.state.prog idx =
            ∑ a : Fin n, ∑ b : Fin n,
              C (f qLast 0 (a, b)) * X (Sum.inl (e (a, ij.1), e (b, ij.2))) := by
        intro ij
        obtain ⟨idx, hidx⟩ := hsU_out ij (by simp [pairsM])
        refine ⟨idx, hidx.trans ?_⟩
        simp only [termsU, List.map_map]
        have hfun : ((fun p : F × Fin s1.regs => C p.1 * registerPolynomial s1.prog p.2) ∘
            (fun ab : Fin n × Fin n => (f qLast 0 ab, emb1 (inReg (Sum.inl (e (ab.1, ij.1), e (ab.2, ij.2))))))) =
            (fun ab : Fin n × Fin n => C (f qLast 0 ab) * X (Sum.inl (e (ab.1, ij.1), e (ab.2, ij.2)))) := by
          funext ab; simp [Function.comp, hemb1, hinReg]
        rw [hfun, hsum_pairsN]
      choose regU hregU using hU_ex
      let termsV : Fin m × Fin m → List (F × Fin sU.state.regs) := fun jk =>
        pairsN.map fun cd => (f qLast 1 cd, sU.emb (emb1 (inReg (Sum.inr (e (cd.1, jk.1), e (cd.2, jk.2))))))
      have hlenV : ∀ jk ∈ pairsM, (termsV jk).length ≤ n * n := fun jk _ => by
        simp [termsV, hpairsN_len]
      obtain ⟨sV, hcV, hsV_emb, hsV_out⟩ := exists_buildLinCombFamily (n * n) pairsM sU.state termsV hlenV
      have hV_ex : ∀ jk : Fin m × Fin m, ∃ idx : Fin sV.state.regs,
          registerPolynomial sV.state.prog idx =
            ∑ c : Fin n, ∑ d : Fin n,
              C (f qLast 1 (c, d)) * X (Sum.inr (e (c, jk.1), e (d, jk.2))) := by
        intro jk
        obtain ⟨idx, hidx⟩ := hsV_out jk (by simp [pairsM])
        refine ⟨idx, hidx.trans ?_⟩
        simp only [termsV, List.map_map]
        have hfun : ((fun p : F × Fin sU.state.regs => C p.1 * registerPolynomial sU.state.prog p.2) ∘
            (fun cd : Fin n × Fin n => (f qLast 1 cd, sU.emb (emb1 (inReg (Sum.inr (e (cd.1, jk.1), e (cd.2, jk.2)))))))) =
            (fun cd : Fin n × Fin n => C (f qLast 1 cd) * X (Sum.inr (e (cd.1, jk.1), e (cd.2, jk.2)))) := by
          funext cd
          change C (f qLast 1 cd) * registerPolynomial sU.state.prog (sU.emb (emb1 (inReg _))) = _
          rw [hsU_emb, hemb1, hinReg]
        rw [hfun, hsum_pairsN]
      choose regV hregV using hV_ex
      let sub : MatrixInput m m m → Fin sV.state.regs := fun inp =>
        match inp with
        | Sum.inl ij => sV.emb (regU ij)
        | Sum.inr jk => regV jk
      obtain ⟨sP, hcP, hsP_emb, hsP_out⟩ := exists_inlineProgram sV.state P.program sub
      let embNew : Fin sIn.state.regs → Fin sP.state.regs :=
        fun idx => sP.emb (sV.emb (sU.emb (emb1 idx)))
      let WNew : Fin (t + 1) → Fin m → Fin m → Fin sP.state.regs :=
        Fin.snoc (α := fun _ => Fin m → Fin m → Fin sP.state.regs)
          (fun q i' k' => sP.emb (sV.emb (sU.emb (W1 q i' k'))))
          (fun i' k' => sP.out (P.output i' k'))
      refine ⟨sP.state, embNew, WNew, ?_, ?_, ?_⟩
      · rw [hpairsM_len] at hcU hcV
        have hmul : 2 * (n * n) * (m * m) + 2 * (n * n) * (m * m) = 4 * n ^ 2 * m ^ 2 := by ring
        have hstep : (t + 1) * (P.cost + 4 * n ^ 2 * m ^ 2) =
            t * (P.cost + 4 * n ^ 2 * m ^ 2) + P.cost + 4 * n ^ 2 * m ^ 2 := by ring
        change sP.state.prog.cost ≤ _
        have hcP' : sP.state.prog.cost ≤ sV.state.prog.cost + P.cost := hcP
        omega
      · intro idx
        exact (hsP_emb _).trans ((hsV_emb _).trans ((hsU_emb _).trans (hemb1 idx)))
      · intro q i' k'
        refine Fin.lastCases ?_ ?_ q
        · simp only [WNew, Fin.snoc_last]
          rw [hsP_out, hP, map_sum]
          refine Finset.sum_congr rfl fun j' _ => ?_
          rw [map_mul, bind₁_X_right, bind₁_X_right]
          simp only [sub, hsV_emb, hregU, hregV]
          rfl
        · intro q'
          simp only [WNew, Fin.snoc_castSucc]
          exact (hsP_emb _).trans ((hsV_emb _).trans ((hsU_emb _).trans (hW1 q' i' k')))
  obtain ⟨sProd, _, W, hcostProd, _, hW⟩ := buildProducts r (le_refl r)
  let allOut : List (Fin (n * m) × Fin (n * m)) :=
    (Finset.univ : Finset (Fin (n * m) × Fin (n * m))).toList
  let qs : List (Fin r) := (Finset.univ : Finset (Fin r)).toList
  have hqs_len : qs.length = r := by simp [qs]
  have hallOut_len : allOut.length = (n * m) * (n * m) := by simp [allOut]
  let termsOut : Fin (n * m) × Fin (n * m) → List (F × Fin sProd.regs) := fun ik =>
    let ii := e.symm ik.1
    let kk := e.symm ik.2
    qs.map fun q => (f q 2 (kk.1, ii.1), W q ii.2 kk.2)
  have hlenOut : ∀ ik ∈ allOut, (termsOut ik).length ≤ r := fun ik _ => by
    simp [termsOut, hqs_len]
  obtain ⟨sFinal, hcF, _, hsFinal_out⟩ := exists_buildLinCombFamily r allOut sProd termsOut hlenOut
  have hOut_ex : ∀ (i k : Fin (n * m)), ∃ idx : Fin sFinal.state.regs,
      registerPolynomial sFinal.state.prog idx =
        ∑ j : Fin (n * m), X (Sum.inl (i, j)) * X (Sum.inr (j, k)) := by
    intro i k
    obtain ⟨idx, hidx⟩ := hsFinal_out (i, k) (by simp [allOut])
    refine ⟨idx, hidx.trans ?_⟩
    set ii := e.symm i
    set kk := e.symm k
    have hi_eq : e (ii.1, ii.2) = i := e.apply_symm_apply i
    have hk_eq : e (kk.1, kk.2) = k := e.apply_symm_apply k
    simp only [termsOut, List.map_map]
    have hsum_q :
        (qs.map ((fun p : F × Fin sProd.regs => C p.1 * registerPolynomial sProd.prog p.2) ∘
          fun q : Fin r => (f q 2 (kk.1, ii.1), W q ii.2 kk.2))).sum =
        ∑ q : Fin r, C (f q 2 (kk.1, ii.1)) * registerPolynomial sProd.prog (W q ii.2 kk.2) := by
      exact list_map_sum_toList (Finset.univ : Finset (Fin r))
        (fun q => C (f q 2 (kk.1, ii.1)) * registerPolynomial sProd.prog (W q ii.2 kk.2))
    rw [hsum_q]
    simp_rw [hW]
    refine (Finset.sum_congr rfl fun q _ => Finset.mul_sum ..).trans ?_
    rw [Finset.sum_comm]
    have hinner : ∀ j' : Fin m,
        (∑ q : Fin r, C (f q 2 (kk.1, ii.1)) *
          ((∑ a : Fin n, ∑ b : Fin n, C (f q 0 (a, b)) * X (Sum.inl (e (a, ii.2), e (b, j')))) *
           (∑ c : Fin n, ∑ d : Fin n, C (f q 1 (c, d)) * X (Sum.inr (e (c, j'), e (d, kk.2)))))) =
        ∑ j : Fin n, X (Sum.inl (i, e (j, j'))) *
          X (Sum.inr (e (j, j'), k)) := by
      intro j'
      have h := mm_bilinear_identity f hf
        (fun a b => X (Sum.inl (e (a, ii.2), e (b, j'))))
        (fun c d => X (Sum.inr (e (c, j'), e (d, kk.2)))) ii.1 kk.1
      rw [h]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hi_eq, hk_eq]
    have houter : (∑ j' : Fin m, ∑ q : Fin r, C (f q 2 (kk.1, ii.1)) *
          ((∑ a : Fin n, ∑ b : Fin n, C (f ⟨q.1, lt_of_lt_of_le q.2 (le_refl r)⟩ 0 (a, b)) *
              X (Sum.inl (e (a, ii.2), e (b, j')))) *
           (∑ c : Fin n, ∑ d : Fin n, C (f ⟨q.1, lt_of_lt_of_le q.2 (le_refl r)⟩ 1 (c, d)) *
              X (Sum.inr (e (c, j'), e (d, kk.2)))))) =
        ∑ j' : Fin m, ∑ j : Fin n, X (Sum.inl (i, e (j, j'))) * X (Sum.inr (e (j, j'), k)) := by
      refine Finset.sum_congr rfl fun j' _ => ?_
      simpa only [Fin.eta] using hinner j'
    rw [houter, Finset.sum_comm]
    calc (∑ y : Fin n, ∑ x : Fin m, X (Sum.inl (i, e (y, x))) * X (Sum.inr (e (y, x), k)))
        = ∑ p : Fin n × Fin m, X (Sum.inl (i, e p)) * X (Sum.inr (e p, k)) :=
            (Fintype.sum_prod_type (fun p : Fin n × Fin m =>
              X (Sum.inl (i, e p)) * X (Sum.inr (e p, k)))).symm
      _ = ∑ j : Fin (n * m), X (Sum.inl (i, j)) * X (Sum.inr (j, k)) :=
            Equiv.sum_comp e (fun j : Fin (n * m) => X (Sum.inl (i, j)) * X (Sum.inr (j, k)))
  choose outReg houtReg using hOut_ex
  refine ⟨⟨sFinal.state.regs, sFinal.state.prog, outReg⟩, houtReg, ?_⟩
  rw [hallOut_len] at hcF
  have hmul : r * (P.cost + 4 * n ^ 2 * m ^ 2) + 2 * r * (n * m * (n * m)) =
      r * P.cost + 6 * r * n ^ 2 * m ^ 2 := by ring
  change sFinal.state.prog.cost ≤ _
  omega

private lemma cast_algorithm {a b : ℕ} (h : a = b)
    (P : MatrixAlgorithm F a a a) (hP : FormalCorrect P) :
    ∃ Q : MatrixAlgorithm F b b b, FormalCorrect Q ∧ Q.cost = P.cost := by
  subst h
  exact ⟨P, hP, rfl⟩

/-- Iterating `block_recursion_step` `d` times gives a `(n^d) × (n^d)` algorithm of cost
at most `(1 + 6 * r * n^2 * d) * r^d` whenever `n^2 ≤ r`. -/
private lemma exists_pow_algorithm {n r : ℕ}
    (f : Fin r → ∀ s : Fin 3, MME.MMSpace F n n n s)
    (hf : MME.MMTensor F n n n = ∑ q : Fin r, tprod F (f q))
    (hr1 : 1 ≤ r) (hr2 : n ^ 2 ≤ r) :
    ∀ d : ℕ, ∃ P : MatrixAlgorithm F (n ^ d) (n ^ d) (n ^ d),
      FormalCorrect P ∧ P.cost ≤ (1 + 6 * r * n ^ 2 * d) * r ^ d := by
  intro d
  induction d with
  | zero =>
    refine ⟨algoOne (F := F), algoOne_correct, ?_⟩
    simp [algoOne_cost]
  | succ d ih =>
    obtain ⟨Pm, hPm, hcostm⟩ := ih
    obtain ⟨Q, hQ, hcostQ⟩ := block_recursion_step f hf Pm hPm
    obtain ⟨Q', hQ', hQ'_cost⟩ := cast_algorithm (pow_succ' n d).symm Q hQ
    refine ⟨Q', hQ', ?_⟩
    rw [hQ'_cost]
    have hpow_le : (n ^ d) ^ 2 ≤ r ^ d := by
      calc (n ^ d) ^ 2 = (n ^ 2) ^ d := by rw [← pow_mul, mul_comm, pow_mul]
        _ ≤ r ^ d := Nat.pow_le_pow_left hr2 d
    have hrpow : r ^ d ≤ r ^ (d + 1) := by
      rw [pow_succ]
      exact Nat.le_mul_of_pos_right _ (by omega)
    calc Q.cost
        ≤ r * Pm.cost + 6 * r * n ^ 2 * (n ^ d) ^ 2 := hcostQ
      _ ≤ r * ((1 + 6 * r * n ^ 2 * d) * r ^ d) + 6 * r * n ^ 2 * r ^ d := by
          have h1 : r * Pm.cost ≤ r * ((1 + 6 * r * n ^ 2 * d) * r ^ d) :=
            Nat.mul_le_mul_left r hcostm
          have h2 : 6 * r * n ^ 2 * (n ^ d) ^ 2 ≤ 6 * r * n ^ 2 * r ^ d :=
            Nat.mul_le_mul_left _ hpow_le
          omega
      _ ≤ (1 + 6 * r * n ^ 2 * d) * r ^ (d + 1) + 6 * r * n ^ 2 * r ^ (d + 1) := by
          have h1 : r * ((1 + 6 * r * n ^ 2 * d) * r ^ d) = (1 + 6 * r * n ^ 2 * d) * r ^ (d + 1) := by
            rw [pow_succ]; ring
          have h2 : 6 * r * n ^ 2 * r ^ d ≤ 6 * r * n ^ 2 * r ^ (d + 1) :=
            Nat.mul_le_mul_left _ hrpow
          omega
      _ = (1 + 6 * r * n ^ 2 * (d + 1)) * r ^ (d + 1) := by ring

/-- For any `n ≥ 2`, the exponent `log (tensorRank (MMTensor F n n n)) / log n` is formally admissible. -/
private lemma formalAdmissible_log_rank {n : ℕ} (hn : 1 < n) :
    FormalAdmissibleExponent F 1 1 1
      (Real.log (MME.tensorRank (MME.MMTensor F n n n) : ℝ) / Real.log (n : ℝ)) := by
  set r := MME.tensorRank (MME.MMTensor F n n n) with hr_def
  obtain ⟨f, hf⟩ := tensorRank_MMTensor_mem (F := F) (n := n)
  have hr2 : n ^ 2 ≤ r := sq_le_of_decomp f hf
  have hr1 : 1 ≤ r := by
    have : 4 ≤ n ^ 2 := by nlinarith
    omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hn_real : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_real
  set τ : ℝ := Real.log (r : ℝ) / Real.log (n : ℝ)
  have hnr_eq : (n : ℝ) ^ τ = (r : ℝ) := by
    rw [Real.rpow_def_of_pos hn_pos]
    have : Real.log (n : ℝ) * τ = Real.log (r : ℝ) := by
      dsimp [τ]; field_simp [ne_of_gt hlogn_pos]
    rw [this, Real.exp_log hr_pos]
  intro ε hε
  let K0 : ℝ := 6 * (r : ℝ) * (n : ℝ) ^ 2
  let C : ℝ := (r : ℝ) * (1 + K0 * (1 + 1 / (ε * Real.log (n : ℝ))))
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun N hN => ?_⟩
  rw [show wireDimension N 1 = N from by simp [wireDimension]]
  set d : ℕ := Nat.clog n N with hd_def
  have hNd : N ≤ n ^ d := Nat.le_pow_clog hn N
  obtain ⟨Pd, hPd, hcostd⟩ := exists_pow_algorithm f hf hr1 hr2 d
  obtain ⟨PN, hPN, hcostN⟩ := exists_padded_algorithm hNd Pd hPd
  refine ⟨PN, hPN, ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hnd_le : (n ^ d : ℝ) ≤ (n : ℝ) * (N : ℝ) := by
    by_cases hd0 : d = 0
    · rw [hd0, pow_zero]
      have : (1 : ℝ) ≤ (n : ℝ) * (N : ℝ) := by nlinarith
      exact this
    · have hN_gt1 : 1 < N := by
        by_contra hle
        have hN1 : N = 1 := by omega
        subst hN1
        simp [Nat.clog_one_right] at hd_def
        exact hd0 hd_def
      have hlt : n ^ (d - 1) < N := Nat.pow_pred_clog_lt_self hn hN_gt1
      have h1 : n ^ d = n * n ^ (d - 1) := by
        cases hd : d with
        | zero => exact absurd hd hd0
        | succ k => simp [pow_succ']
      have h2 : n ^ d ≤ n * N := by rw [h1]; exact Nat.mul_le_mul_left n (le_of_lt hlt)
      exact_mod_cast h2
  have hrd_le : (r : ℝ) ^ d ≤ (r : ℝ) * (N : ℝ) ^ τ := by
    have hτ_nonneg : 0 ≤ τ := div_nonneg (Real.log_nonneg (by exact_mod_cast hr1)) (le_of_lt hlogn_pos)
    have h1 : (r : ℝ) ^ d = ((n : ℝ) ^ d) ^ τ := by
      rw [← hnr_eq, ← Real.rpow_natCast ((n : ℝ) ^ τ) d, ← Real.rpow_natCast (n : ℝ) d,
        ← Real.rpow_mul (le_of_lt hn_pos), ← Real.rpow_mul (le_of_lt hn_pos), mul_comm]
    rw [h1]
    have h2 : ((n : ℝ) ^ d) ^ τ ≤ ((n : ℝ) * (N : ℝ)) ^ τ :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hnd_le) hτ_nonneg
    rw [Real.mul_rpow (le_of_lt hn_pos) (le_of_lt hN_pos), hnr_eq] at h2
    exact h2
  have hd_le : (d : ℝ) ≤ 1 + (N : ℝ) ^ ε / (ε * Real.log (n : ℝ)) := by
    by_cases hd0 : d = 0
    · rw [hd0, Nat.cast_zero]; positivity
    · have hN_gt1 : 1 < N := by
        by_contra hle
        have hN1 : N = 1 := by omega
        subst hN1
        simp [Nat.clog_one_right] at hd_def
        exact hd0 hd_def
      have hlt : (n : ℝ) ^ (d - 1) < (N : ℝ) := by
        exact_mod_cast Nat.pow_pred_clog_lt_self hn hN_gt1
      have hlog_lt : ((d - 1 : ℕ) : ℝ) * Real.log (n : ℝ) < Real.log (N : ℝ) := by
        rw [← Real.log_pow]
        exact Real.log_lt_log (by positivity) hlt
      have hlogN_le : Real.log (N : ℝ) ≤ (N : ℝ) ^ ε / ε := by
        have h1 : ε * Real.log (N : ℝ) ≤ Real.exp (ε * Real.log (N : ℝ)) :=
          le_trans (by linarith : ε * Real.log (N : ℝ) ≤ ε * Real.log (N : ℝ) + 1)
            (Real.add_one_le_exp _)
        have h2 : Real.exp (ε * Real.log (N : ℝ)) = (N : ℝ) ^ ε := by
          rw [Real.rpow_def_of_pos hN_pos, mul_comm]
        rw [h2] at h1
        exact (le_div_iff₀ hε).mpr (by linarith)
      have hd_sub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      rw [hd_sub] at hlog_lt
      have hdiv : (d : ℝ) - 1 < Real.log (N : ℝ) / Real.log (n : ℝ) :=
        (lt_div_iff₀ hlogn_pos).mpr hlog_lt
      have hdiv2 : Real.log (N : ℝ) / Real.log (n : ℝ) ≤ (N : ℝ) ^ ε / (ε * Real.log (n : ℝ)) := by
        rw [div_mul_eq_div_div]
        exact div_le_div_of_nonneg_right hlogN_le (le_of_lt hlogn_pos)
      linarith
  have hNeps_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ε := Real.one_le_rpow hN_ge1 (le_of_lt hε)
  have hfactor_le : 1 + K0 * (d : ℝ) ≤ (1 + K0 * (1 + 1 / (ε * Real.log (n : ℝ)))) * (N : ℝ) ^ ε := by
    have hK0_nonneg : 0 ≤ K0 := by positivity
    have h1 : 1 + K0 * (d : ℝ) ≤ 1 + K0 * (1 + (N : ℝ) ^ ε / (ε * Real.log (n : ℝ))) := by
      nlinarith
    have h2 : 1 + K0 * (1 + (N : ℝ) ^ ε / (ε * Real.log (n : ℝ))) ≤
        (1 + K0 * (1 + 1 / (ε * Real.log (n : ℝ)))) * (N : ℝ) ^ ε := by
      have hdiv_eq : (N : ℝ) ^ ε / (ε * Real.log (n : ℝ)) =
          (1 / (ε * Real.log (n : ℝ))) * (N : ℝ) ^ ε := by ring
      rw [hdiv_eq]
      nlinarith
    linarith
  have hcost_real : (PN.cost : ℝ) ≤ (1 + K0 * (d : ℝ)) * (r : ℝ) ^ d := by
    have h1 : PN.cost ≤ (1 + 6 * r * n ^ 2 * d) * r ^ d := le_trans hcostN hcostd
    have h2 : (PN.cost : ℝ) ≤ ((1 + 6 * r * n ^ 2 * d) * r ^ d : ℕ) := by exact_mod_cast h1
    push_cast [K0] at h2 ⊢
    exact h2
  calc (PN.cost : ℝ)
      ≤ (1 + K0 * (d : ℝ)) * (r : ℝ) ^ d := hcost_real
    _ ≤ ((1 + K0 * (1 + 1 / (ε * Real.log (n : ℝ)))) * (N : ℝ) ^ ε) * ((r : ℝ) * (N : ℝ) ^ τ) :=
        mul_le_mul hfactor_le hrd_le (by positivity) (by positivity)
    _ = C * ((N : ℝ) ^ τ * (N : ℝ) ^ ε) := by dsimp [C]; ring
    _ = C * (N : ℝ) ^ (τ + ε) := by rw [Real.rpow_add hN_pos]

private lemma formalAdmissible_three' : FormalAdmissibleExponent F 1 1 1 3 := by
  have h2 := formalAdmissible_log_rank (F := F) (n := 2) (by norm_num)
  have hr2_le : MME.tensorRank (MME.MMTensor F 2 2 2) ≤ 2 * 2 * 2 := by
    let e : Fin (2 * 2 * 2) ≃ (Fin 2 × Fin 2) × Fin 2 :=
      finProdFinEquiv.symm.trans (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl _))
    let G : (Fin 2 × Fin 2) × Fin 2 → ∀ s : Fin 3, MME.MMSpace F 2 2 2 s := fun idx s =>
      match s with
      | ⟨0, _⟩ => (Pi.single (idx.1.1, idx.1.2) 1 : Fin 2 × Fin 2 → F)
      | ⟨1, _⟩ => (Pi.single (idx.1.2, idx.2) 1 : Fin 2 × Fin 2 → F)
      | ⟨2, _⟩ => (Pi.single (idx.2, idx.1.1) 1 : Fin 2 × Fin 2 → F)
    apply Nat.sInf_le
    refine ⟨fun idx => G (e idx), ?_⟩
    rw [Equiv.sum_comp e (fun p => tprod F (G p)), MME.MMTensor,
      ← Finset.sum_product', ← Finset.sum_product', Finset.univ_product_univ,
      Finset.univ_product_univ]
    rfl
  have htau_le : Real.log (MME.tensorRank (MME.MMTensor F 2 2 2) : ℝ) / Real.log (2 : ℝ) ≤ 3 := by
    have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    rw [div_le_iff₀ hlog2]
    have h8 : (3 : ℝ) * Real.log (2 : ℝ) = Real.log (8 : ℝ) := by
      have : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
      rw [this, Real.log_pow]; norm_num
    rw [h8]
    obtain ⟨f, hf⟩ := tensorRank_MMTensor_mem (F := F) (n := 2)
    have hr_pos : (0 : ℝ) < (MME.tensorRank (MME.MMTensor F 2 2 2) : ℝ) := by
      have := sq_le_of_decomp f hf
      exact_mod_cast (by omega : 0 < MME.tensorRank (MME.MMTensor F 2 2 2))
    exact Real.log_le_log hr_pos (by exact_mod_cast hr2_le)
  intro ε hε
  obtain ⟨C, hC_pos, hC⟩ := h2 ε hε
  refine ⟨C, hC_pos, fun N hN => ?_⟩
  obtain ⟨P, hP, hcost⟩ := hC N hN
  refine ⟨P, hP, le_trans hcost ?_⟩
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by linarith)) (le_of_lt hC_pos)

private lemma formalAdmissible_bddBelow :
    BddBelow {τ : ℝ | FormalAdmissibleExponent F 1 1 1 τ} := by
  refine ⟨0, fun τ hτ => ?_⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨C, hC_pos, hC⟩ := hτ (-τ / 2) (by linarith)
  have hneg : τ + (-τ / 2) = τ / 2 := by ring
  have hpos_exp : 0 < -τ / 2 := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 ((C + 1) ^ (2 / (-τ))))
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
    have : (1 : ℕ) < N := by exact_mod_cast this
    omega
  have hCN := hC N hN1
  rw [show wireDimension N 1 = N from by simp [wireDimension]] at hCN
  obtain ⟨P, hP, hcost⟩ := hCN
  have hcost_ge1 : 1 ≤ P.cost := by
    by_contra hc0
    have h0 : P.cost = 0 := by omega
    have hdeg : ∀ {r : ℕ} (prog : Program F (MatrixInput N N N) r),
        prog.cost = 0 → ∀ idx : Fin r,
          (registerPolynomial prog idx).coeff
            (Finsupp.single (Sum.inl ((⟨0, hN1⟩ : Fin N), (⟨0, hN1⟩ : Fin N))) 1 +
             Finsupp.single (Sum.inr ((⟨0, hN1⟩ : Fin N), (⟨0, hN1⟩ : Fin N))) 1) = 0 := by
      intro r prog
      induction prog with
      | nil => intro _ idx; exact Fin.elim0 idx
      | step p g ih =>
        intro hpc idx
        cases g with
        | constant c =>
          refine Fin.cases ?_ (ih (by simpa [Program.cost, Gate.cost] using hpc)) idx
          simp only [registerPolynomial, Fin.cases_zero, gatePolynomial, MvPolynomial.coeff_C]
          have hne : (0 : MatrixInput N N N →₀ ℕ) ≠
              Finsupp.single (Sum.inl ((⟨0, hN1⟩ : Fin N), (⟨0, hN1⟩ : Fin N)) : MatrixInput N N N) 1 +
              Finsupp.single (Sum.inr ((⟨0, hN1⟩ : Fin N), (⟨0, hN1⟩ : Fin N)) : MatrixInput N N N) 1 := by
            intro h; have := congrArg (fun f => f (Sum.inl (⟨0, hN1⟩, ⟨0, hN1⟩))) h; simp at this
          simp [hne]
        | input inp =>
          refine Fin.cases ?_ (ih (by simpa [Program.cost, Gate.cost] using hpc)) idx
          simp only [registerPolynomial, Fin.cases_zero, gatePolynomial, MvPolynomial.coeff_X]
          have hne : Finsupp.single inp 1 ≠
              Finsupp.single (Sum.inl ((⟨0, hN1⟩ : Fin N), (⟨0, hN1⟩ : Fin N)) : MatrixInput N N N) 1 +
              Finsupp.single (Sum.inr ((⟨0, hN1⟩ : Fin N), (⟨0, hN1⟩ : Fin N)) : MatrixInput N N N) 1 := by
            intro h
            cases inp with
            | inl _ => have := congrArg (fun f => f (Sum.inr (⟨0, hN1⟩, ⟨0, hN1⟩))) h; simp at this
            | inr _ => have := congrArg (fun f => f (Sum.inl (⟨0, hN1⟩, ⟨0, hN1⟩))) h; simp at this
          simp [hne]
        | add _ _ => simp [Program.cost, Gate.cost] at hpc
        | sub _ _ => simp [Program.cost, Gate.cost] at hpc
        | mul _ _ => simp [Program.cost, Gate.cost] at hpc
    have hz := hdeg P.program h0 (P.output ⟨0, hN1⟩ ⟨0, hN1⟩)
    rw [hP ⟨0, hN1⟩ ⟨0, hN1⟩, MvPolynomial.coeff_sum] at hz
    let z0 : Fin N := ⟨0, hN1⟩
    have hone : ∑ j : Fin N,
        (X (Sum.inl (z0, j)) * X (Sum.inr (j, z0)) : MvPolynomial (MatrixInput N N N) F).coeff
          (Finsupp.single (Sum.inl (z0, z0)) 1 + Finsupp.single (Sum.inr (z0, z0)) 1) = 1 := by
      rw [Finset.sum_eq_single z0]
      · rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul,
          MvPolynomial.coeff_monomial]
        simp
      · intro j _ hj
        rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul,
          MvPolynomial.coeff_monomial]
        have hne : Finsupp.single (Sum.inl (z0, j) : MatrixInput N N N) 1 +
            Finsupp.single (Sum.inr (j, z0) : MatrixInput N N N) 1 ≠
            Finsupp.single (Sum.inl (z0, z0) : MatrixInput N N N) 1 +
            Finsupp.single (Sum.inr (z0, z0) : MatrixInput N N N) 1 := by
          intro h
          have := congrArg (fun f => f (Sum.inl (z0, j))) h
          simp [hj] at this
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact one_ne_zero (hone.symm.trans hz)
  have h1 : (1 : ℝ) ≤ C * (N : ℝ) ^ (τ / 2) := by
    have : (1 : ℝ) ≤ (P.cost : ℝ) := by exact_mod_cast hcost_ge1
    rw [hneg] at hcost
    linarith
  have hN_gt : (C + 1) ^ (2 / (-τ)) < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hC1_pos : (0 : ℝ) < C + 1 := by linarith
  have hrpow_lt : C + 1 < (N : ℝ) ^ (-τ / 2) := by
    have hpow := Real.rpow_lt_rpow (by positivity) hN_gt hpos_exp
    rw [← Real.rpow_mul (le_of_lt hC1_pos)] at hpow
    have hmul : (2 / (-τ)) * (-τ / 2) = 1 := by
      have hτne : τ ≠ 0 := by linarith
      field_simp [hτne]
    rw [hmul, Real.rpow_one] at hpow
    exact hpow
  have hprod : C * (N : ℝ) ^ (τ / 2) < 1 := by
    have hinv : (N : ℝ) ^ (τ / 2) = ((N : ℝ) ^ (-τ / 2))⁻¹ := by
      rw [← Real.rpow_neg (le_of_lt hN_pos)]
      congr 1; ring
    rw [hinv, ← div_eq_mul_inv, div_lt_one (Real.rpow_pos_of_pos hN_pos _)]
    linarith
  linarith

end SimpleOmega94.BlockRecursion

theorem solution (F : Type u) [Field F] :
    OAI.LinearAlgebra.SpectralBooks.formalOmega F 1 1 1 ≤ MME.matMulExp F := by
  unfold MME.matMulExp
  apply le_ciInf
  intro n
  split_ifs with hn
  · exact csInf_le SimpleOmega94.BlockRecursion.formalAdmissible_bddBelow
      (SimpleOmega94.BlockRecursion.formalAdmissible_log_rank hn)
  · exact csInf_le SimpleOmega94.BlockRecursion.formalAdmissible_bddBelow
      SimpleOmega94.BlockRecursion.formalAdmissible_three'
