-- Prove2me | solution 1 for ChainMapHierarchy.theorem_V_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:51:54.388611+00:00
-- url     : https://prove2.me/submissions/ac9edfa2-6eff-47f8-9938-bc656b734c37

import Mathlib
import Definitions.hex_0c.hex_4f.Def_ChainMapHierarchy_CupProduct

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Classical

open ChainMapHierarchy
open BasedComplex

namespace CMV3

variable {C : F2Complex}

lemma nest_update_add (P : CochainProduct C) :
    ∀ (n : ℕ) (a : Fin (n + 1) → C.ι → ZMod 2) (j : Fin (n + 1)) (u v : C.ι → ZMod 2),
      nestCup P n (Function.update a j (u + v)) =
        nestCup P n (Function.update a j u) + nestCup P n (Function.update a j v) := by
  intro n
  induction n with
  | zero =>
    intro a j u v
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    simp [nestCup]
  | succ n ih =>
    intro a j u v
    cases j using Fin.cases with
    | zero =>
      simp only [nestCup, Function.update_self, Fin.tail_update_zero, map_add, LinearMap.add_apply]
    | succ j' =>
      simp only [nestCup, Fin.tail_update_succ]
      rw [Function.update_of_ne (Fin.succ_ne_zero j').symm,
        Function.update_of_ne (Fin.succ_ne_zero j').symm,
        Function.update_of_ne (Fin.succ_ne_zero j').symm, ih, map_add]

lemma nest_update_smul (P : CochainProduct C) :
    ∀ (n : ℕ) (a : Fin (n + 1) → C.ι → ZMod 2) (j : Fin (n + 1)) (c : ZMod 2) (u : C.ι → ZMod 2),
      nestCup P n (Function.update a j (c • u)) = c • nestCup P n (Function.update a j u) := by
  intro n
  induction n with
  | zero =>
    intro a j c u
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    simp [nestCup]
  | succ n ih =>
    intro a j c u
    cases j using Fin.cases with
    | zero =>
      simp only [nestCup, Function.update_self, Fin.tail_update_zero, map_smul,
        LinearMap.smul_apply]
    | succ j' =>
      simp only [nestCup, Fin.tail_update_succ]
      rw [Function.update_of_ne (Fin.succ_ne_zero j').symm,
        Function.update_of_ne (Fin.succ_ne_zero j').symm, ih, map_smul]

/-- The nested product as a multilinear map. -/
def nestML (P : CochainProduct C) (n : ℕ) :
    MultilinearMap (ZMod 2) (fun _ : Fin (n + 1) => C.ι → ZMod 2) (C.ι → ZMod 2) :=
  MultilinearMap.mk' (nestCup P n) (fun a j u v => nest_update_add P n a j u v)
    (fun a j c u => nest_update_smul P n a j c u)

lemma nestML_apply (P : CochainProduct C) (n : ℕ) (a : Fin (n + 1) → C.ι → ZMod 2) :
    nestML P n a = nestCup P n a := rfl

lemma nest_update_zero (P : CochainProduct C) (n : ℕ) (a : Fin (n + 1) → C.ι → ZMod 2)
    (j : Fin (n + 1)) : nestCup P n (Function.update a j 0) = 0 := by
  have := nest_update_smul P n a j 0 0
  rw [zero_smul, zero_smul] at this
  exact this

/-- Leibniz rule for the nested product when all but one entry are cocycles. -/
lemma cobd_nest (P : CupProduct C) :
    ∀ (n : ℕ) (a : Fin (n + 1) → C.ι → ZMod 2) (j : Fin (n + 1)),
      (∀ i, i ≠ j → C.cobdMap (a i) = 0) →
      C.cobdMap (nestCup P.toCochainProduct n a) =
        nestCup P.toCochainProduct n (Function.update a j (C.cobdMap (a j))) := by
  intro n
  induction n with
  | zero =>
    intro a j _
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    simp [nestCup]
  | succ n ih =>
    intro a j ha
    cases j using Fin.cases with
    | zero =>
      simp only [nestCup, Function.update_self, Fin.tail_update_zero]
      rw [P.leibniz]
      have hN : C.cobdMap (nestCup P.toCochainProduct n (Fin.tail a)) = 0 := by
        rw [ih (Fin.tail a) 0 (fun i hi => ha i.succ (Fin.succ_ne_zero i))]
        have h0 : C.cobdMap (Fin.tail a 0) = 0 := ha (Fin.succ 0) (Fin.succ_ne_zero 0)
        rw [h0, nest_update_zero]
      rw [hN, map_zero, add_zero]
    | succ j' =>
      simp only [nestCup, Fin.tail_update_succ]
      rw [Function.update_of_ne (Fin.succ_ne_zero j').symm, P.leibniz,
        ha 0 (Fin.succ_ne_zero j').symm, map_zero, LinearMap.zero_apply, zero_add,
        ih (Fin.tail a) j' (fun i hi => ha i.succ (fun h => hi (Fin.succ_injective _ h)))]
      rfl


lemma pair_cobd_of_cycle (Y M : C.ι → ZMod 2) (hM : C.bdMap M = 0) : C.pair (C.cobdMap Y) M = 0 := by
  have hm : ∀ m : C.ι, ∑ x : C.ι, C.bd m x * M x = 0 := fun m => by
    have := congrFun hM m
    simpa [bdMap, Matrix.mulVec, dotProduct] using this
  simp only [pair, cobdMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply]
  calc ∑ x : C.ι, (∑ m : C.ι, C.bd m x * Y m) * M x
      = ∑ m : C.ι, Y m * ∑ x : C.ι, C.bd m x * M x := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun x _ => ?_))
        ring
    _ = 0 := by simp [hm]

lemma cobd_cobd (hC : C.IsChainComplex) (β : C.ι → ZMod 2) : C.cobdMap (C.cobdMap β) = 0 := by
  have h : C.bdᵀ * C.bdᵀ = 0 := by
    rw [← Matrix.transpose_mul, hC.2, Matrix.transpose_zero]
  simp only [cobdMap, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h, Matrix.zero_mulVec]

lemma pair_add_left (a b z : C.ι → ZMod 2) : C.pair (a + b) z = C.pair a z + C.pair b z := by
  simp [pair, add_mul, Finset.sum_add_distrib]

/-- Changing one cocycle entry by a coboundary does not change the invariant. -/
lemma invariant_update_cobd (P : CupProduct C) (n : ℕ) (a : Fin (n + 1) → C.ι → ZMod 2)
    (ha : ∀ i, C.cobdMap (a i) = 0) (M : C.ι → ZMod 2) (hM : C.bdMap M = 0) (j : Fin (n + 1))
    (β : C.ι → ZMod 2) :
    invariant P.toCochainProduct n (Function.update a j (a j + C.cobdMap β)) M =
      invariant P.toCochainProduct n a M := by
  unfold invariant
  rw [nest_update_add, Function.update_eq_self, pair_add_left]
  have hL := cobd_nest P n (Function.update a j β) j (fun i hi => by
    rw [Function.update_of_ne hi]
    exact ha i)
  rw [Function.update_self, Function.update_idem] at hL
  rw [← hL, pair_cobd_of_cycle _ _ hM, add_zero]

/-- The invariant only depends on the cohomology classes of the entries. -/
lemma invariant_class (hC : C.IsChainComplex) (P : CupProduct C) (n : ℕ)
    (γ γ' : Fin (n + 1) → C.ι → ZMod 2) (hγ : ∀ i, C.cobdMap (γ i) = 0)
    (hγ' : ∀ i, ∃ β, γ' i = γ i + C.cobdMap β) (M : C.ι → ZMod 2) (hM : C.bdMap M = 0) :
    invariant P.toCochainProduct n γ' M = invariant P.toCochainProduct n γ M := by
  choose β hβ using hγ'
  have key : ∀ S : Finset (Fin (n + 1)),
      invariant P.toCochainProduct n (fun i => if i ∈ S then γ' i else γ i) M =
        invariant P.toCochainProduct n γ M := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih =>
      have hcoc : ∀ i, C.cobdMap ((fun i => if i ∈ S then γ' i else γ i) i) = 0 := by
        intro i
        by_cases hi : i ∈ S
        · simp only [if_pos hi, hβ i, map_add, hγ i, cobd_cobd hC, add_zero]
        · simp only [if_neg hi, hγ i]
      have heq : (fun i => if i ∈ insert j S then γ' i else γ i) =
          Function.update (fun i => if i ∈ S then γ' i else γ i) j
            ((fun i => if i ∈ S then γ' i else γ i) j + C.cobdMap (β j)) := by
        funext i
        by_cases hij : i = j
        · subst hij
          simp [hj, hβ i]
        · rw [Function.update_of_ne hij]
          simp [Finset.mem_insert, hij]
      rw [heq, invariant_update_cobd P n _ hcoc M hM j (β j), ih]
  have := key Finset.univ
  simp only [Finset.mem_univ, if_true] at this
  exact this


lemma pair_sum_smul {κ : Type} [Fintype κ] (c : κ → ZMod 2) (X : κ → C.ι → ZMod 2)
    (M : C.ι → ZMod 2) : C.pair (∑ r, c r • X r) M = ∑ r, c r * C.pair (X r) M := by
  simp only [pair, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun x _ => ?_))
  ring

lemma blockCochain_eq (n : ℕ) (k : ℤ) (y : Cfg (JQ fun _ : Fin (n + 1) => cupCode C k))
    (j : Fin (n + 1)) :
    (fun x : C.ι => (cupCode C k).ofQ (fun q => y ⟨j, q⟩) x) =
      ∑ e : (cupCode C k).Qubit, y ⟨j, e⟩ • C.basisVec e.1 := by
  funext x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisVec, Pi.single_apply]
  by_cases hx : (cupCode C k).deg x = 0
  · simp only [BasedComplex.ofQ, dif_pos hx]
    rw [Finset.sum_eq_single ⟨x, hx⟩]
    · simp
    · intro e _ he
      have : x ≠ e.1 := fun h => he (Subtype.ext h.symm)
      rw [Pi.single_eq_of_ne this, mul_zero]
    · simp
  · simp only [BasedComplex.ofQ, dif_neg hx]
    symm
    refine Finset.sum_eq_zero (fun e _ => ?_)
    have : x ≠ e.1 := fun h => hx (h ▸ e.2)
    rw [Pi.single_eq_of_ne this, mul_zero]

/-- The phase of the copy-cup gate is the invariant of the block cochains. -/
lemma phase_eq (P : CochainProduct C) (n : ℕ) (k : ℤ) (M : C.ι → ZMod 2)
    (y : Cfg (JQ fun _ : Fin (n + 1) => cupCode C k)) :
    ∑ e : (Fin (n + 1) → (cupCode C k).Qubit),
        invariant P n (fun j => C.basisVec (e j).1) M * ∏ j, y ⟨j, e j⟩ =
      invariant P n (fun j => fun x : C.ι => (cupCode C k).ofQ (fun q => y ⟨j, q⟩) x) M := by
  have h : (fun j => fun x : C.ι => (cupCode C k).ofQ (fun q => y ⟨j, q⟩) x) =
      fun j => ∑ e : (cupCode C k).Qubit, y ⟨j, e⟩ • C.basisVec e.1 :=
    funext (blockCochain_eq n k y)
  rw [h]
  unfold invariant
  rw [← nestML_apply, MultilinearMap.map_sum]
  simp only [MultilinearMap.map_smul_univ, nestML_apply]
  rw [pair_sum_smul]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  ring

lemma part2 (hC : C.IsChainComplex) (P : CupProduct C) (n : ℕ) (k : ℤ) (M : C.ι → ZMod 2)
    (hM : M ∈ C.cycles (((n : ℤ) + 1) * k)) (γ : Fin (n + 1) → C.ι → ZMod 2)
    (hγ : ∀ j, γ j ∈ C.cocycles k) :
    copyCupGate C P.toCochainProduct n k M *ᵥ cupState C n k γ =
      sgn2 (invariant P.toCochainProduct n γ M) • cupState C n k γ := by
  funext y
  simp only [copyCupGate, phaseOp, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases hy : cupState C n k γ y = 0
  · rw [hy, mul_zero, mul_zero]
  · congr 2
    rw [phase_eq]
    have hM0 : C.bdMap M = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp hM).2
    refine invariant_class hC P n γ _ (fun i => LinearMap.mem_ker.mp (Submodule.mem_inf.mp (hγ i)).2)
      ?_ M hM0
    intro j
    have hmem : (fun x : C.ι => (cupCode C k).ofQ (fun q => y ⟨j, q⟩) x - γ j x) ∈
        C.coboundaries k := by
      by_contra h
      apply hy
      unfold cupState
      exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg h)
    obtain ⟨β, hβ⟩ := LinearMap.mem_range.mp (Submodule.mem_inf.mp hmem).2
    refine ⟨β, ?_⟩
    funext x
    have := congrFun hβ x
    simp only [Pi.add_apply] at this ⊢
    rw [this]
    ring


/-! ### Code space -/

def permOp {Q : Type} [Fintype Q] (f : Cfg Q → Cfg Q) : Op Q :=
  Matrix.of fun y' y => if y' = f y then 1 else 0

lemma permOp_mulVec {Q : Type} [Fintype Q] (f : Cfg Q → Cfg Q) (hf : ∀ y, f (f y) = y)
    (ψ : State Q) (y' : Cfg Q) : (permOp f *ᵥ ψ) y' = ψ (f y') := by
  simp only [permOp, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single (f y')]
  · rw [hf, if_pos rfl, one_mul]
  · intro y _ hy
    have : ¬ y' = f y := by
      intro h
      apply hy
      rw [h, hf]
    rw [if_neg this, zero_mul]
  · simp

lemma cfg_add_self {Q : Type} (a : Q → ZMod 2) : a + a = 0 := by
  funext q
  have : ∀ x : ZMod 2, x + x = 0 := by decide
  simp [this]

lemma xOp_mulVec {Q : Type} [Fintype Q] (a : Q → ZMod 2) (ψ : State Q) (y : Cfg Q) :
    (xOp a *ᵥ ψ) y = ψ (y + a) := by
  have h : xOp a = permOp (fun t => t + a) := by
    ext s t
    simp [xOp, permOp]
  rw [h, permOp_mulVec _ (fun t => by
    show t + a + a = t
    rw [add_assoc, cfg_add_self, add_zero])]

lemma zOp_mulVec {Q : Type} [Fintype Q] (b : Q → ZMod 2) (ψ : State Q) (y : Cfg Q) :
    (zOp b *ᵥ ψ) y = sgn2 (dot b y) * ψ y := by
  simp [zOp, Matrix.mulVec_diagonal]

lemma mem_codeSpaceOf {Q : Type} [Fintype Q] (Zc Xc : Set (Q → ZMod 2)) (ψ : State Q) :
    ψ ∈ codeSpaceOf Zc Xc ↔ (∀ z ∈ Zc, zOp z *ᵥ ψ = ψ) ∧ (∀ x ∈ Xc, xOp x *ᵥ ψ = ψ) := by
  simp [codeSpaceOf, Submodule.mem_iInf, LinearMap.mem_ker, sub_eq_zero]

lemma sgn2_eq_one {t : ZMod 2} (h : sgn2 t = 1) : t = 0 := by
  by_contra ht
  simp only [sgn2, if_neg ht] at h
  norm_num at h

/-- The coboundary of a basis vector, evaluated. -/
lemma cobd_basisVec (x p : C.ι) : C.cobdMap (C.basisVec x) p = C.bd x p := by
  simp [cobdMap, basisVec, Matrix.mulVec_single_one, Matrix.col_apply, Matrix.transpose_apply]

/-- In a code state, every block is a cocycle. -/
lemma block_cocycle (hC : C.IsChainComplex) (n : ℕ) (k : ℤ)
    (ψ : State (JQ fun _ : Fin (n + 1) => cupCode C k))
    (hZ : ∀ z ∈ ⋃ j, embedJ (fun _ : Fin (n + 1) => cupCode C k) j '' (cupCode C k).zChecks,
      ∀ y, sgn2 (dot z y) * ψ y = ψ y)
    (y : Cfg (JQ fun _ : Fin (n + 1) => cupCode C k)) (hy : ψ y ≠ 0) (i : Fin (n + 1)) :
    C.cobdMap (fun x : C.ι => (cupCode C k).ofQ (fun q => y ⟨i, q⟩) x) = 0 := by
  rw [blockCochain_eq n k y i]
  funext p
  have hcb : ∀ e : (cupCode C k).Qubit, C.cobdMap (C.basisVec e.1) p = C.bd e.1 p :=
    fun e => cobd_basisVec e.1 p
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hcb,
    Pi.zero_apply]
  by_cases hp : (cupCode C k).deg p = 1
  · -- the `Z`-check at `p` in block `i`
    have hz : embedJ (fun _ : Fin (n + 1) => cupCode C k) i
        ((cupCode C k).toQ ((cupCode C k).bdMap ((cupCode C k).basisVec p))) ∈
        ⋃ j, embedJ (fun _ : Fin (n + 1) => cupCode C k) j '' (cupCode C k).zChecks :=
      Set.mem_iUnion.mpr ⟨i, ⟨_, ⟨p, hp, rfl⟩, rfl⟩⟩
    have h1 := hZ _ hz y
    have h2 : sgn2 (dot (embedJ (fun _ : Fin (n + 1) => cupCode C k) i
        ((cupCode C k).toQ ((cupCode C k).bdMap ((cupCode C k).basisVec p)))) y) = 1 := by
      have := mul_right_cancel₀ hy (h1.trans (one_mul _).symm)
      exact this
    have h3 := sgn2_eq_one h2
    rw [← h3]
    simp only [dot, Fintype.sum_sigma, embedJ]
    rw [Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl (fun e _ => ?_)
      simp only [Pi.single_eq_same, toQ, bdMap, basisVec, Matrix.mulVecLin_apply,
        Matrix.mulVec_single_one, Matrix.col_apply]
      have : (cupCode C k).bd = C.bd := rfl
      rw [this]
      have hmv : (C.bd *ᵥ Pi.single p 1) e.1 = C.bd e.1 p := by
        simp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single p]
        · simp
        · intro b _ hb
          rw [Pi.single_eq_of_ne hb, mul_zero]
        · simp
      exact (mul_comm _ _).trans (congrArg (· * y ⟨i, e⟩) hmv.symm)
    · intro b _ hb
      refine Finset.sum_eq_zero (fun e _ => ?_)
      rw [Pi.single_eq_of_ne hb]
      simp
    · simp
  · refine Finset.sum_eq_zero (fun e _ => ?_)
    have : C.bd e.1 p = 0 := by
      by_contra hne
      have h1 := hC.1 _ _ hne
      apply hp
      have h2 : C.deg e.1 + -k = 0 := e.2
      show C.deg p + -k = 1
      omega
    rw [this, mul_zero]


lemma part1 (hC : C.IsChainComplex) (P : CupProduct C) (n : ℕ) (k : ℤ) (M : C.ι → ZMod 2)
    (hM : M ∈ C.cycles (((n : ℤ) + 1) * k)) :
    Preserves (copyCupGate C P.toCochainProduct n k M) (jointCodeSpace fun _ => cupCode C k) := by
  intro ψ hψ
  rw [jointCodeSpace, mem_codeSpaceOf] at hψ ⊢
  obtain ⟨hZ, hX⟩ := hψ
  have hZ' : ∀ z ∈ ⋃ j, embedJ (fun _ : Fin (n + 1) => cupCode C k) j '' (cupCode C k).zChecks,
      ∀ y, sgn2 (dot z y) * ψ y = ψ y := by
    intro z hz y
    have := congrFun (hZ z hz) y
    rwa [zOp_mulVec] at this
  have hM0 : C.bdMap M = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp hM).2
  refine ⟨fun z hz => ?_, fun x hx => ?_⟩
  · funext y
    rw [zOp_mulVec]
    simp only [copyCupGate, phaseOp, Matrix.mulVec_diagonal]
    have h := hZ' z hz y
    rw [mul_left_comm, h]
  · funext y
    rw [xOp_mulVec]
    simp only [copyCupGate, phaseOp, Matrix.mulVec_diagonal]
    have hψx : ψ (y + x) = ψ y := by
      have := congrFun (hX x hx) y
      rwa [xOp_mulVec] at this
    rw [hψx]
    by_cases hy0 : ψ y = 0
    · rw [hy0, mul_zero, mul_zero]
    · congr 2
      rw [phase_eq, phase_eq]
      obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hx
      obtain ⟨u, hu, rfl⟩ := hxj
      obtain ⟨v, hv, rfl⟩ := hu
      have hdeg : ∀ x' : C.ι, (cupCode C k).deg x' ≠ 0 → C.cobdMap (C.basisVec v) x' = 0 := by
        intro x' hx'
        have hcb : C.cobdMap (C.basisVec v) x' = C.bd v x' := cobd_basisVec v x'
        rw [hcb]
        by_contra hne
        have h1 := hC.1 _ _ hne
        apply hx'
        have h2 : C.deg v + -k = -1 := hv
        show C.deg x' + -k = 0
        omega
      have hblocks : (fun i => fun x' : C.ι => (cupCode C k).ofQ (fun q => (y + embedJ
          (fun _ : Fin (n + 1) => cupCode C k) j ((cupCode C k).toQ
            ((cupCode C k).cobdMap ((cupCode C k).basisVec v)))) ⟨i, q⟩) x') =
          Function.update (fun i => fun x' : C.ι => (cupCode C k).ofQ (fun q => y ⟨i, q⟩) x') j
            ((fun x' : C.ι => (cupCode C k).ofQ (fun q => y ⟨j, q⟩) x') +
              C.cobdMap (C.basisVec v)) := by
        funext i x'
        by_cases hij : i = j
        · subst hij
          rw [Function.update_self]
          simp only [Pi.add_apply, embedJ, Pi.single_eq_same, BasedComplex.ofQ]
          by_cases hx' : (cupCode C k).deg x' = 0
          · rw [dif_pos hx', dif_pos hx']
            rfl
          · rw [dif_neg hx', dif_neg hx', hdeg x' hx', add_zero]
        · rw [Function.update_of_ne hij]
          simp only [Pi.add_apply, embedJ, Pi.single_eq_of_ne hij, BasedComplex.ofQ]
          by_cases hx' : (cupCode C k).deg x' = 0
          · rw [dif_pos hx', dif_pos hx']
            simp
          · rw [dif_neg hx', dif_neg hx']
      rw [hblocks]
      exact invariant_update_cobd P n _ (block_cocycle hC n k ψ hZ' y hy0) M hM0 j (C.basisVec v)

end CMV3

/-- **Theorem V.3** (Copy-cup gates), arXiv:2609.02999v1, p. 50. -/
theorem solution (C : F2Complex) (hC : C.IsChainComplex) (P : CupProduct C) (n : ℕ) (k : ℤ)
    (M : C.ι → ZMod 2) (hM : M ∈ C.cycles (((n : ℤ) + 1) * k)) :
    Preserves (copyCupGate C P.toCochainProduct n k M) (jointCodeSpace fun _ => cupCode C k) ∧
    ∀ γ : Fin (n + 1) → C.ι → ZMod 2, (∀ j, γ j ∈ C.cocycles k) →
      copyCupGate C P.toCochainProduct n k M *ᵥ cupState C n k γ =
        sgn2 (invariant P.toCochainProduct n γ M) • cupState C n k γ :=
  ⟨CMV3.part1 hC P n k M hM, fun γ hγ => CMV3.part2 hC P n k M hM γ hγ⟩
