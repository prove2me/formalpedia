-- Prove2me | solution 1 for QubitTracking.lemma_6_20
-- status  : ACCEPTED   (disprove)
-- author  : @dbenbenn
-- created : 2026-12-03T16:14:59.822129+00:00
-- url     : https://prove2.me/submissions/4044c0a5-1fcf-4b27-b43b-81525e2df585

import Definitions.hex_76.hex_1b.Def_QubitTracking_MSAdv

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.C

open QubitTracking

/-! ### Matrices: locality, unitarity -/

section Generic

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The permutation matrix of `τ` (`|g⟩ ↦ |τ g⟩`). -/
def permM {α : Type*} [DecidableEq α] (τ : α → α) : Matrix α α ℂ :=
  fun f g => if f = τ g then 1 else 0

lemma permM_unitary {α : Type*} [Fintype α] [DecidableEq α] (τ : α → α)
    (hτ : Function.Injective τ) : permM τ ∈ Matrix.unitaryGroup α ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.star_apply, permM]
  rw [Finset.sum_eq_single (τ a)]
  · simp [hτ.eq_iff]
  · intro c _ hc
    simp [hc]
  · simp

lemma permM_mulVec {α : Type*} [Fintype α] [DecidableEq α] (τ : α → α)
    (hτ : Function.Injective τ) (ψ : α → ℂ) (h : α) : (permM τ *ᵥ ψ) (τ h) = ψ h := by
  unfold Matrix.mulVec dotProduct permM
  rw [Finset.sum_eq_single h]
  · simp
  · intro c _ hc
    dsimp only
    rw [if_neg (fun e => hc (hτ e).symm), zero_mul]
  · simp

variable {κ : Type} {inLen outLen : κ → ℕ}

lemma queryMat_eq_permM {a c : ℕ} (h : Bits (Fin a) → Bits (Fin c)) (inp : Fin a → ι)
    (out : Fin c → ι) (hw : Function.Injective (Sum.elim inp out)) :
    ∃ τ : Bits ι → Bits ι, Function.Involutive τ ∧ queryMat h inp out = permM τ ∧
      (∀ g j, τ g (out j) = g (out j) + h (g ∘ inp) j) ∧
      (∀ g i, (∀ j, out j ≠ i) → τ g i = g i) := by
  classical
  have hout : Function.Injective out := fun x y e =>
    Sum.inr_injective (hw (a₁ := Sum.inr x) (a₂ := Sum.inr y) e)
  have hio : ∀ i j, out j ≠ inp i := fun i j e => by
    have := hw (a₁ := Sum.inr j) (a₂ := Sum.inl i) e
    cases this
  set τ : Bits ι → Bits ι := fun g i => g i + Function.extend out (h (g ∘ inp)) 0 i with hτ
  have h1 : ∀ g j, τ g (out j) = g (out j) + h (g ∘ inp) j := fun g j => by
    simp only [hτ, hout.extend_apply]
  have h2 : ∀ g i, (∀ j, out j ≠ i) → τ g i = g i := fun g i hi => by
    simp only [hτ]
    rw [Function.extend_apply' _ _ _ (by rintro ⟨j, e⟩; exact hi j e)]
    simp
  have hinp : ∀ g, τ g ∘ inp = g ∘ inp := fun g => by
    funext i
    exact h2 g (inp i) (hio i)
  refine ⟨τ, ?_, ?_, h1, h2⟩
  · intro g
    funext i
    have e : τ (τ g) i = τ g i + Function.extend out (h (g ∘ inp)) 0 i := by
      show τ g i + Function.extend out (h (τ g ∘ inp)) 0 i = _
      rw [hinp]
    rw [e]
    show g i + Function.extend out (h (g ∘ inp)) 0 i + Function.extend out (h (g ∘ inp)) 0 i = g i
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · ext f g
    unfold queryMat permM
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨hoff, hon⟩
      funext i
      by_cases hi : ∀ j, out j ≠ i
      · rw [h2 g i hi, hoff i hi]
      · push Not at hi
        obtain ⟨j, rfl⟩ := hi
        rw [h1, hon]
    · rintro rfl
      exact ⟨fun i hi => h2 g i hi, h1 g⟩

section Keeps

variable {α β : Type*} [Fintype α] [DecidableEq α] (K : α → β)

end Keeps

lemma foldl_mul_acc {β α : Type*} [Monoid β] (F : α → β) (l : List α) (acc : β) :
    l.foldl (fun acc x => F x * acc) acc = l.foldl (fun acc x => F x * acc) 1 * acc := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, mul_one]
    rw [ih (F a * acc), ih (F a), mul_assoc]

lemma circMat_cons (orc : OracleAssign κ inLen outLen) (g : Gate ι κ inLen outLen)
    (gs : List (Gate ι κ inLen outLen)) :
    circMat orc (g :: gs) = circMat orc gs * g.mat orc := by
  unfold circMat
  rw [List.foldl_cons, mul_one, foldl_mul_acc (fun g : Gate ι κ inLen outLen => g.mat orc)]

/-! ### Circuits that act as permutations of the basis -/

/-- `M` sends the amplitude at `h` to `Φ h`. -/
def Acts {α : Type*} [Fintype α] (M : Matrix α α ℂ) (Φ : α ≃ α) : Prop :=
  ∀ (ψ : α → ℂ) (h : α), (M *ᵥ ψ) (Φ h) = ψ h

lemma acts_nil (orc : OracleAssign κ inLen outLen) :
    Acts (circMat (ι := ι) orc []) (Equiv.refl _) := by
  intro ψ h
  simp [circMat]

lemma acts_cons (orc : OracleAssign κ inLen outLen) (g : Gate ι κ inLen outLen)
    (gs : List (Gate ι κ inLen outLen)) (σ Φ : Bits ι ≃ Bits ι) (hg : Acts (g.mat orc) σ)
    (hgs : Acts (circMat orc gs) Φ) : Acts (circMat orc (g :: gs)) (σ.trans Φ) := by
  intro ψ h
  rw [circMat_cons, ← Matrix.mulVec_mulVec, Equiv.trans_apply, hgs, hg]

/-- The permutation unitary of an involution on `k` qubits. -/
def permU {k : ℕ} (σ : Bits (Fin k) → Bits (Fin k)) (hσ : Function.Involutive σ) :
    Matrix.unitaryGroup (Bits (Fin k)) ℂ :=
  ⟨permM σ, permM_unitary σ hσ.injective⟩

def notF (v : Bits (Fin 1)) : Bits (Fin 1) := fun i => v i + 1

lemma notF_inv : Function.Involutive notF := fun v => by
  funext i
  simp only [notF, add_assoc, CharTwo.add_self_eq_zero, add_zero]

def cnotF (v : Bits (Fin 2)) : Bits (Fin 2) := ![v 0, v 1 + v 0]

lemma cnotF_inv : Function.Involutive cnotF := fun v => by
  funext i
  fin_cases i <;> simp [cnotF, add_assoc, CharTwo.add_self_eq_zero]

def notG (c : ι) : Gate ι κ inLen outLen := .one c (permU notF notF_inv)

def cnotG (c t : ι) : Gate ι κ inLen outLen := .two c t (permU cnotF cnotF_inv)

lemma cnot_mat (orc : OracleAssign κ inLen outLen) (c t : ι) (hct : c ≠ t) :
    ∃ σ : Bits ι ≃ Bits ι, Acts ((cnotG c t : Gate ι κ inLen outLen).mat orc) σ ∧
      ∀ g, σ g = Function.update g t (g t + g c) := by
  have hinv : Function.Involutive (fun g : Bits ι => Function.update g t (g t + g c)) := by
    intro g
    simp [Function.update_of_ne hct, add_assoc, CharTwo.add_self_eq_zero]
  refine ⟨hinv.toPerm _, ?_, fun g => rfl⟩
  have e : (cnotG c t : Gate ι κ inLen outLen).mat orc =
      permM (fun g : Bits ι => Function.update g t (g t + g c)) := by
    ext f g
    show onWires (pairWires c t) (permM cnotF) f g = _
    unfold onWires permM
    rw [← ite_and]
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨h1, h2⟩
      funext i
      dsimp only
      by_cases hit : i = t
      · subst hit
        rw [Function.update_self]
        have := congrFun h2 1
        simpa [cnotF, pairWires] using this
      · rw [Function.update_of_ne hit]
        by_cases hic : i = c
        · subst hic
          have := congrFun h2 0
          simpa [cnotF, pairWires] using this
        · refine h1 i (fun j e => ?_)
          fin_cases j <;> simp [pairWires] at e
          · exact hic e.symm
          · exact hit e.symm
    · rintro rfl
      refine ⟨fun i hi => ?_, ?_⟩
      all_goals dsimp only
      · have : i ≠ t := fun e => hi 1 (by simp [pairWires, e])
        rw [Function.update_of_ne this]
      · funext j
        fin_cases j <;> simp [cnotF, pairWires, Function.update_of_ne hct]
  intro ψ h
  rw [e]
  exact permM_mulVec _ hinv.injective ψ h

/-- A list of CNOTs with distinct targets, none of which is a control. -/
lemma cnots_acts (orc : OracleAssign κ inLen outLen) {J : Type} (c t : J → ι)
    (hct : ∀ i j, c i ≠ t j) (ht : Function.Injective t) (l : List J) (hl : l.Nodup) :
    ∃ Φ : Bits ι ≃ Bits ι,
      Acts (circMat orc (l.map fun j => (cnotG (c j) (t j) : Gate ι κ inLen outLen))) Φ ∧
      (∀ g j, j ∈ l → Φ g (t j) = g (t j) + g (c j)) ∧
      (∀ g i, (∀ j ∈ l, t j ≠ i) → Φ g i = g i) := by
  induction l with
  | nil =>
    exact ⟨Equiv.refl _, acts_nil orc, fun _ _ h => absurd h List.not_mem_nil, fun _ _ _ => rfl⟩
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.nodup_cons.1 hl
    obtain ⟨Φ, hΦ, h1, h2⟩ := ih hl'
    obtain ⟨σ, hσ, hσ'⟩ := cnot_mat orc (c a) (t a) (hct a a)
    refine ⟨σ.trans Φ, acts_cons orc _ _ σ Φ hσ hΦ, ?_, ?_⟩
    · intro g j hj
      rw [Equiv.trans_apply]
      rcases List.mem_cons.1 hj with rfl | hj
      · rw [h2 _ _ (fun k hk e => ha (by rw [← ht e]; exact hk)), hσ', Function.update_self]
      · have hne : t j ≠ t a := fun e => ha (by rw [← ht e]; exact hj)
        rw [h1 _ _ hj, hσ', Function.update_of_ne hne, Function.update_of_ne (hct j a)]
    · intro g i hi
      rw [Equiv.trans_apply, h2 _ _ (fun j hj => hi j (List.mem_cons_of_mem _ hj)), hσ',
        Function.update_of_ne (hi a List.mem_cons_self).symm]

lemma query_acts (orc : OracleAssign κ inLen outLen) (k : κ) (inp : Fin (inLen k) → ι)
    (out : Fin (outLen k) → ι) (hw : Function.Injective (Sum.elim inp out)) :
    ∃ σ : Bits ι ≃ Bits ι, Acts ((Gate.query k inp out).mat orc) σ ∧
      (∀ g j, σ g (out j) = g (out j) + orc k (g ∘ inp) j) ∧
      (∀ g i, (∀ j, out j ≠ i) → σ g i = g i) := by
  obtain ⟨τ, hτ, e, h1, h2⟩ := queryMat_eq_permM (orc k) inp out hw
  refine ⟨hτ.toPerm _, ?_, h1, h2⟩
  intro ψ h
  show (queryMat (orc k) inp out *ᵥ ψ) (τ h) = ψ h
  rw [e]
  exact permM_mulVec _ hτ.injective ψ h

end Generic

/-! ### The anchor state -/

section Anchor

/-- `S ≤ T`-type facts: `U y` lies in the span of the first `k` columns if `y` vanishes beyond. -/
lemma mulVec_mem_colSpan {d : ℕ} (U : GL (Fin d) (ZMod 2)) (k : ℕ) (y : Bits (Fin d))
    (hy : ∀ j : Fin d, k ≤ (j : ℕ) → y j = 0) :
    (U : Matrix (Fin d) (Fin d) (ZMod 2)) *ᵥ y ∈ colSpan U k := by
  have e : (U : Matrix (Fin d) (Fin d) (ZMod 2)) *ᵥ y =
      ∑ j, y j • (fun i => (U : Matrix (Fin d) (Fin d) (ZMod 2)) i j) := by
    funext i
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  rw [e]
  refine Submodule.sum_mem _ (fun j _ => ?_)
  by_cases h : (j : ℕ) < k
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, h, rfl⟩)
  · rw [hy j (not_lt.1 h), zero_smul]
    exact Submodule.zero_mem _

lemma colSpan_mono {d : ℕ} (U : GL (Fin d) (ZMod 2)) {k k' : ℕ} (h : k ≤ k') :
    colSpan U k ≤ colSpan U k' :=
  Submodule.span_mono (fun _ ⟨j, hj, e⟩ => ⟨j, lt_of_lt_of_le hj h, e⟩)

lemma inv_mulVec_mulVec {d : ℕ} (U : GL (Fin d) (ZMod 2)) (y : Bits (Fin d)) :
    (↑U⁻¹ : Matrix (Fin d) (Fin d) (ZMod 2)) *ᵥ ((U : Matrix (Fin d) (Fin d) (ZMod 2)) *ᵥ y) =
      y := by
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]

variable {n : ℕ} (U : GL (Fin (n + n + n)) (ZMod 2)) (u' v' : Bits (Fin n))

lemma blk_mid_high (x : Bits (Fin n)) (j : Fin (n + n + n)) (hj : n + n ≤ (j : ℕ)) :
    blk (nh := n) (ns := n) (d := n + n + n) 0 x 0 j = 0 := by
  unfold blk
  rw [dif_neg (by omega), dif_neg (by omega)]
  split_ifs <;> rfl

/-- A vessel value in the support lies in `T + v`. -/
lemma supp_memT (x : Bits (Fin n)) (b : Bits (Fin (n + n + n)))
    (h : anchorVec n n n U u' v' (x, b) ≠ 0) : b - anchorV n n n U v' ∈ anchorT n n U := by
  unfold anchorVec at h
  simp only at h
  split_ifs at h with hs
  · have h1 := colSpan_mono U (Nat.le_add_right n n) hs
    have h2 := mulVec_mem_colSpan U (n + n) (blk (nh := n) (ns := n) 0 x 0) (blk_mid_high x)
    have := Submodule.add_mem _ h1 h2
    unfold anchorT
    convert this using 1
    abel
  · exact absurd rfl h

/-- The value of the amplitude on the support. -/
lemma anchor_normSq (x y : Bits (Fin n)) :
    Complex.normSq (anchorVec n n n U u' v' (x,
      (U : Matrix (Fin (n + n + n)) (Fin (n + n + n)) (ZMod 2)) *ᵥ blk (nh := n) (ns := n) 0 x 0
        + anchorV n n n U v'
        + (U : Matrix (Fin (n + n + n)) (Fin (n + n + n)) (ZMod 2)) *ᵥ
          blk (ne := n) (ns := n) y 0 0)) = ((2 : ℝ) ^ (n + n))⁻¹ := by
  have hs : (U : Matrix (Fin (n + n + n)) (Fin (n + n + n)) (ZMod 2)) *ᵥ
      blk (ne := n) (ns := n) y 0 0 ∈ anchorS n U := by
    refine mulVec_mem_colSpan U n _ (fun j hj => ?_)
    unfold blk
    rw [dif_neg (by omega)]
    split_ifs <;> rfl
  unfold anchorVec
  simp only
  have e : ∀ a b c : Bits (Fin (n + n + n)), a + b + c - a - b = c := fun a b c => by abel
  rw [e, if_pos hs, Complex.normSq_mul, map_inv₀, map_pow, Complex.normSq_ofReal,
    Real.mul_self_sqrt (by norm_num)]
  have : Complex.normSq (sgn ((U : Matrix (Fin (n + n + n)) (Fin (n + n + n)) (ZMod 2)) *ᵥ
      blk (ne := n) (ns := n) y 0 0 ⬝ᵥ anchorU n n n U u')) = 1 := by
    unfold sgn
    rw [map_pow, Complex.normSq_neg, map_one, one_pow]
  rw [this, mul_one]

end Anchor

/-! ### The adversary -/

inductive Wire (d m : ℕ) : Type
  | vin (j : Fin d)
  | abort
  | z (j : Fin d)
  | w (j : Fin d)
  | o (s : Bool) (j : Fin (m + 1))
  | b (s side : Bool) (j : Fin m)
  deriving DecidableEq, Fintype

section Adv

variable (n m : ℕ)

abbrev Circ : Type := GCirc (Wire (n + n + n) m) (n + n + n) m m

def circ0 : Circ n m :=
  .query .memS (fun j => .w j) (fun _ : Fin 1 => .abort) :: notG .abort ::
    (List.finRange (n + n + n)).map (fun j => cnotG (.vin j) (.z j))

def inW (θ : ZMod 2) (j : Fin (n + n + n)) : Wire (n + n + n) m :=
  if θ = 0 then .z j else .w j

def copies (s : Bool) : Circ n m :=
  (List.finRange m).map (fun j => cnotG (.o s j.castSucc) (.b s false j)) ++
    (List.finRange m).map (fun j => cnotG (.o s j.castSucc) (.b s true j))

def circ1 (θ : ZMod 2) : Circ n m :=
  .query .stage0 (inW n m θ) (fun j : Fin (m + 1) => .o false j) :: copies n m false

def circ2 (θ : ZMod 2) : Circ n m :=
  .query .stage1 (inW n m θ) (fun j : Fin (m + 1) => .o true j) :: copies n m true

def isM' : Wire (n + n + n) m → Bool
  | .z _ => true
  | .w _ => true
  | .o s _ => s
  | .b s _ _ => s
  | _ => false

def isM : Wire (n + n + n) m → Bool
  | .vin _ => false
  | .abort => false
  | _ => true

def adv (on : Bool) : MSAdv n n m m where
  W := Wire (n + n + n) m
  vin := .vin
  abortW := .abort
  wL := Finset.univ.image .vin
  wM := Finset.univ.filter (fun x => isM n m x = true)
  wR := ∅
  wML := Finset.univ.image (.b false false)
  wM' := Finset.univ.filter (fun x => isM' n m x = true)
  wMR := Finset.univ.image (.b false true)
  b0L := .b false false
  b0R := .b false true
  wM'L := Finset.univ.image (.b true false)
  wM'R := Finset.univ.image (.b true true)
  b1L := .b true false
  b1R := .b true true
  g0M := if on then circ0 n m else []
  g1M := fun θ => if on then circ1 n m θ else []
  g0L := []
  g0R := []
  g2M := fun θ => if on then circ2 n m θ else []
  g1L := []
  g1R := []

/-! #### The initial state -/

variable (on : Bool) (ω : GSample n n m m)

abbrev G : Type := Bits (Fin n ⊕ Wire (n + n + n) m)

lemma init_supp (h : G n m) (hh : (adv n m on).init ω h ≠ 0) :
    anchorVec n n n ω.1 ω.2.1 ω.2.2.1
        (fun j => h (Sum.inl j), fun j => h (Sum.inr (.vin j))) ≠ 0 ∧
      ∀ x : Wire (n + n + n) m, (∀ j, Wire.vin j ≠ x) → h (Sum.inr x) = 0 := by
  unfold MSAdv.init at hh
  refine ⟨left_ne_zero_of_mul hh, ?_⟩
  have := right_ne_zero_of_mul hh
  split_ifs at this with c
  · exact c
  · exact absurd rfl this

lemma init_normSq : 1 ≤ normSq ((adv n m on).init ω) := by
  classical
  set bv : Bits (Fin n) → Bits (Fin n) → Bits (Fin (n + n + n)) := fun x y =>
    (ω.1 : Matrix (Fin (n + n + n)) (Fin (n + n + n)) (ZMod 2)) *ᵥ blk (nh := n) (ns := n) 0 x 0
      + anchorV n n n ω.1 ω.2.2.1
      + (ω.1 : Matrix (Fin (n + n + n)) (Fin (n + n + n)) (ZMod 2)) *ᵥ
          blk (ne := n) (ns := n) y 0 0 with hbv
  set F : Bits (Fin n) × Bits (Fin n) → G n m := fun p =>
    Sum.elim p.1 (fun x => match x with
      | .vin j => bv p.1 p.2 j
      | _ => 0) with hF
  have hFinj : Function.Injective F := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ e
    have hx : x = x' := funext fun i => congrFun e (Sum.inl i)
    subst hx
    have hb : bv x y = bv x y' := funext fun j => congrFun e (Sum.inr (.vin j))
    simp only [hbv, add_right_inj] at hb
    have hb' := congrArg (fun z => (↑(ω.1)⁻¹ :
      Matrix (Fin (n + n + n)) (Fin (n + n + n)) (ZMod 2)) *ᵥ z) hb
    simp only [inv_mulVec_mulVec] at hb'
    refine Prod.ext rfl (funext fun i => ?_)
    have := congrFun hb' ⟨i, by omega⟩
    simpa [blk, i.2] using this
  have hval : ∀ p, Complex.normSq ((adv n m on).init ω (F p)) = ((2 : ℝ) ^ (n + n))⁻¹ := by
    intro p
    have h0 : ∀ x : Wire (n + n + n) m, (∀ j, Wire.vin j ≠ x) → F p (Sum.inr x) = 0 := by
      intro x hx
      cases x with
      | vin j => exact absurd rfl (hx j)
      | _ => rfl
    have e : (adv n m on).init ω (F p) =
        anchorVec n n n ω.1 ω.2.1 ω.2.2.1 (p.1, bv p.1 p.2) := by
      unfold MSAdv.init
      have c : ∀ w : (adv n m on).W, (∀ j, (adv n m on).vin j ≠ w) → F p (Sum.inr w) = 0 := h0
      split_ifs with d
      · rw [mul_one]
        rfl
      · exact absurd c d
    rw [e]
    exact anchor_normSq ω.1 ω.2.1 ω.2.2.1 p.1 p.2
  have hsum : ∑ p, Complex.normSq ((adv n m on).init ω (F p)) = 1 := by
    simp_rw [hval]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, ZMod.card,
      Fintype.card_fin, nsmul_eq_mul, ← pow_add]
    push_cast
    exact mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero)
  rw [← hsum]
  unfold normSq
  calc ∑ p, Complex.normSq ((adv n m on).init ω (F p))
      = ∑ f ∈ Finset.univ.image F, Complex.normSq ((adv n m on).init ω f) :=
        (Finset.sum_image (f := fun f => Complex.normSq ((adv n m on).init ω f))
          (fun a _ b _ e => hFinj e)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => Complex.normSq_nonneg _)

/-! #### The action of `𝒜⁰_M` -/

/-! #### The action of `𝒜¹_M`, `𝒜²_M` -/

end Adv

/-! #### The adversary wins whenever it does not abort -/

section Win

variable (n m : ℕ) (ω : GSample n n m m)

end Win

/-! ### The extractor cannot do better than `2^{-n}` -/

section Extract

variable (n m : ℕ) (E : BBExt n n m m n)

end Extract

/-! ### The disproof -/

lemma polyBounded_id : PPADSIS.SubexpSIS.PolyBounded (fun l => l) :=
  ⟨1, fun l => by show l ≤ (l + 2) ^ 1; rw [pow_one]; omega⟩

lemma polyBounded_le (p : ℕ → ℕ) (K : ℕ) (h : ∀ l, p l ≤ K) :
    PPADSIS.SubexpSIS.PolyBounded p := by
  refine ⟨K, fun l => (h l).trans ?_⟩
  exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by omega) K)

end QubitTracking.Dev.C

namespace QubitTracking

open QubitTracking.Dev.C

end QubitTracking
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.G

open QubitTracking QubitTracking.Dev.C

/-! ### The adversary: `m₀ = 1`, `m₁ = 0` -/

section Adv

variable (n : ℕ)

/-- Target of the CNOT from vessel wire `j`: the copy kept by `L` or by `R`. -/
def tgt (s : Bool) (j : Fin (n + n + n)) : Wire (n + n + n) 1 :=
  if s then .w j else .z j

noncomputable def circ0 : GCirc (Wire (n + n + n) 1) (n + n + n) 1 0 :=
  (Finset.univ : Finset (Bool × Fin (n + n + n))).toList.map
    (fun p => cnotG (.vin p.2) (tgt n p.1 p.2))

def qL : GCirc (Wire (n + n + n) 1) (n + n + n) 1 0 :=
  [.query .stage0 (fun j => .z j) (fun j : Fin (1 + 1) => .o false j)]

def qR : GCirc (Wire (n + n + n) 1) (n + n + n) 1 0 :=
  [.query .stage0 (fun j => .w j) (fun j : Fin (1 + 1) => .o true j)]

noncomputable def adv : MSAdv n n 1 0 where
  W := Wire (n + n + n) 1
  vin := .vin
  abortW := .abort
  wL := Finset.univ.image .z ∪ Finset.univ.image (.o false)
  wM := ∅
  wR := Finset.univ.image .w ∪ Finset.univ.image (.o true)
  wML := ∅
  wM' := ∅
  wMR := ∅
  b0L := fun j => .o false j.castSucc
  b0R := fun j => .o true j.castSucc
  wM'L := ∅
  wM'R := ∅
  b1L := Fin.elim0
  b1R := Fin.elim0
  g0M := circ0 n
  g1M := fun _ => []
  g0L := qL n
  g0R := qR n
  g2M := fun _ => []
  g1L := []
  g1R := []

lemma inj_L : Function.Injective (Sum.elim (fun j : Fin (n + n + n) => (Wire.z j : Wire (n + n + n) 1))
    (fun j : Fin (1 + 1) => Wire.o false j)) := by
  rintro (a | a) (c | c) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h <;> cases h <;> rfl

lemma inj_R : Function.Injective (Sum.elim (fun j : Fin (n + n + n) => (Wire.w j : Wire (n + n + n) 1))
    (fun j : Fin (1 + 1) => Wire.o true j)) := by
  rintro (a | a) (c | c) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h <;> cases h <;> rfl

lemma circ0_mem (g : Gate (Wire (n + n + n) 1) GOrc (gInLen (n + n + n)) (gOutLen 1 0))
    (hg : g ∈ circ0 n) : ∃ s j, g = cnotG (.vin j) (tgt n s j) := by
  unfold circ0 at hg
  obtain ⟨p, _, rfl⟩ := List.mem_map.1 hg
  exact ⟨p.1, p.2, rfl⟩

lemma adv_valid : (adv n).Valid .search := by
  have nil : ∀ S : Finset (adv n).W,
      MSAdv.CircOn (m0 := 1) (m1 := 0) (d := n + n + n) S [] := fun _ _ h => absurd h List.not_mem_nil
  have nilq : ∀ ok : GOrc → Prop,
      MSAdv.CircQueries (W := (adv n).W) (m0 := 1) (m1 := 0) (d := n + n + n) ok [] :=
    fun _ _ h => absurd h List.not_mem_nil
  refine
    { vin_inj := fun a b h => by cases h; rfl
      abort_out := ?_
      split0 := ?_
      split1 := ?_
      split2 := ?_
      ans0 := ?_
      ans1 := ?_
      c0M := ?_
      c1M := fun _ => ⟨nil _, nilq _⟩
      c0L := ?_
      c0R := ?_
      c2M := fun _ => nil _
      c1L := nil _
      c1R := nil _
      noTheta := fun _ => ⟨rfl, rfl⟩ }
  · show Wire.abort ∉ (Finset.univ.image Wire.z ∪ Finset.univ.image (Wire.o false)) ∪ ∅ ∪
      (Finset.univ.image Wire.w ∪ Finset.univ.image (Wire.o true) : Finset (Wire (n + n + n) 1))
    simp
  · refine ⟨Finset.disjoint_empty_right _, ?_, Finset.disjoint_empty_left _⟩
    show Disjoint (Finset.univ.image Wire.z ∪ Finset.univ.image (Wire.o false))
      (Finset.univ.image Wire.w ∪ Finset.univ.image (Wire.o true) : Finset (Wire (n + n + n) 1))
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx hy
    rcases hx with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases hy with ⟨c, h⟩ | ⟨c, h⟩ <;> cases h
  · exact ⟨Finset.Subset.refl _, Finset.Subset.refl _, Finset.Subset.refl _,
      Finset.disjoint_empty_left _, Finset.disjoint_empty_left _, Finset.disjoint_empty_left _⟩
  · exact ⟨Finset.Subset.refl _, Finset.Subset.refl _, Finset.disjoint_empty_left _⟩
  · refine ⟨fun a b _ => Subsingleton.elim a b, fun a b _ => Subsingleton.elim a b, fun j => ?_,
      fun j => ?_⟩
    · show Wire.o false j.castSucc ∈
        (Finset.univ.image Wire.z ∪ Finset.univ.image (Wire.o false) :
          Finset (Wire (n + n + n) 1)) ∪ ∅
      simp
    · show Wire.o true j.castSucc ∈
        (Finset.univ.image Wire.w ∪ Finset.univ.image (Wire.o true) :
          Finset (Wire (n + n + n) 1)) ∪ ∅
      simp
  · exact ⟨fun a => a.elim0, fun a => a.elim0, fun j => j.elim0, fun j => j.elim0⟩
  · constructor
    · intro g hg
      refine ⟨?_, fun _ _ => Finset.mem_univ _⟩
      obtain ⟨s, j, rfl⟩ := circ0_mem n g hg
      show Wire.vin j ≠ tgt n s j
      unfold tgt
      split_ifs <;> exact fun h => by cases h
    · intro g hg o hq
      obtain ⟨s, j, rfl⟩ := circ0_mem n g hg
      exact hq.elim
  · constructor
    · intro g hg
      have : g = .query .stage0 (fun j => .z j) (fun j : Fin (1 + 1) => .o false j) :=
        List.mem_singleton.1 hg
      subst this
      refine ⟨inj_L n, fun x hx => ?_⟩
      show x ∈ (Finset.univ.image Wire.z ∪ Finset.univ.image (Wire.o false) :
        Finset (Wire (n + n + n) 1)) ∪ ∅
      rcases hx with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    · intro g hg o hq
      have : g = .query .stage0 (fun j => .z j) (fun j : Fin (1 + 1) => .o false j) :=
        List.mem_singleton.1 hg
      subst this
      have h : GOrc.stage0 = o := hq
      subst h
      exact fun h => by cases h
  · constructor
    · intro g hg
      have : g = .query .stage0 (fun j => .w j) (fun j : Fin (1 + 1) => .o true j) :=
        List.mem_singleton.1 hg
      subst this
      refine ⟨inj_R n, fun x hx => ?_⟩
      show x ∈ (Finset.univ.image Wire.w ∪ Finset.univ.image (Wire.o true) :
        Finset (Wire (n + n + n) 1)) ∪ ∅
      rcases hx with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    · intro g hg o hq
      have : g = .query .stage0 (fun j => .w j) (fun j : Fin (1 + 1) => .o true j) :=
        List.mem_singleton.1 hg
      subst this
      have h : GOrc.stage0 = o := hq
      subst h
      exact fun h => by cases h

lemma adv_size : (adv n).size = 2 * (n + n + n) + 2 := by
  have h : (circ0 n).length = 2 * (n + n + n) := by
    simp [circ0]
  show (circ0 n).length + max 0 0 + 1 + 1 + max 0 0 + 0 + 0 = _
  rw [h]
  simp

end Adv

/-! ### The run -/

lemma circMat_orc_irrel {ι κ : Type} [Fintype ι] [DecidableEq ι] {inL outL : κ → ℕ}
    (o1 o2 : OracleAssign κ inL outL) (gs : List (Gate ι κ inL outL))
    (h : ∀ g ∈ gs, g.mat o1 = g.mat o2) : circMat o1 gs = circMat o2 gs := by
  induction gs with
  | nil => rfl
  | cons a l ih =>
    rw [circMat_cons, circMat_cons, ih (fun g hg => h g (List.mem_cons_of_mem _ hg)),
      h a List.mem_cons_self]

section Run

variable (n : ℕ)

abbrev G : Type := Bits (Fin n ⊕ Wire (n + n + n) 1)

/-- The sample of the game of `Dev.C` with the same anchor key. -/
def key (ω : GSample n n 1 0) : GSample n n 1 1 := (ω.1, ω.2.1, ω.2.2.1, 0, 0, 0, 0)

lemma init_eq (ω : GSample n n 1 0) :
    (adv n).init ω = (Dev.C.adv n 1 false).init (key n ω) := rfl

/-- The action of `𝒜⁰_M`. -/
lemma acts0 (orc : OracleAssign GOrc (gInLen (n + n + n)) (gOutLen 1 0)) :
    ∃ Φ : G n ≃ G n,
      Acts (circMat orc ((circ0 n).map (Gate.map (Sum.inr : _ → Fin n ⊕ Wire (n + n + n) 1)))) Φ ∧
      (∀ h s j, Φ h (Sum.inr (tgt n s j)) = h (Sum.inr (tgt n s j)) + h (Sum.inr (.vin j))) ∧
      (∀ h x, (∀ s j, x ≠ Sum.inr (tgt n s j)) → Φ h x = h x) := by
  have hmap : (circ0 n).map (Gate.map (Sum.inr : _ → Fin n ⊕ Wire (n + n + n) 1)) =
      (Finset.univ : Finset (Bool × Fin (n + n + n))).toList.map
        (fun p => cnotG (Sum.inr (.vin p.2)) (Sum.inr (tgt n p.1 p.2))) := by
    simp only [circ0, List.map_map]
    rfl
  obtain ⟨Φ, a, h1, h2⟩ := cnots_acts (ι := Fin n ⊕ Wire (n + n + n) 1) orc
    (fun p : Bool × Fin (n + n + n) => Sum.inr (.vin p.2))
    (fun p => Sum.inr (tgt n p.1 p.2))
    (fun i j h => by
      have h' := Sum.inr_injective h
      unfold tgt at h'
      split_ifs at h' <;> cases h')
    (fun a b h => by
      obtain ⟨s, j⟩ := a
      obtain ⟨t, k⟩ := b
      have h' := Sum.inr_injective h
      unfold tgt at h'
      cases s <;> cases t <;> simp at h' <;> rw [h'])
    _ (Finset.nodup_toList _)
  refine ⟨Φ, by rw [hmap]; exact a, fun h s j => ?_, fun h x hx => ?_⟩
  · exact h1 h (s, j) (Finset.mem_toList.2 (Finset.mem_univ _))
  · exact h2 h x (fun p _ => (hx p.1 p.2).symm)

variable (ω : GSample n n 1 0)

/-- What the state after `𝒜⁰_M` is. -/
lemma afterM0_eq (mode : GameMode) (Φ : G n ≃ G n)
    (hA : Acts (circMat (gOrc mode ω)
      ((circ0 n).map (Gate.map (Sum.inr : _ → Fin n ⊕ Wire (n + n + n) 1)))) Φ)
    (hab : ∀ h, Φ h (Sum.inr .abort) = h (Sum.inr .abort)) (h : G n) :
    (adv n).afterM0 mode ω (Φ h) = (adv n).init ω h := by
  classical
  have e : (adv n).afterM0 mode ω (Φ h) =
      if Φ h (Sum.inr .abort) = 0 then
        (circMat (gOrc mode ω) ((circ0 n).map (Gate.map Sum.inr)) *ᵥ (adv n).init ω) (Φ h)
      else 0 := rfl
  rw [e, hab]
  split_ifs with c
  · exact hA _ _
  · by_contra hc
    have hh : (Dev.C.adv n 1 false).init (key n ω) h ≠ 0 := by
      rw [← init_eq]
      exact Ne.symm hc
    exact c ((init_supp n 1 false (key n ω) h hh).2 .abort (fun _ e => by cases e))

lemma abort_keep (Φ : G n ≃ G n)
    (h2 : ∀ h x, (∀ s j, x ≠ Sum.inr (tgt n s j)) → Φ h x = h x) (h : G n) :
    Φ h (Sum.inr .abort) = h (Sum.inr .abort) := by
  refine h2 h _ (fun s j e => ?_)
  have e' := Sum.inr_injective e
  unfold tgt at e'
  split_ifs at e' <;> cases e'

lemma normSq_afterM0 (mode : GameMode) : 1 ≤ normSq ((adv n).afterM0 mode ω) := by
  classical
  obtain ⟨Φ, hA, _, h2⟩ := acts0 n (gOrc mode ω)
  have e : normSq ((adv n).afterM0 mode ω) = normSq ((adv n).init ω) := by
    unfold normSq
    refine (Fintype.sum_equiv Φ _ _ (fun h => ?_)).symm
    rw [afterM0_eq n ω mode Φ hA (abort_keep n Φ h2)]
  rw [e, init_eq]
  exact init_normSq n 1 false (key n ω)

lemma notAbort_ge : 1 ≤ (adv n).notAbortProb .search := by
  unfold MSAdv.notAbortProb avg
  have hs : (Fintype.card (GSample n n 1 0) : ℝ) ≤
      ∑ ω : GSample n n 1 0, normSq ((adv n).afterM0 .search ω) := by
    have := Finset.sum_le_sum (s := Finset.univ)
      (fun ω (_ : ω ∈ Finset.univ) => normSq_afterM0 n ω .search)
    simpa using this
  have hc : (0 : ℝ) < Fintype.card (GSample n n 1 0) := Nat.cast_pos.2 Fintype.card_pos
  rw [inv_mul_eq_div, one_le_div hc]
  exact hs

lemma beforeSplit_eq (mode : GameMode) : (adv n).beforeSplit mode ω = (adv n).afterM0 mode ω := by
  have h : ∀ orc, (adv n).gmat orc [] = 1 := fun _ => rfl
  show (adv n).gmat (gOrc mode ω) [] *ᵥ (adv n).afterM0 mode ω = _
  rw [h, Matrix.one_mulVec]

/-- The state after `𝒜⁰_M` does not depend on the stage values. -/
lemma afterM0_indep (b : Bits (Fin 1)) :
    (adv n).afterM0 .search (ω.1, ω.2.1, ω.2.2.1, ω.2.2.2.1, ω.2.2.2.2.1, b, ω.2.2.2.2.2.2) =
      (adv n).afterM0 .search ω := by
  classical
  have e : ∀ o1 o2, (adv n).gmat o1 (circ0 n) = (adv n).gmat o2 (circ0 n) := by
    intro o1 o2
    refine circMat_orc_irrel _ _ _ (fun g hg => ?_)
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
    obtain ⟨s, j, rfl⟩ := circ0_mem n g' hg'
    rfl
  funext f
  show (if f (Sum.inr .abort) = 0 then
      ((adv n).gmat (gOrc .search (ω.1, ω.2.1, ω.2.2.1, ω.2.2.2.1, ω.2.2.2.2.1, b, ω.2.2.2.2.2.2))
        (circ0 n) *ᵥ (adv n).init
          (ω.1, ω.2.1, ω.2.2.1, ω.2.2.2.1, ω.2.2.2.2.1, b, ω.2.2.2.2.2.2)) f else 0) =
    (if f (Sum.inr .abort) = 0 then
      ((adv n).gmat (gOrc .search ω) (circ0 n) *ᵥ (adv n).init ω) f else 0)
  rw [e _ (gOrc .search ω)]
  rfl

lemma plusOverlap_eq : (adv n).plusOverlap = 1 := by
  have h : ∀ ω : GSample n n 1 0,
      (normSq fun f => ((2 : ℂ) ^ 1)⁻¹ * ∑ b : Bits (Fin 1),
        (adv n).beforeSplit .search
          (ω.1, ω.2.1, ω.2.2.1, ω.2.2.2.1, ω.2.2.2.2.1, b, ω.2.2.2.2.2.2) f) =
      normSq ((adv n).afterM0 .search ω) := by
    intro ω
    congr 1
    funext f
    simp_rw [beforeSplit_eq, afterM0_indep]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring
  have hpos : 0 < (adv n).notAbortProb .search := lt_of_lt_of_le one_pos (notAbort_ge n)
  unfold MSAdv.plusOverlap
  simp_rw [h]
  exact div_self hpos.ne'

lemma win_term :
    (∑ f : G n,
      open Classical in
      if (∀ j, f (Sum.inr ((adv n).b0L j)) = ω.2.2.2.2.2.1 j ∧
            f (Sum.inr ((adv n).b0R j)) = ω.2.2.2.2.2.1 j) ∧
          (∀ j, f (Sum.inr ((adv n).b1L j)) = ω.2.2.2.2.2.2 j ∧
            f (Sum.inr ((adv n).b1R j)) = ω.2.2.2.2.2.2 j)
      then Complex.normSq ((adv n).finalSt .search ω f) else 0) =
    normSq ((adv n).afterM0 .search ω) := by
  classical
  obtain ⟨Φ, hA, h1, h2⟩ := acts0 n (gOrc .search ω)
  have inj : ∀ (u : Fin (n + n + n) → Wire (n + n + n) 1) (v : Fin (1 + 1) → Wire (n + n + n) 1),
      Function.Injective (Sum.elim u v) →
      Function.Injective (Sum.elim (fun j => (Sum.inr (u j) : Fin n ⊕ Wire (n + n + n) 1))
        (fun j => Sum.inr (v j))) := by
    intro u v huv
    have e : Sum.elim (fun j => (Sum.inr (u j) : Fin n ⊕ Wire (n + n + n) 1))
        (fun j => Sum.inr (v j)) = Sum.inr ∘ Sum.elim u v := by
      funext x
      cases x <;> rfl
    rw [e]
    exact Sum.inr_injective.comp huv
  obtain ⟨σL, aL, pL, qL'⟩ := query_acts (ι := Fin n ⊕ Wire (n + n + n) 1) (gOrc .search ω)
    .stage0 (fun j : Fin (n + n + n) => Sum.inr (.z j))
    (fun j : Fin (1 + 1) => Sum.inr (.o false j)) (inj _ _ (inj_L n))
  obtain ⟨σR, aR, pR, qR'⟩ := query_acts (ι := Fin n ⊕ Wire (n + n + n) 1) (gOrc .search ω)
    .stage0 (fun j : Fin (n + n + n) => Sum.inr (.w j))
    (fun j : Fin (1 + 1) => Sum.inr (.o true j)) (inj _ _ (inj_R n))
  have AL : Acts ((adv n).gmat (gOrc .search ω) (qL n)) (σL.trans (Equiv.refl _)) :=
    acts_cons _ _ _ _ _ aL (acts_nil _)
  have AR : Acts ((adv n).gmat (gOrc .search ω) (qR n)) (σR.trans (Equiv.refl _)) :=
    acts_cons _ _ _ _ _ aR (acts_nil _)
  have hfin : ∀ g, (adv n).finalSt .search ω (σR (σL g)) = (adv n).afterM0 .search ω g := by
    intro g
    have e : (adv n).finalSt .search ω =
        (adv n).gmat (gOrc .search ω) (qR n) *ᵥ
          ((adv n).gmat (gOrc .search ω) (qL n) *ᵥ (adv n).afterM0 .search ω) := by
      have hnil : (adv n).gmat (gOrc .search ω) [] = 1 := rfl
      have hg1 : (adv n).g1R = [] := rfl
      have hg2 : (adv n).g1L = [] := rfl
      have hg3 : ∀ θ, (adv n).g2M θ = [] := fun _ => rfl
      have hg4 : (adv n).g0L = qL n := rfl
      have hg5 : (adv n).g0R = qR n := rfl
      unfold MSAdv.finalSt
      rw [hg1, hg2, hg3, hg4, hg5, hnil, beforeSplit_eq]
      simp only [Matrix.one_mulVec]
    rw [e]
    exact (AR _ _).trans (AL _ _)
  unfold normSq
  refine (Fintype.sum_equiv (σL.trans σR) _ _ (fun g => ?_)).symm
  rw [Equiv.trans_apply, hfin]
  by_cases hg : (adv n).afterM0 .search ω g = 0
  · rw [hg, map_zero]
    split_ifs <;> rfl
  rw [if_pos]
  refine ⟨?_, fun j => j.elim0⟩
  obtain ⟨h, rfl⟩ := Φ.surjective g
  rw [afterM0_eq n ω .search Φ hA (abort_keep n Φ h2)] at hg
  rw [init_eq] at hg
  obtain ⟨hv, h0⟩ := init_supp n 1 false (key n ω) h hg
  have hv' := supp_memT ω.1 ω.2.1 ω.2.2.1 _ _ hv
  have tgt_val : ∀ s j, Φ h (Sum.inr (tgt n s j)) = h (Sum.inr (.vin j)) := by
    intro s j
    have z : h (Sum.inr (tgt n s j)) = 0 := h0 _ (fun _ e => by
      unfold tgt at e
      split_ifs at e)
    rw [h1, z, zero_add]
  have o0 : ∀ s j, Φ h (Sum.inr (.o s j)) = 0 := by
    intro s j
    rw [h2 h _ (fun t k e => by
      have e' := Sum.inr_injective e
      unfold tgt at e'
      split_ifs at e')]
    exact h0 _ (fun _ e => by cases e)
  -- the stage-0 oracle answers `b₀` on a copy of the vessel
  have ans : ∀ q : Bits (Fin (n + n + n)), q = (fun j => h (Sum.inr (.vin j))) →
      ∀ j : Fin 1, gOrc .search ω .stage0 q j.castSucc = ω.2.2.2.2.2.1 j := by
    intro q hq j
    have hm : cosetMem ω.1 ω.2.1 ω.2.2.1 0 q := by
      unfold cosetMem
      rw [if_pos rfl, hq]
      exact hv'
    show encOpt (if cosetMem ω.1 ω.2.1 ω.2.2.1 0 q then some ω.2.2.2.2.2.1 else none)
      j.castSucc = _
    rw [if_pos hm]
    simp [encOpt]
    rw [Fin.fin_one_eq_zero j]
    all_goals rfl
  have zL : (Φ h ∘ fun j : Fin (n + n + n) => (Sum.inr (.z j) : Fin n ⊕ Wire (n + n + n) 1)) =
      fun j => h (Sum.inr (.vin j)) := funext fun j => tgt_val false j
  have wR : (σL (Φ h) ∘ fun j : Fin (n + n + n) => (Sum.inr (.w j) : Fin n ⊕ Wire (n + n + n) 1)) =
      fun j => h (Sum.inr (.vin j)) := by
    funext j
    show σL (Φ h) (Sum.inr (.w j)) = _
    rw [qL' (Φ h) _ (fun _ e => by cases e)]
    exact tgt_val true j
  intro j
  constructor
  · show σR (σL (Φ h)) (Sum.inr (.o false j.castSucc)) = _
    rw [qR' _ _ (fun _ e => by cases e)]
    have := pL (Φ h) j.castSucc
    rw [o0, zero_add] at this
    exact this.trans (ans _ zL j)
  · show σR (σL (Φ h)) (Sum.inr (.o true j.castSucc)) = _
    have := pR (σL (Φ h)) j.castSucc
    rw [qL' (Φ h) (Sum.inr (.o true j.castSucc)) (fun _ e => by cases e), o0, zero_add] at this
    exact this.trans (ans _ wR j)

lemma loss_eq : (adv n).lossGivenNotAbort .search = 0 := by
  have hpos : 0 < (adv n).notAbortProb .search := lt_of_lt_of_le one_pos (notAbort_ge n)
  have h : (adv n).winProb .search = (adv n).notAbortProb .search := by
    unfold MSAdv.winProb MSAdv.notAbortProb
    congr 1
    funext ω
    exact win_term n ω
  unfold MSAdv.lossGivenNotAbort
  rw [h, div_self hpos.ne', sub_self]

end Run

lemma polyBounded_const (k : ℕ) : PPADSIS.SubexpSIS.PolyBounded (fun _ => k) :=
  polyBounded_le _ k (fun _ => le_rfl)

end QubitTracking.Dev.G

namespace QubitTracking

open QubitTracking.Dev.C QubitTracking.Dev.G

theorem chk_lemma_6_20_disproof :
    ¬ (∀ (n ne m0 m1 : ℕ → ℕ) (_hn : PPADSIS.SubexpSIS.PolyBounded n)
    (_hne : PPADSIS.SubexpSIS.PolyBounded ne) (_hm0 : PPADSIS.SubexpSIS.PolyBounded m0)
    (_hm1 : PPADSIS.SubexpSIS.PolyBounded m1) (_hnl : ∀ l, l ≤ n l)
    (A : (l : ℕ) → MSAdv (ne l) (n l) (m0 l) (m1 l)) (_hA : MSEfficient A .search)
    (_hε' : ∃ p : ℕ → ℕ, PPADSIS.SubexpSIS.PolyBounded p ∧
      ∀ l, (1 : ℝ) ≤ (p l : ℝ) * (A l).notAbortProb .search),
    ∃ ν : ℕ → ℝ, PPADSIS.SubexpSIS.Negligible ν ∧
      ∀ l, (A l).plusOverlap ≤
        1 / (2 : ℝ) ^ (m0 l) + 2 * Real.sqrt 2 * Real.sqrt ((A l).lossGivenNotAbort .search) +
          ν l) := by
  intro H
  have heff : MSEfficient (ne := fun l => l) (n := fun l => l) (m0 := fun _ => 1)
      (m1 := fun _ => 0) (fun l => Dev.G.adv l) .search := by
    refine ⟨fun l => 2 * (l + l + l) + 2, ⟨3, fun l => ?_⟩,
      fun l => ⟨Dev.G.adv_valid l, (adv_size l).le⟩⟩
    show 2 * (l + l + l) + 2 ≤ (l + 2) ^ 3
    have h4 : 4 ≤ (l + 2) ^ 2 := Nat.pow_le_pow_left (by omega : 2 ≤ l + 2) 2
    have h3 : (l + 2) ^ 3 = (l + 2) ^ 2 * (l + 2) := pow_succ _ _
    have h5 : 4 * (l + 2) ≤ (l + 2) ^ 2 * (l + 2) := Nat.mul_le_mul_right _ h4
    have h6 : 6 * l + 2 ≤ (l + 2) ^ 3 := by
      have h7 : (l + 2) ^ 3 = l ^ 3 + 6 * l ^ 2 + 12 * l + 8 := by ring
      omega
    omega
  have hinv : ∃ p : ℕ → ℕ, PPADSIS.SubexpSIS.PolyBounded p ∧
      ∀ l, (1 : ℝ) ≤ (p l : ℝ) * (Dev.G.adv l).notAbortProb .search := by
    refine ⟨fun _ => 1, polyBounded_const 1, fun l => ?_⟩
    rw [Nat.cast_one, one_mul]
    exact notAbort_ge l
  obtain ⟨ν, hν, h⟩ := H (fun l => l) (fun l => l) (fun _ => 1) (fun _ => 0) polyBounded_id
    polyBounded_id (polyBounded_const 1) (polyBounded_const 0) (fun _ => le_rfl)
    (fun l => Dev.G.adv l) heff hinv
  obtain ⟨l₀, hl⟩ := hν.2 1 one_pos
  set L := max l₀ 4 with hL
  have h1 := h L
  rw [plusOverlap_eq, loss_eq, Real.sqrt_zero, mul_zero, add_zero, pow_one] at h1
  have h2 := hl L (le_max_left _ _)
  rw [Real.rpow_neg_one] at h2
  have h3 : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast le_max_right l₀ 4
  have h4 : ((L : ℝ))⁻¹ ≤ 4⁻¹ := inv_anti₀ (by norm_num) h3
  have : (1 : ℝ) ≤ 1 / 2 + 4⁻¹ := h1.trans (add_le_add le_rfl (h2.trans h4))
  norm_num at this

end QubitTracking
end

theorem solution : type_of% @QubitTracking.chk_lemma_6_20_disproof := @QubitTracking.chk_lemma_6_20_disproof
