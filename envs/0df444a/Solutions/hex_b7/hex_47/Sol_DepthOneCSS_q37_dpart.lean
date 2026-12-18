-- Prove2me | solution 1 for DepthOneCSS.q37_dpart
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:02:50.964092+00:00
-- url     : https://prove2.me/submissions/6aa0a87a-6c9c-44d3-8667-cbf054c6d383

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_bf.hex_64.Def_DepthOneCSS_Coupling
import Definitions.hex_5a.hex_79.Def_DepthOneCSS_Clifford
import Definitions.hex_61.hex_1a.Def_DepthOneCSS_Q37
import Theorems.hex_d1.hex_27.Thm_DepthOneCSS_q37_distance
import Theorems.hex_33.hex_bd.Thm_DepthOneCSS_eq_a5

set_option autoImplicit false

open Finset Matrix

open DepthOneCSS

namespace Q37Aux

abbrev V := BVec (Fin 37)

def vecOf (m : ℕ) : V := fun i => if m.testBit i.val then 1 else 0

def pcR : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, m => m % 2 + pcR k (m / 2)

lemma vecOf_xor (a b : ℕ) : vecOf (a ^^^ b) = vecOf a + vecOf b := by
  funext i
  simp only [vecOf, Nat.testBit_xor, Pi.add_apply]
  cases a.testBit i.val <;> cases b.testBit i.val <;> decide

lemma vecOf_zero : vecOf 0 = 0 := by
  funext i; simp [vecOf]

lemma pcR_eq (k m : ℕ) : pcR k m = ∑ i : Fin k, (if m.testBit i.val then 1 else 0) := by
  induction k generalizing m with
  | zero => simp [pcR]
  | succ k ih =>
    rw [pcR, ih, Fin.sum_univ_succ]
    congr 1
    · simp only [Fin.val_zero, Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]
    · apply Finset.sum_congr rfl
      intro i _
      simp only [Fin.val_succ, Nat.testBit_succ]

lemma wt_vecOf (m : ℕ) : wt (vecOf m) = pcR 37 m := by
  rw [pcR_eq]
  unfold wt supp
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  unfold vecOf
  cases m.testBit i.val <;> simp

lemma dot_vecOf (a b : ℕ) : vecOf a ⬝ᵥ vecOf b = ((pcR 37 (a &&& b) : ℕ) : ZMod 2) := by
  rw [pcR_eq]
  unfold dotProduct vecOf
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  simp only [Nat.testBit_land]
  cases a.testBit i.val <;> cases b.testBit i.val <;> simp

lemma natCast_zmod2_eq_one (n : ℕ) : ((n : ℕ) : ZMod 2) = 1 ↔ n % 2 = 1 := by
  rw [← ZMod.natCast_mod n 2]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h] <;> decide

def XL : List ℕ := [393216, 4294968320, 8589936640, 17179873280, 68719493120, 1179654, 2129929, 33620001, 117440528, 142606416, 3221226240, 34896617600, 276299840, 35458654464, 12885246128, 21485324806, 2215797824, 705960192]
def ZL : List ℕ := [6, 32776, 65568, 4718592, 268959744, 142607104, 167772208, 2684363008, 3305111552, 20979920, 68550736, 94404672, 103809027, 5368718976, 34946973697, 42949675904, 53150224896, 106300457088]
def XbarN : ℕ := 2162806
def ZbarN : ℕ := 1610711425

def getN (l : List ℕ) (i : ℕ) : ℕ := l.getD i 0

lemma mem_perp_iff (Y : Submodule (ZMod 2) V) (v : V) :
    v ∈ perp Y ↔ ∀ y ∈ Y, y ⬝ᵥ v = 0 := Iff.rfl

lemma mem_perp_span {ι : Type*} [Fintype ι] (S : Set (BVec ι)) (v : BVec ι) :
    v ∈ perp (Submodule.span (ZMod 2) S) ↔ ∀ y ∈ S, y ⬝ᵥ v = 0 := by
  constructor
  · intro h y hy
    exact h y (Submodule.subset_span hy)
  · intro h y hy
    induction hy using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => exact zero_dotProduct v
    | add x y _ _ hx hy =>
      show (x + y) ⬝ᵥ v = 0
      rw [add_dotProduct]
      rw [show x ⬝ᵥ v = 0 from hx, show y ⬝ᵥ v = 0 from hy, add_zero]
    | smul a x _ hx =>
      show (a • x) ⬝ᵥ v = 0
      rw [smul_dotProduct, show x ⬝ᵥ v = 0 from hx, smul_zero]


lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide


lemma dot_zero_of (a b : ℕ) (h : pcR 37 (a &&& b) % 2 = 0) : vecOf a ⬝ᵥ vecOf b = 0 := by
  rw [dot_vecOf, ← ZMod.natCast_mod, h]; rfl

lemma dot_one_of (a b : ℕ) (h : pcR 37 (a &&& b) % 2 = 1) : vecOf a ⬝ᵥ vecOf b = 1 := by
  rw [dot_vecOf, natCast_zmod2_eq_one]; exact h

def xc (k : Fin 18) : V := vecOf (getN XL k)
def zc (k : Fin 18) : V := vecOf (getN ZL k)

lemma xlist : q37XChecks.map lab = List.ofFn xc := by decide +kernel
lemma zlist : q37ZChecks.map lab = List.ofFn zc := by decide +kernel

lemma SX_eq : q37.SX = Submodule.span (ZMod 2) (Set.range xc) := by
  show Submodule.span (ZMod 2) {v | v ∈ q37XChecks.map lab} = _
  rw [xlist]
  congr 1
  ext v
  exact List.mem_ofFn' xc v

lemma SZ_eq : q37.SZ = Submodule.span (ZMod 2) (Set.range zc) := by
  show Submodule.span (ZMod 2) {v | v ∈ q37ZChecks.map lab} = _
  rw [zlist]
  congr 1
  ext v
  exact List.mem_ofFn' zc v

lemma Xbar_eq : q37Xbar = vecOf XbarN := by decide +kernel
lemma Zbar_eq : q37Zbar = vecOf ZbarN := by decide +kernel

lemma mem_perp_SZ (v : V) : v ∈ perp q37.SZ ↔ ∀ k, zc k ⬝ᵥ v = 0 := by
  rw [SZ_eq, mem_perp_span]
  simp

lemma mem_perp_SX (v : V) : v ∈ perp q37.SX ↔ ∀ k, xc k ⬝ᵥ v = 0 := by
  rw [SX_eq, mem_perp_span]
  simp

lemma xc_mem (k : Fin 18) : xc k ∈ q37.SX := by
  rw [SX_eq]; exact Submodule.subset_span ⟨k, rfl⟩

lemma zc_mem (k : Fin 18) : zc k ∈ q37.SZ := by
  rw [SZ_eq]; exact Submodule.subset_span ⟨k, rfl⟩

lemma valid_nat : ∀ k k' : Fin 18, pcR 37 (getN ZL k &&& getN XL k') % 2 = 0 := by decide +kernel

lemma q37_valid : q37.IsValid := by
  unfold CSSCode.IsValid
  rw [SX_eq, Submodule.span_le]
  rintro _ ⟨k', rfl⟩
  rw [SetLike.mem_coe, mem_perp_SZ]
  intro k
  exact dot_zero_of _ _ (valid_nat k k')

lemma Xbar_perp_nat : ∀ k : Fin 18, pcR 37 (getN ZL k &&& XbarN) % 2 = 0 := by decide +kernel
lemma Zbar_perp_nat : ∀ k : Fin 18, pcR 37 (getN XL k &&& ZbarN) % 2 = 0 := by decide +kernel
lemma XZ_nat : pcR 37 (XbarN &&& ZbarN) % 2 = 1 := by decide +kernel

lemma Xbar_perp : q37Xbar ∈ perp q37.SZ := by
  rw [mem_perp_SZ, Xbar_eq]; intro k; exact dot_zero_of _ _ (Xbar_perp_nat k)

lemma Zbar_perp : q37Zbar ∈ perp q37.SX := by
  rw [mem_perp_SX, Zbar_eq]; intro k; exact dot_zero_of _ _ (Zbar_perp_nat k)

lemma XZ_dot : q37Xbar ⬝ᵥ q37Zbar = 1 := by
  rw [Xbar_eq, Zbar_eq]; exact dot_one_of _ _ XZ_nat


lemma perpSZ_of (a : ℕ) (h : ∀ k : Fin 18, pcR 37 (getN ZL k &&& a) % 2 = 0) :
    vecOf a ∈ perp q37.SZ := by
  rw [mem_perp_SZ]; intro k; exact dot_zero_of _ _ (h k)

lemma perpSX_of (a : ℕ) (h : ∀ k : Fin 18, pcR 37 (getN XL k &&& a) % 2 = 0) :
    vecOf a ∈ perp q37.SX := by
  rw [mem_perp_SX]; intro k; exact dot_zero_of _ _ (h k)


lemma Xbar_notin : q37Xbar ∉ q37.SX := by
  intro h
  have : q37Xbar ⬝ᵥ q37Zbar = 0 := (mem_perp_iff _ _).mp Zbar_perp q37Xbar h
  rw [XZ_dot] at this
  exact absurd this (by decide)

lemma Zbar_notin : q37Zbar ∉ q37.SZ := by
  intro h
  have : q37Zbar ⬝ᵥ q37Xbar = 0 := (mem_perp_iff _ _).mp Xbar_perp q37Zbar h
  rw [dotProduct_comm, XZ_dot] at this
  exact absurd this (by decide)

lemma Xbar_LX : q37Xbar ∈ q37.LX := ⟨Xbar_perp, Xbar_notin⟩
lemma Zbar_LZ : q37Zbar ∈ q37.LZ := ⟨Zbar_perp, Zbar_notin⟩


/-! ## Partition distances -/


lemma ge7X (v : V) (hv : v ∈ perp q37.SZ) (hvX : v ∉ q37.SX) : 7 ≤ wt v := by
  have h1 : q37.dX ≤ (wt v : ℕ∞) := iInf₂_le v ⟨hv, hvX⟩
  rw [q37_distance.2.2.1] at h1
  exact_mod_cast h1

lemma ge7Z (v : V) (hv : v ∈ perp q37.SX) (hvZ : v ∉ q37.SZ) : 7 ≤ wt v := by
  have h1 : q37.dZ ≤ (wt v : ℕ∞) := iInf₂_le v ⟨hv, hvZ⟩
  rw [q37_distance.2.2.2.1] at h1
  exact_mod_cast h1

lemma f37_fib : ∀ b : Fin 15, (univ.filter fun i => f37Part i = b).card ≤ 3 := by decide +kernel

lemma Zbar_nontriv : q37.IsNontrivialLogical 0 q37Zbar :=
  ⟨Submodule.zero_mem _, Zbar_perp, fun h => Zbar_notin h.2⟩

lemma f37_Zbar : CSSCode.partsMet f37Part (pauliSupp 0 q37Zbar) = 3 := by decide +kernel

lemma partDist_f37 : q37.partDist f37Part = 3 := by
  apply le_antisymm
  · calc q37.partDist f37Part ≤ ((CSSCode.partsMet f37Part (pauliSupp 0 q37Zbar) : ℕ) : ℕ∞) :=
          iInf₂_le ((0 : V), q37Zbar) Zbar_nontriv
      _ = 3 := by rw [f37_Zbar]; rfl
  · have h := (eq_a5 q37 q37_valid f37Part 3 (by norm_num) f37_fib).2.2.1
    rw [q37_distance.2.2.2.2.1] at h
    exact (h (by norm_num)).1

/-- A computable description of `linePart`. -/
def lp (k : Fin 37) : Fin 7 ⊕ Fin 37 :=
  if k ∈ lineTriple 0 then Sum.inl 0 else if k ∈ lineTriple 1 then Sum.inl 1 else
  if k ∈ lineTriple 2 then Sum.inl 2 else if k ∈ lineTriple 3 then Sum.inl 3 else
  if k ∈ lineTriple 4 then Sum.inl 4 else if k ∈ lineTriple 5 then Sum.inl 5 else
  if k ∈ lineTriple 6 then Sum.inl 6 else Sum.inr k

lemma lp_in : ∀ (k : Fin 37) (j : Fin 7), k ∈ lineTriple j → lp k = Sum.inl j := by decide +kernel
lemma lp_out : ∀ k : Fin 37, (∀ j, k ∉ lineTriple j) → lp k = Sum.inr k := by decide +kernel
lemma lt_inj : ∀ (k : Fin 37) (j j' : Fin 7), k ∈ lineTriple j → k ∈ lineTriple j' → j = j' := by
  decide +kernel

lemma linePart_eq : linePart = lp := by
  funext k
  unfold linePart
  by_cases h : ∃ j, k ∈ lineTriple j
  · rw [dif_pos h]
    have hs := h.choose_spec
    have h' := h
    obtain ⟨j, hj⟩ := h'
    rw [lp_in k j hj]
    congr 1
    exact lt_inj k _ _ hs hj
  · rw [dif_neg h]
    push Not at h
    rw [lp_out k h]

lemma lp_fib : ∀ b : Fin 7 ⊕ Fin 37, (univ.filter fun i => lp i = b).card ≤ 3 := by decide +kernel

def lineLogN : ℕ := 98431

lemma lineLog_eq : (lab [1, 2, 3, 4, 5, 6, 7, 16, 17] : V) = vecOf lineLogN := by decide +kernel
lemma lineLog_perp_nat : ∀ k : Fin 18, pcR 37 (getN ZL k &&& lineLogN) % 2 = 0 := by decide +kernel
lemma lineLog_Zbar : pcR 37 (lineLogN &&& ZbarN) % 2 = 1 := by decide +kernel

lemma lineLog_nontriv : q37.IsNontrivialLogical (lab [1, 2, 3, 4, 5, 6, 7, 16, 17]) 0 := by
  refine ⟨?_, Submodule.zero_mem _, ?_⟩
  · rw [lineLog_eq]; exact perpSZ_of _ lineLog_perp_nat
  · rintro ⟨h, _⟩
    have h0 : (lab [1, 2, 3, 4, 5, 6, 7, 16, 17] : V) ⬝ᵥ q37Zbar = 0 :=
      (mem_perp_iff _ _).mp Zbar_perp _ h
    rw [lineLog_eq, Zbar_eq, dot_one_of _ _ lineLog_Zbar] at h0
    exact absurd h0 (by decide)

lemma line_log_parts : CSSCode.partsMet lp (pauliSupp (lab [1, 2, 3, 4, 5, 6, 7, 16, 17]) 0) = 3 := by
  decide +kernel

lemma partDist_line : q37.partDist linePart = 3 := by
  rw [linePart_eq]
  apply le_antisymm
  · calc q37.partDist lp ≤
          ((CSSCode.partsMet lp (pauliSupp (lab [1, 2, 3, 4, 5, 6, 7, 16, 17]) 0) : ℕ) : ℕ∞) :=
          iInf₂_le ((lab [1, 2, 3, 4, 5, 6, 7, 16, 17] : V), (0 : V)) lineLog_nontriv
      _ = 3 := by rw [line_log_parts]; rfl
  · have h := (eq_a5 q37 q37_valid lp 3 (by norm_num) lp_fib).2.2.1
    rw [q37_distance.2.2.2.2.1] at h
    exact (h (by norm_num)).1

/-! ## Two blocks -/

section Prod

variable {σ : Type*} [Fintype σ]

lemma joinVec_dot' (a a' : BVec σ) (u u' : BVec σ) :
    joinVec a u ⬝ᵥ joinVec a' u' = a ⬝ᵥ a' + u ⬝ᵥ u' := by
  simp [joinVec, dotProduct, Fintype.sum_sum_type]

lemma joinVec_parts' (x : BVec (σ ⊕ σ)) :
    joinVec (fun i => x (Sum.inl i)) (fun q => x (Sum.inr q)) = x := by
  funext j; cases j <;> rfl

lemma mem_prodSub' (A B : Submodule (ZMod 2) (BVec σ)) (x : BVec (σ ⊕ σ)) :
    x ∈ prodSub A B ↔ (fun i => x (Sum.inl i)) ∈ A ∧ (fun q => x (Sum.inr q)) ∈ B := by
  simp only [prodSub, Submodule.mem_inf, Submodule.mem_comap]
  rfl

lemma perp_prodSub_left (A B : Submodule (ZMod 2) (BVec σ)) (x : BVec (σ ⊕ σ))
    (hx : x ∈ perp (prodSub A B)) : (fun i => x (Sum.inl i)) ∈ perp A := by
  intro y hy
  have hj : joinVec y 0 ∈ prodSub A B := by
    rw [mem_prodSub']; exact ⟨hy, Submodule.zero_mem _⟩
  have := hx _ hj
  rw [← joinVec_parts' x] at this
  change joinVec y 0 ⬝ᵥ joinVec (fun i => x (Sum.inl i)) (fun q => x (Sum.inr q)) = 0 at this
  rw [joinVec_dot', zero_dotProduct, add_zero] at this
  exact this

lemma perp_prodSub_right (A B : Submodule (ZMod 2) (BVec σ)) (x : BVec (σ ⊕ σ))
    (hx : x ∈ perp (prodSub A B)) : (fun q => x (Sum.inr q)) ∈ perp B := by
  intro y hy
  have hj : joinVec 0 y ∈ prodSub A B := by
    rw [mem_prodSub']; exact ⟨Submodule.zero_mem _, hy⟩
  have := hx _ hj
  rw [← joinVec_parts' x] at this
  change joinVec 0 y ⬝ᵥ joinVec (fun i => x (Sum.inl i)) (fun q => x (Sum.inr q)) = 0 at this
  rw [joinVec_dot', zero_dotProduct, zero_add] at this
  exact this

lemma perp_prodSub_inl (A B : Submodule (ZMod 2) (BVec σ)) (a : BVec σ) (ha : a ∈ perp A) :
    (inlVec a : BVec (σ ⊕ σ)) ∈ perp (prodSub A B) := by
  intro y hy
  rw [mem_prodSub'] at hy
  rw [← joinVec_parts' y]
  change joinVec (fun i => y (Sum.inl i)) (fun q => y (Sum.inr q)) ⬝ᵥ joinVec a 0 = 0
  rw [joinVec_dot', dotProduct_zero, add_zero]
  exact ha _ hy.1

end Prod

lemma card_image_ge_left (a b : BVec (Fin 37 ⊕ Fin 37)) :
    wt (fun i => a (Sum.inl i)) ≤ CSSCode.partsMet blockPairPart (pauliSupp a b) := by
  unfold wt CSSCode.partsMet
  apply Finset.card_le_card
  intro i hi
  unfold supp at hi
  rw [Finset.mem_filter] at hi
  rw [Finset.mem_image]
  refine ⟨Sum.inl i, ?_, rfl⟩
  unfold pauliSupp; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, Or.inl hi.2⟩

lemma card_image_ge_right (a b : BVec (Fin 37 ⊕ Fin 37)) :
    wt (fun i => a (Sum.inr i)) ≤ CSSCode.partsMet blockPairPart (pauliSupp a b) := by
  unfold wt CSSCode.partsMet
  apply Finset.card_le_card
  intro i hi
  unfold supp at hi
  rw [Finset.mem_filter] at hi
  rw [Finset.mem_image]
  refine ⟨Sum.inr i, ?_, rfl⟩
  unfold pauliSupp; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, Or.inl hi.2⟩

lemma card_image_ge_left' (a b : BVec (Fin 37 ⊕ Fin 37)) :
    wt (fun i => b (Sum.inl i)) ≤ CSSCode.partsMet blockPairPart (pauliSupp a b) := by
  unfold wt CSSCode.partsMet
  apply Finset.card_le_card
  intro i hi
  unfold supp at hi
  rw [Finset.mem_filter] at hi
  rw [Finset.mem_image]
  refine ⟨Sum.inl i, ?_, rfl⟩
  unfold pauliSupp; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, Or.inr hi.2⟩

lemma card_image_ge_right' (a b : BVec (Fin 37 ⊕ Fin 37)) :
    wt (fun i => b (Sum.inr i)) ≤ CSSCode.partsMet blockPairPart (pauliSupp a b) := by
  unfold wt CSSCode.partsMet
  apply Finset.card_le_card
  intro i hi
  unfold supp at hi
  rw [Finset.mem_filter] at hi
  rw [Finset.mem_image]
  refine ⟨Sum.inr i, ?_, rfl⟩
  unfold pauliSupp; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, Or.inr hi.2⟩

lemma block_Xbar : CSSCode.partsMet blockPairPart
    (pauliSupp (inlVec q37Xbar : BVec (Fin 37 ⊕ Fin 37)) 0) = 7 := by decide +kernel

lemma partDist_block : (q37.prod q37).partDist blockPairPart = 7 := by
  apply le_antisymm
  · have hmem : ((inlVec q37Xbar : BVec (Fin 37 ⊕ Fin 37)), (0 : BVec (Fin 37 ⊕ Fin 37))) ∈
        {p : BVec (Fin 37 ⊕ Fin 37) × BVec (Fin 37 ⊕ Fin 37) |
          (q37.prod q37).IsNontrivialLogical p.1 p.2} := by
      refine ⟨perp_prodSub_inl _ _ _ Xbar_perp, Submodule.zero_mem _, ?_⟩
      rintro ⟨h, _⟩
      exact Xbar_notin ((mem_prodSub' _ _ _).mp h).1
    calc _ ≤ ((CSSCode.partsMet blockPairPart
          (pauliSupp (inlVec q37Xbar : BVec (Fin 37 ⊕ Fin 37)) 0) : ℕ) : ℕ∞) := iInf₂_le _ hmem
      _ = 7 := by rw [block_Xbar]; rfl
  · apply le_iInf₂
    rintro ⟨a, b⟩ ⟨ha, hb, hn⟩
    have ha1 := perp_prodSub_left _ _ a ha
    have ha2 := perp_prodSub_right _ _ a ha
    have hb1 := perp_prodSub_left _ _ b hb
    have hb2 := perp_prodSub_right _ _ b hb
    have key : 7 ≤ CSSCode.partsMet blockPairPart (pauliSupp a b) := by
      by_cases h1 : (fun i => a (Sum.inl i)) ∈ q37.SX
      · by_cases h2 : (fun i => a (Sum.inr i)) ∈ q37.SX
        · by_cases h3 : (fun i => b (Sum.inl i)) ∈ q37.SZ
          · have h4 : (fun i => b (Sum.inr i)) ∉ q37.SZ := by
              intro h4; apply hn
              exact ⟨(mem_prodSub' _ _ _).mpr ⟨h1, h2⟩, (mem_prodSub' _ _ _).mpr ⟨h3, h4⟩⟩
            exact (ge7Z _ hb2 h4).trans (card_image_ge_right' a b)
          · exact (ge7Z _ hb1 h3).trans (card_image_ge_left' a b)
        · exact (ge7X _ ha2 h2).trans (card_image_ge_right a b)
      · exact (ge7X _ ha1 h1).trans (card_image_ge_left a b)
    exact_mod_cast key

end Q37Aux

open Q37Aux in
theorem solution :
    q37.partDist f37Part = 3 ∧ q37.partDist linePart = 3 ∧
    (q37.prod q37).partDist blockPairPart = 7 ∧
    q37.IsNontrivialLogical 0 q37Zbar ∧ CSSCode.partsMet f37Part (pauliSupp 0 q37Zbar) = 3 ∧
    q37.IsNontrivialLogical (lab [1, 2, 3, 4, 5, 6, 7, 16, 17]) 0 ∧
    CSSCode.partsMet linePart (pauliSupp (lab [1, 2, 3, 4, 5, 6, 7, 16, 17]) 0) = 3 := by
  refine ⟨partDist_f37, partDist_line, partDist_block, Zbar_nontriv, f37_Zbar, lineLog_nontriv, ?_⟩
  rw [linePart_eq]; exact line_log_parts
