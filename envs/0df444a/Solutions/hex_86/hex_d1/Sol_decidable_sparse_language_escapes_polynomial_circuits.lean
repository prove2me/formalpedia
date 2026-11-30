-- Prove2me | solution 1 for decidable_sparse_language_escapes_polynomial_circuits
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:30:47.995507+00:00
-- url     : https://prove2.me/submissions/57308f99-9b10-4621-a629-f810aaaa8b9d

import Definitions.hex_30.hex_74.Def_B66P0402
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open SparseCircuitDiagonal

namespace SparseCircuitDiagonal

/-- Exact description count for the explicit bounded-fan-in gate encoding.
    Each gate has two constants, two choices of unary wire gate per wire, and
    two binary gate types per ordered pair of wires. -/
theorem circuitCode_card (n s : ℕ) :
    Fintype.card (CircuitCode n s) =
      (2 + 2 * (n + s) + 2 * (n + s) ^ 2) ^ s * (n + s) := by
  classical
  have gc (m : ℕ) : Fintype.card (Gate m)=2+2*m+2*m^2 := by
    rw [Fintype.card_congr (gateCode m)]
    simp only [Fintype.card_sum,Fintype.card_bool,Fintype.card_fin,Fintype.card_prod]; ring
  simp [CircuitCode,gc]

private theorem slots (n : ℕ) (h : 8≤n.log2) : n.log2^2+1≤n := by
  have growth (l : ℕ) (hl : 8≤l) : l^2+1≤2^l := by
    obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le hl
    clear hl
    induction e with
    | zero => decide
    | succ e ih =>
      have g : (8+e+1)^2+1≤2*((8+e)^2+1) := by
        nlinarith [Nat.zero_le e,Nat.zero_le (e^2)]
      change (8+e+1)^2+1≤2^(8+e+1)
      rw [show 2^(8+e+1)=2*2^(8+e) by exact (pow_succ' 2 (8+e))]
      exact g.trans (Nat.mul_le_mul_left 2 ih)
  exact (growth _ h).trans ((Nat.le_log2 (show n≠0 by intro z; simp [z] at h)).mp le_rfl)
private theorem countCodes (n : ℕ) (h : 8≤n.log2) : Fintype.card (CodeUpTo n (gateThreshold n))<2^(supportSize n) := by
  classical
  let l := n.log2; let g := l^2/2; let S := 2^g; let D := 2^(g+1)
  have l8 : 8≤l := h
  have gg : 16≤g := by
    have hl : 32≤l^2 := by nlinarith
    exact (Nat.le_div_iff_mul_le (by decide)).mpr hl
  have lg : l+1≤g := by
    have hl : (l+1)*2≤l^2 := by nlinarith
    exact (Nat.le_div_iff_mul_le (by decide)).mpr hl
  have left : n≤S := (Nat.lt_log2_self).le.trans (Nat.pow_le_pow_right (by decide) lg)
  have wid : n+S≤D := by dsimp [D]; rw [pow_succ]; omega
  have gate (s : ℕ) (hs : s≤S) : Fintype.card (CircuitCode n s)≤2^((2*g+5)*S+(g+1)) := by
    rw [circuitCode_card,pow_add,pow_mul]
    have w : n+s≤D := (Nat.add_le_add_left hs n).trans wid
    have P : 2+2*(n+s)+2*(n+s)^2≤8*D^2 := by
      have p : 1≤D := Nat.two_pow_pos _
      have e : (n+s)^2≤D^2 := Nat.pow_le_pow_left w 2
      nlinarith
    have eq : 8*D^2=2^(2*g+5) := by
      dsimp [D]; rw [←pow_mul]; change 2^3*2^((g+1)*2)=_; rw [←pow_add]; congr 1; omega
    rw [eq] at P
    exact Nat.mul_le_mul ((Nat.pow_le_pow_left P s).trans (Nat.pow_le_pow_right (Nat.two_pow_pos _) hs)) w
  have H : Fintype.card (CodeUpTo n S)≤2^((2*g+5)*S+2*(g+1)) := by
    rw [Fintype.card_sigma, show (2*g+5)*S+2*(g+1)=((2*g+5)*S+(g+1))+(g+1) by omega, pow_add,Nat.mul_comm]
    calc
      _ ≤ ∑ _ : Fin (S+1), 2^((2*g+5)*S+(g+1)) := Finset.sum_le_sum (fun s _ => gate s (Nat.le_of_lt_succ s.isLt))
      _ = (S+1)*2^((2*g+5)*S+(g+1)) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (by change S+1≤2^(g+1); rw [pow_succ]; have h : 0<S := Nat.two_pow_pos _; omega)
  have q (u : ℕ) (hu : 16≤u) : 2*u+5≤2^(u-2) := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hu
    induction d with
    | zero => decide
    | succ d ih =>
      change 2*(16+d+1)+5≤2^(16+d+1-2)
      rw [show 16+d+1-2=(16+d-2)+1 by omega,pow_succ]
      omega
  have exponent : (2*g+5)*S+2*(g+1)<2^(l^2) := by
    let M := 2^(g-2)
    have four : S=M*4 := by change 2^g=2^(g-2)*2^2; rw [←pow_add]; congr 1; omega
    have comp : (2*g+5)*S≤M*S := Nat.mul_le_mul_right _ (q g gg)
    have comp2 : 2*(g+1)≤M := (by omega : 2*(g+1)≤2*g+5).trans (q g gg)
    have pos : 0<M := Nat.two_pow_pos _
    have lt : M*S+M<S*S := by rw [four]; nlinarith
    have le : S*S≤2^(l^2) := by
      change 2^g*2^g≤2^(l^2)
      rw [←pow_add]
      apply Nat.pow_le_pow_right (by decide)
      dsimp [g]; omega
    exact (Nat.add_le_add comp comp2).trans_lt (lt.trans_le le)
  exact H.trans_lt (Nat.pow_lt_pow_right (by decide) exponent)
private theorem enoughTables (n : ℕ) (h : 8≤n.log2) : 2^(supportSize n) ≤
    (Finset.univ.filter (fun t : Table n => (tableSupport t).card=supportSize n)).card := by
  classical
  let K := supportSize n
  have room : K*2≤2^n := by
    rw [show K*2=2^(n.log2^2+1) by rw [pow_succ]; rfl]
    exact Nat.pow_le_pow_right (by decide) (slots n h)
  let J := ((Equiv.prodCongr (Equiv.refl (Fin K)) finTwoEquiv.symm).trans finProdFinEquiv).toEmbedding.trans
    ((Fin.castLEEmb room).trans (wordCode n).toEmbedding)
  let S := fun b : Fin K → Bool => Finset.univ.map ⟨fun i => J (i,b i),fun i j p => congrArg Prod.fst (J.injective p)⟩
  let t := fun b : Fin K → Bool => fun x : Input n => decide (x∈S b)
  have support (b : Fin K → Bool) : tableSupport (t b)=S b := by ext x; simp [tableSupport,t]
  have inj : Function.Injective t := by
    intro b c e; funext i
    have g := congrArg tableSupport e
    rw [support,support] at g
    have m : J (i,b i)∈S c := g ▸ (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    obtain ⟨j,_,p⟩ := Finset.mem_map.mp m
    obtain eq := J.injective p
    have e₁ : j=i := congrArg Prod.fst eq
    simpa [e₁] using (congrArg Prod.snd eq).symm
  have sub : Finset.univ.image t⊆Finset.univ.filter (fun t : Table n => (tableSupport t).card=K) := by
    intro z hz; obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hz; simp [support,S]
  have c := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj] at c
  simpa [K] using c
private theorem goodSearch (n : ℕ) (h : 8≤n.log2) :
    (tableSupport (chosenTable n (gateThreshold n))).card=supportSize n ∧
    ∀ s≤gateThreshold n, ∀ t : CircuitCode n s, chosenTable n (gateThreshold n)≠circuitTable t := by
  classical
  have lt : (represented n (gateThreshold n)).card < (Finset.univ.filter (fun t : Table n => (tableSupport t).card=supportSize n)).card :=
    ((Finset.card_image_le.trans_eq Finset.card_univ).trans_lt (countCodes n h)).trans_le (enoughTables n h)
  obtain ⟨t,hp,hr⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
  have nz : (candidates n (gateThreshold n)).Nonempty := ⟨(tableCode n).symm t,by simp [candidates,(Finset.mem_filter.mp hp).2,hr]⟩
  have H := chosenTable_spec _ _ nz
  exact ⟨H.1,fun s hs code e => H.2 (Finset.mem_image.mpr ⟨⟨⟨s,Nat.lt_succ_of_le hs⟩,code⟩,Finset.mem_univ _,e.symm⟩)⟩
private theorem supportBound (n : ℕ) : (tableSupport (chosenTable n (gateThreshold n))).card≤supportSize n := by
  unfold chosenTable; split
  · next h =>
      have hm := Finset.min'_mem (candidates n (gateThreshold n)) h
      exact ((Finset.mem_filter.mp hm).2.1).le
  · simp [tableSupport]
private theorem growthDensity (a : ℕ) : ∃ N : ℕ,∀ n : ℕ, n≥N → (n.log2^2)^a≤n := by
  have small := (isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) (2*a) (by norm_num : (1:ℝ)<2)).bound (by norm_num : (0:ℝ)<1)
  obtain ⟨L,hl⟩ := Filter.eventually_atTop.mp small
  refine ⟨2^L,fun n hn => ?_⟩
  have n0 : n≠0 := by have := Nat.two_pow_pos L; omega
  have l : L≤n.log2 := (Nat.le_log2 n0).mpr hn
  have t := hl _ l
  simp only [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤(n.log2:ℝ)^(2*a)),abs_of_nonneg (by positivity : 0≤(2:ℝ)^n.log2),one_mul,pow_mul] at t
  exact (show (n.log2^2)^a≤2^n.log2 by exact_mod_cast t).trans ((Nat.le_log2 n0).mp le_rfl)
private theorem growthGates (c d : ℕ) : ∃ N,∀ n≥N,c*n^d<gateThreshold n := by
  let L := 16*(c+d+2)
  refine ⟨2^L,fun n hn => ?_⟩
  have n0 : n≠0 := by have := Nat.two_pow_pos L; omega
  have h : L≤n.log2 := (Nat.le_log2 n0).mpr hn
  have a : c≤2^c := (Nat.lt_two_pow_self).le
  have b : n≤2^(n.log2+1) := (Nat.lt_log2_self).le
  have g : c+(n.log2+1)*d<n.log2^2/2 := by
    have h₁ : 16*d+16≤n.log2 := by dsimp [L] at h; omega
    have h₂ : 16*c+16≤n.log2 := by dsimp [L] at h; omega
    have p : 4*(c+(n.log2+1)*d+1)≤n.log2^2 := by nlinarith
    omega
  calc
    _ ≤ 2^c*(2^(n.log2+1))^d := Nat.mul_le_mul a (Nat.pow_le_pow_left b _)
    _ = 2^(c+(n.log2+1)*d) := by rw [←pow_mul,pow_add]
    _ < _ := Nat.pow_lt_pow_right (by decide) g

end SparseCircuitDiagonal

theorem solution (n : ℕ) :
    (SparseCircuitDiagonal.tableSupport (SparseCircuitDiagonal.chosenTable n (SparseCircuitDiagonal.gateThreshold n))).card≤SparseCircuitDiagonal.supportSize n ∧
    (8≤n.log2 → (SparseCircuitDiagonal.tableSupport (SparseCircuitDiagonal.chosenTable n (SparseCircuitDiagonal.gateThreshold n))).card=SparseCircuitDiagonal.supportSize n ∧
      ∀ s≤SparseCircuitDiagonal.gateThreshold n, ∀ t : SparseCircuitDiagonal.CircuitCode n s,
        SparseCircuitDiagonal.chosenTable n (SparseCircuitDiagonal.gateThreshold n)≠SparseCircuitDiagonal.circuitTable t) ∧
    (∀ a : ℕ, ∃ N : ℕ,∀ m : ℕ,m≥N → (m.log2^2)^a≤m) ∧
    (∀ c d : ℕ, ∃ N : ℕ,∀ m : ℕ,m≥N → c*m^d<SparseCircuitDiagonal.gateThreshold m) ∧
    (∀ c d : ℕ, ∃ N : ℕ,∀ m : ℕ,m≥N →
      c*m^d < (SparseCircuitDiagonal.tableSupport (SparseCircuitDiagonal.chosenTable m
        (SparseCircuitDiagonal.gateThreshold m))).card) := by
  refine ⟨SparseCircuitDiagonal.supportBound n,SparseCircuitDiagonal.goodSearch n,
    SparseCircuitDiagonal.growthDensity,SparseCircuitDiagonal.growthGates,fun c d => ?_⟩
  obtain ⟨N,hN⟩ := SparseCircuitDiagonal.growthGates c d
  refine ⟨max N 256,fun m hm => ?_⟩
  have h256 : 256≤m := (le_max_right _ _).trans hm
  have hlog : 8≤m.log2 := (Nat.le_log2 (show m≠0 by omega)).mpr h256
  rw [(SparseCircuitDiagonal.goodSearch m hlog).1]
  exact (hN m ((le_max_left _ _).trans hm)).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _))
