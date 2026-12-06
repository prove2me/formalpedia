-- Prove2me | solution 1 for CombOpt.MinCostFlow.exists_integral_dual
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:21:40.785011+00:00
-- url     : https://prove2.me/submissions/f0408084-f68b-4ba9-be30-64b9dccf5a9b

import Mathlib
import Definitions.hex_58.hex_cf.Def_CombOpt_MinCostFlow_Digraph_IsOptimalFlow
import Definitions.hex_3d.hex_6d.Def_CombOpt_MinCostFlow_Digraph_SatisfiesOptimalityConditions
import Definitions.hex_73.hex_4a.Def_CombOpt_MinCostFlow_Digraph_IsOptimalDual
import Theorems.hex_ab.hex_e8.Thm_LinearOptimization_farkas_inequality_form_fintype
open CombOpt.MinCostFlow Matrix
open scoped Matrix

private lemma tight_multipliers {I E : Type*} [Fintype I] [Fintype E] (A : I → E → ℝ) (d : I → ℝ) (w x : E → ℝ)
    (hx : ∀ i, A i ⬝ᵥ x ≤ d i) (hm : ∀ z, (∀ i, A i ⬝ᵥ z ≤ d i) → w ⬝ᵥ z ≤ w ⬝ᵥ x) :
    ∃ l : I → ℝ, (∀ i, 0 ≤ l i) ∧ (∀ j, ∑ i, l i * A i j = w j) ∧ ∀ i, l i * (d i-A i ⬝ᵥ x) = 0 := by
  classical
  let e := Fintype.equivFin E
  let B : Matrix I (Fin (Fintype.card E)) ℝ := fun i j => A i (e.symm j)
  have dot (v : E → ℝ) (z : Fin (Fintype.card E) → ℝ) : (fun j => v (e.symm j)) ⬝ᵥ z = v ⬝ᵥ (fun j => z (e j)) := by
    simpa [dotProduct] using (e.sum_comp (fun j => v (e.symm j)*z j)).symm
  have feas (z) : B *ᵥ z ≤ d ↔ ∀ i, A i ⬝ᵥ (fun j => z (e j)) ≤ d i := by apply forall_congr'; intro i; change (_ ⬝ᵥ z ≤ _) ↔ _; rw [dot]
  obtain ⟨l,hn,hc,hv⟩ := (LinearOptimization.farkas_inequality_form_fintype B d (fun j => w (e.symm j)) (w ⬝ᵥ x) ⟨fun j => x (e.symm j),(feas _).mpr (by simpa using hx)⟩).mp (fun z hz => (dot w z).trans_le (hm _ ((feas z).mp hz)))
  have coef (j) : ∑ i, l i * A i j = w j := by
    have hh := congrFun hc (e j); change ∑ i, A i (e.symm (e j))*l i = w (e.symm (e j)) at hh; simpa [mul_comm] using hh
  have primal : ∑ i, l i * (A i ⬝ᵥ x) = w ⬝ᵥ x := by
    simp only [dotProduct,Finset.mul_sum,← mul_assoc]; rw [Finset.sum_comm]; simp only [← Finset.sum_mul,coef]
  have nn (i) : 0 ≤ l i * (d i-A i ⬝ᵥ x) := mul_nonneg (hn i) (sub_nonneg.mpr (hx i))
  have zero : ∑ i, l i*(d i-A i ⬝ᵥ x) = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg fun i _ => nn i); rw [show (∑ i, l i*(d i-A i ⬝ᵥ x)) = l ⬝ᵥ d - ∑ i, l i*(A i ⬝ᵥ x) by simp [dotProduct,mul_sub,Finset.sum_sub_distrib],primal]; exact sub_nonpos.mpr hv
  exact ⟨l,fun i => hn i,coef,fun i => (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => nn i)).mp zero i (Finset.mem_univ _)⟩

private def incidence {V E : Type*} [DecidableEq V] (G : Digraph V E) (v : V) (e : E) : ℝ := (if G.head e = v then 1 else 0) - (if G.tail e = v then 1 else 0)
private lemma inc_dot {V E : Type*} [DecidableEq V] [Fintype E] (G : Digraph V E) (v : V) (x : E → ℝ) : incidence G v ⬝ᵥ x = G.netInflow x v := by
  classical
  simp [incidence,dotProduct,Digraph.netInflow,sub_mul,Finset.sum_sub_distrib,Finset.sum_filter,ite_mul]
private lemma sum_inc {V E : Type*} [DecidableEq V] [Fintype V] (G : Digraph V E) (e : E) (y : V → ℝ) :
    ∑ v, y v * incidence G v e = y (G.head e) - y (G.tail e) := by
  classical
  simp [incidence,mul_sub,Finset.sum_sub_distrib,mul_ite]

private lemma optimal_potential {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (G : Digraph V E) (b : V → ℝ) (u : E → EReal) (c x : E → ℝ)
    (hu : ∀ e, 0 ≤ u e) (hx : G.IsOptimalFlow b u c x) : ∃ y, G.SatisfiesOptimalityConditions u c x y := by
  classical
  let K := {e : E // u e ≠ ⊤}; let I := (V ⊕ V) ⊕ (E ⊕ K)
  let A : I → E → ℝ := Sum.elim (Sum.elim (incidence G) (fun v => -(incidence G v))) (Sum.elim (fun e => -Pi.single e 1) (fun k => Pi.single k.val 1))
  let d : I → ℝ := Sum.elim (Sum.elim b (-b)) (Sum.elim (fun _ => 0) (fun k => (u k.val).toReal))
  have cast (k : K) : ((u k.val).toReal : EReal) = u k.val := EReal.coe_toReal k.property ((EReal.bot_lt_zero.trans_le (hu k.val)).ne')
  have feas (z) : (∀ i, A i ⬝ᵥ z ≤ d i) ↔ G.IsFeasibleFlow b u z := by
    constructor
    · intro h; refine ⟨fun v => le_antisymm ?_ ?_,fun e => ⟨?_,?_⟩⟩
      · simpa [A,d,inc_dot] using h (.inl (.inl v))
      · simpa [A,d,neg_dotProduct,inc_dot] using h (.inl (.inr v))
      · simpa [A,d,neg_dotProduct] using h (.inr (.inl e))
      · by_cases ht : u e = ⊤
        · simp [ht]
        · rw [← cast ⟨e,ht⟩,EReal.coe_le_coe_iff]; simpa [A,d] using h (.inr (.inr ⟨e,ht⟩))
    · intro h i; rcases i with (v|v)|(e|k)
      · simpa [A,d,inc_dot,h.1]
      · simp [A,d,neg_dotProduct,inc_dot,h.1]
      · simpa [A,d,neg_dotProduct] using (h.2 e).1
      · simpa [A,d] using EReal.coe_le_coe_iff.mp ((h.2 k.val).2.trans_eq (cast k).symm)
  obtain ⟨l,hn,coef,comp⟩ := tight_multipliers A d (-c) x ((feas x).mpr hx.1) (fun z hz => by simpa [neg_dotProduct,dotProduct] using hx.2 z ((feas z).mp hz))
  let a (v : V) := l (.inl (.inl v)); let h (v : V) := l (.inl (.inr v)); let low (e : E) := l (.inr (.inl e)); let high (k : K) := l (.inr (.inr k))
  let y (v : V) := h v-a v
  have coef' (e : E) : G.reducedCost c y e = low e - (if ht : u e ≠ ⊤ then high ⟨e,ht⟩ else 0) := by
    have t := coef e
    change (∑ i : (V ⊕ V) ⊕ (E ⊕ K), l i * A i e) = -c e at t
    rw [Fintype.sum_sum_type] at t
    simp only [Fintype.sum_sum_type,A,Sum.elim_inl,Sum.elim_inr,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib] at t
    change (∑ v, a v*incidence G v e) + -(∑ v, h v*incidence G v e) + (-(∑ j, low j*((Pi.single j (1:ℝ) : E → ℝ) e)) + ∑ k : K, high k*((Pi.single k.val (1:ℝ) : E → ℝ) e)) = -c e at t
    rw [sum_inc,sum_inc] at t
    have one : ∑ j, low j*((Pi.single j (1:ℝ) : E → ℝ) e) = low e := by simp [Pi.single_apply,mul_ite]
    have two : ∑ k : K, high k*((Pi.single k.val (1:ℝ) : E → ℝ) e) = (if ht : u e ≠ ⊤ then high ⟨e,ht⟩ else 0) := by
      by_cases ht : u e ≠ ⊤
      · rw [dif_pos ht,Finset.sum_eq_single (⟨e,ht⟩ : K)]
        · simp
        · intro k _ hk; have ne : e ≠ k.val := fun he => hk (Subtype.ext he.symm); simp [Pi.single_apply,ne]
        · simp
      · rw [dif_neg ht]; apply Finset.sum_eq_zero; intro k _; have ne : e ≠ k.val := fun eq => ht (eq ▸ k.property); simp [Pi.single_apply,ne]
    rw [one,two] at t; unfold Digraph.reducedCost y; linarith
  refine ⟨y,fun e => ⟨?_,?_⟩⟩
  · intro neg; by_cases ht : u e ≠ ⊤
    · refine ⟨ht,?_⟩; have t := coef' e; rw [dif_pos ht] at t
      have pos : high ⟨e,ht⟩ ≠ 0 := by have := hn (.inr (.inl e)); change 0 ≤ low e at this; linarith
      have z := comp (.inr (.inr ⟨e,ht⟩)); change high ⟨e,ht⟩ * ((u e).toReal - Pi.single e (1:ℝ) ⬝ᵥ x) = 0 at z
      have hval := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left pos); rw [← cast ⟨e,ht⟩]; congr 1; simpa using hval.symm
    · have t := coef' e; rw [dif_neg ht,sub_zero] at t; rw [t] at neg; exact (not_lt_of_ge (hn (.inr (.inl e))) neg).elim
  · intro pos; have t := coef' e
    have nn : 0 ≤ (if ht : u e ≠ ⊤ then high ⟨e,ht⟩ else 0) := by split <;> first | exact hn _ | rfl
    have nz : low e ≠ 0 := by linarith
    have z := comp (.inr (.inl e)); change low e * (0 - (-Pi.single e (1:ℝ)) ⬝ᵥ x) = 0 at z
    simpa [neg_dotProduct] using (mul_eq_zero.mp z).resolve_left nz
private noncomputable def edgeGap {V E : Type*} (G : Digraph V E) (u : E → EReal) (c x : E → ℝ) (y : V → ℝ) (z : {e : E // u e ≠ ⊤} → ℝ) (e : E) : ℝ := by
  classical
  exact G.reducedCost c y e * x e + if h : u e ≠ ⊤ then (u e).toReal*z ⟨e,h⟩ else 0

private lemma gap_sum {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (G : Digraph V E) (b : V → ℝ) (u : E → EReal) (c x : E → ℝ) (y : V → ℝ) (z : {e : E // u e ≠ ⊤} → ℝ) (hx : G.IsFeasibleFlow b u x) :
    ∑ e, edgeGap G u c x y z e = (∑ e, c e*x e) - G.dualObjective b u y z := by
  classical
  have bal : ∑ v, b v*y v = ∑ e, (y (G.head e)-y (G.tail e))*x e := by
    calc _ = ∑ v, (incidence G v ⬝ᵥ x)*y v := by simp only [inc_dot,hx.1]
         _ = ∑ e, (∑ v, y v * incidence G v e)*x e := by simp only [dotProduct,Finset.sum_mul]; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro e _; apply Finset.sum_congr rfl; intro v _; ring
         _ = _ := by simp only [sum_inc]
  have extSum : (∑ e, if h : u e ≠ ⊤ then (u e).toReal*z ⟨e,h⟩ else 0) = ∑ k : {e // u e ≠ ⊤}, (u k.val).toReal*z k := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun e => u e ≠ ⊤)]
    have t : (∑ k : {e // ¬ u e ≠ ⊤}, if h : u k.val ≠ ⊤ then (u k.val).toReal*z ⟨k.val,h⟩ else 0) = 0 := Finset.sum_eq_zero fun k _ => dif_neg k.property
    rw [t,add_zero]; apply Finset.sum_congr rfl; intro k _; rw [dif_pos k.property]
  rw [Digraph.dualObjective,bal]; simp only [edgeGap,Finset.sum_add_distrib,extSum]
  have eq : (∑ e, G.reducedCost c y e*x e) = (∑ e, c e*x e) - ∑ e, (y (G.head e)-y (G.tail e))*x e := by rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro e _; unfold Digraph.reducedCost; ring
  rw [eq]; ring

private lemma gap_facts {V E : Type*} [Fintype E] [DecidableEq V] (G : Digraph V E) (b : V → ℝ) (u : E → EReal) (c x : E → ℝ) (y : V → ℝ) (z : {e : E // u e ≠ ⊤} → ℝ) (hu : ∀ e, 0 ≤ u e) (hx : G.IsFeasibleFlow b u x) (hz : G.IsDualFeasible u c y z) (e : E) :
    0 ≤ edgeGap G u c x y z e ∧ (edgeGap G u c x y z e = 0 → (G.reducedCost c y e < 0 → u e ≠ ⊤ ∧ (x e : EReal) = u e) ∧ (0 < G.reducedCost c y e → x e = 0)) := by
  classical
  have xn := (hx.2 e).1
  by_cases he : u e ≠ ⊤
  · let k : {e // u e ≠ ⊤} := ⟨e,he⟩
    have cast : ((u e).toReal : EReal) = u e := EReal.coe_toReal he (EReal.bot_lt_zero.trans_le (hu e)).ne'
    have cap := EReal.coe_le_coe_iff.mp ((hx.2 e).2.trans_eq cast.symm)
    obtain ⟨zn,hd⟩ := hz.1 k; change -y _ + y _ - z k ≤ c e at hd
    have rn : 0 ≤ G.reducedCost c y e + z k := by unfold Digraph.reducedCost; linarith
    have term1 := mul_nonneg rn xn; have term2 := mul_nonneg zn (sub_nonneg.mpr cap)
    have eq : edgeGap G u c x y z e = (G.reducedCost c y e + z k)*x e + z k*((u e).toReal-x e) := by simp [edgeGap,he,k]; ring
    rw [eq]; refine ⟨add_nonneg term1 term2,fun zero => ⟨fun neg => ⟨he,?_⟩,fun pos => ?_⟩⟩
    · have nz : z k ≠ 0 := by linarith
      have t : z k*((u e).toReal-x e) = 0 := by linarith
      rw [← cast]; exact congrArg Real.toEReal (sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_left nz)).symm
    · have nz : G.reducedCost c y e + z k ≠ 0 := by linarith
      have t : (G.reducedCost c y e + z k)*x e = 0 := by linarith
      exact (mul_eq_zero.mp t).resolve_left nz
  · have ht := not_ne_iff.mp he; have hd := hz.2 e ht
    have rn : 0 ≤ G.reducedCost c y e := by unfold Digraph.reducedCost; linarith
    simp only [edgeGap,dif_neg he,add_zero]; exact ⟨mul_nonneg rn xn,fun zero => ⟨fun neg => (rn.not_gt neg).elim,fun pos => (mul_eq_zero.mp zero).resolve_left pos.ne'⟩⟩

private lemma optimal_from_conditions {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (G : Digraph V E) (b : V → ℝ) (u : E → EReal) (c x : E → ℝ) (y : V → ℝ) (hu : ∀ e, 0 ≤ u e) (hx : G.IsFeasibleFlow b u x) (cond : G.SatisfiesOptimalityConditions u c x y) :
    let z (k : {e // u e ≠ ⊤}) := max 0 (-G.reducedCost c y k.val)
    G.IsOptimalFlow b u c x ∧ G.IsOptimalDual b u c y z ∧ G.dualObjective b u y z = ∑ e, c e*x e := by
  classical
  intro z
  have dual : G.IsDualFeasible u c y z := by
    constructor
    · intro k; refine ⟨le_max_left _ _,?_⟩; have h := le_max_right 0 (-G.reducedCost c y k.val); change -y _ + y _ - max _ _ ≤ _; unfold Digraph.reducedCost at h ⊢; linarith
    · intro e he; have h : 0 ≤ G.reducedCost c y e := le_of_not_gt fun hn => ((cond e).1 hn).1 he; unfold Digraph.reducedCost at h; linarith
  have eq : G.dualObjective b u y z = ∑ e, c e*x e := by
    have t := gap_sum G b u c x y z hx
    have zero (e) : edgeGap G u c x y z e = 0 := by
      rcases lt_trichotomy (G.reducedCost c y e) 0 with hn|he|hp
      · obtain ⟨ht,hx'⟩ := (cond e).1 hn; have cap : (u e).toReal = x e := by rw [← hx',EReal.toReal_coe]
        simp [edgeGap,ht,z,max_eq_right (neg_nonneg.mpr hn.le),cap]; ring
      · simp [edgeGap,z,he]
      · simp [edgeGap,z,(cond e).2 hp,max_eq_left (neg_nonpos.mpr hp.le)]
    simp only [zero,Finset.sum_const_zero] at t; linarith
  have weak (x' y' z') (hx' : G.IsFeasibleFlow b u x') (hz' : G.IsDualFeasible u c y' z') : G.dualObjective b u y' z' ≤ ∑ e, c e*x' e := by
    have h := Finset.sum_nonneg (s := Finset.univ) (fun e _ => (gap_facts G b u c x' y' z' hu hx' hz' e).1); rw [gap_sum G b u c x' y' z' hx'] at h; linarith
  exact ⟨⟨hx,fun x' hx' => eq ▸ weak x' y z hx' dual⟩,⟨dual,fun y' z' h => eq ▸ weak x y' z' hx h⟩,eq⟩

theorem solution {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (G : Digraph V E) (b : V → ℝ) (u : E → EReal) (c : E → ℝ)
    (hb : ∑ v, b v = 0) (hu : ∀ e, 0 ≤ u e)
    (hopt : ∃ x, G.IsOptimalFlow b u c x) (hc : ∀ e, ∃ k : ℤ, c e = k) :
    (∀ x : E → ℝ, G.IsOptimalFlow b u c x →
      ∃ y : V → ℝ, (∀ v, ∃ k : ℤ, y v = k) ∧ G.SatisfiesOptimalityConditions u c x y) ∧
    ∃ (y : V → ℝ) (z : {e : E // u e ≠ ⊤} → ℝ), G.IsOptimalDual b u c y z ∧
      (∀ v, ∃ k : ℤ, y v = k) ∧ ∀ e, ∃ k : ℤ, z e = k := by
  classical
  have rounded (x : E → ℝ) (hx : G.IsOptimalFlow b u c x) : ∃ y : V → ℝ, (∀ v, ∃ k : ℤ, y v = k) ∧ G.SatisfiesOptimalityConditions u c x y := by
    obtain ⟨w,hw⟩ := optimal_potential G b u c x hu hx
    let y (v : V) : ℝ := ⌊w v⌋
    refine ⟨y,fun v => ⟨_,rfl⟩,fun e => ?_⟩
    obtain ⟨k,hk⟩ := hc e
    constructor
    · intro neg; apply (hw e).1; by_contra! hh
      have h : w (G.head e) ≤ w (G.tail e) + k := by unfold Digraph.reducedCost at hh; rw [hk] at hh; linarith
      have hf := Int.floor_le_floor h; rw [Int.floor_add_intCast] at hf
      have hreal : y (G.head e) ≤ y (G.tail e) + k := by dsimp [y]; exact_mod_cast hf
      unfold Digraph.reducedCost at neg; rw [hk] at neg; linarith
    · intro pos; apply (hw e).2; by_contra! hh
      have h : w (G.tail e) + k ≤ w (G.head e) := by unfold Digraph.reducedCost at hh; rw [hk] at hh; linarith
      have hf := Int.floor_le_floor h; rw [Int.floor_add_intCast] at hf
      have hreal : y (G.tail e) + k ≤ y (G.head e) := by dsimp [y]; exact_mod_cast hf
      unfold Digraph.reducedCost at pos; rw [hk] at pos; linarith
  refine ⟨rounded,?_⟩; obtain ⟨x,hx⟩ := hopt; obtain ⟨y,iy,cond⟩ := rounded x hx
  refine ⟨y,fun k => max 0 (-G.reducedCost c y k.val),(optimal_from_conditions G b u c x y hu hx.1 cond).2.1,iy,?_⟩
  intro e; obtain ⟨k,hk⟩ := hc e.val; obtain ⟨a,ha⟩ := iy (G.tail e.val); obtain ⟨d,hd⟩ := iy (G.head e.val)
  refine ⟨max 0 (-(k+a-d)),?_⟩; simp [Digraph.reducedCost,hk,ha,hd]
