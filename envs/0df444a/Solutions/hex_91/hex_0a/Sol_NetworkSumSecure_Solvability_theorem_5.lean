-- Prove2me | solution 1 for NetworkSumSecure.Solvability.theorem_5
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T22:50:29.904124+00:00
-- url     : https://prove2.me/submissions/2cf545c4-632c-45fd-aa11-14f310d3747c

import Mathlib
import Definitions.hex_bc.hex_74.Def_NetworkSumSecure_Solvability_algebra

section
open Classical

namespace NetworkSumSecure.Solvability
namespace Dev.Lin

variable {V E U F : Type} [Field F] [Fintype E] {N : Network V E U} {z : U → ℕ}

theorem ls_add (C : LocalCode N F z) (m m' : U → F) (k k' : Keys F z) (s s' : E → F) (e : E) :
    localSymbol C (m + m') (k + k') (s + s') e
      = localSymbol C m k s e + localSymbol C m' k' s' e := by
  unfold localSymbol
  split_ifs
  · simp [add_mul, mul_add, Finset.sum_add_distrib]; ring
  · simp [mul_add, Finset.sum_add_distrib]

theorem ls_smul (C : LocalCode N F z) (c : F) (m : U → F) (k : Keys F z) (s : E → F) (e : E) :
    localSymbol C (c • m) (c • k) (c • s) e = c * localSymbol C m k s e := by
  unfold localSymbol
  split_ifs
  · simp [mul_add, Finset.mul_sum]
    simp only [mul_assoc]
  · simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring


noncomputable def stepF (C : LocalCode N F z) (m : U → F) (k : Keys F z) (s : E → F) (e : E) : E → F :=
  Function.update s e (localSymbol C m k s e)

theorem fold_add (C : LocalCode N F z) (m m' : U → F) (k k' : Keys F z) (l : List E) :
    ∀ s s' : E → F, l.foldl (stepF C (m + m') (k + k')) (s + s')
      = l.foldl (stepF C m k) s + l.foldl (stepF C m' k') s' := by
  induction l with
  | nil => intro s s'; rfl
  | cons e l ih =>
    intro s s'
    simp only [List.foldl_cons]
    rw [← ih]
    congr 1
    funext d
    by_cases h : d = e
    · subst h; simp [stepF, ls_add]
    · simp [stepF, h]

theorem fold_smul (C : LocalCode N F z) (c : F) (m : U → F) (k : Keys F z) (l : List E) :
    ∀ s : E → F, l.foldl (stepF C (c • m) (c • k)) (c • s)
      = c • l.foldl (stepF C m k) s := by
  induction l with
  | nil => intro s; rfl
  | cons e l ih =>
    intro s
    simp only [List.foldl_cons]
    rw [← ih]
    congr 1
    funext d
    by_cases h : d = e
    · subst h; simp [stepF, ls_smul]
    · simp [stepF, h]


theorem execute_eq (C : LocalCode N F z) (m : U → F) (k : Keys F z) :
    execute C m k = (List.ofFn C.order.edge).foldl (stepF C m k) (fun _ => 0) := by
  unfold execute stepF; rfl

noncomputable def Psi (C : LocalCode N F z) : ((U → F) × Keys F z) →ₗ[F] (E → F) where
  toFun x := execute C x.1 x.2
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, execute_eq]
    have := fold_add C x.1 y.1 x.2 y.2 (List.ofFn C.order.edge) (fun _ => 0) (fun _ => 0)
    have h00 : ((fun _ => 0 : E → F) + fun _ => 0) = fun _ => 0 := by funext; simp
    rw [h00] at this; exact this
  map_smul' c x := by
    simp only [Prod.smul_fst, Prod.smul_snd, execute_eq, RingHom.id_apply]
    have := fold_smul C c x.1 x.2 (List.ofFn C.order.edge) (fun _ => 0)
    have h00 : c • (fun _ => 0 : E → F) = fun _ => 0 := by funext; simp
    rw [h00] at this; exact this

theorem exec_expand [Fintype U] (C : LocalCode N F z) (m : U → F) (k : Keys F z) (e : E) :
    execute C m k e = ∑ i, m i * globalColumn C e ⟨i, none⟩
      + ∑ i, ∑ j, k i j * globalColumn C e ⟨i, some j⟩ := by
  classical
  let eM : U → (U → F) := fun i i' => if i = i' then 1 else 0
  let kb : (i : U) → Fin (z i) → Keys F z := fun i j i' j' =>
    if (⟨i, some j⟩ : Coord z) = ⟨i', some j'⟩ then 1 else 0
  have hm : m = ∑ i, m i • eM i := pi_eq_sum_univ m
  have hk : k = ∑ i, ∑ j, k i j • kb i j := by
    funext i' j'
    simp only [Finset.sum_apply, Pi.smul_apply, kb, smul_eq_mul]
    rw [Finset.sum_eq_single i']
    · rw [Finset.sum_eq_single j']
      · simp
      · intro j _ hj; simp [hj]
      · simp
    · intro i _ hi; simp [hi]
    · simp
  have hx : (m, k) = ∑ i, m i • (eM i, (0 : Keys F z)) + ∑ i, ∑ j, k i j • ((0 : U → F), kb i j) := by
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum, ← hm]
    · simp [Prod.snd_sum, ← hk]
  have hgM : ∀ i, Psi C (eM i, 0) = fun e => globalColumn C e ⟨i, none⟩ := by
    intro i; funext e
    show execute C (eM i) 0 e = _
    unfold globalColumn
    congr 2
    · funext i'; by_cases h : i = i' <;> [(subst h; simp [eM]); simp [eM, h]]
    · funext i' j; by_cases h : i = i' <;> [(subst h; simp); simp [h]]
  have hgK : ∀ i j, Psi C (0, kb i j) = fun e => globalColumn C e ⟨i, some j⟩ := by
    intro i j; funext e
    show execute C 0 (kb i j) e = _
    unfold globalColumn
    congr 2
    · funext i'; by_cases h : i = i' <;> [(subst h; simp); simp [h]]
  show Psi C (m, k) e = _
  rw [hx]
  simp only [map_add, map_sum, map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, hgM, hgK,
    smul_eq_mul]


theorem decoded_expand [Fintype U] (C : LocalCode N F z) (φ : Decoder N F) (m : U → F) (k : Keys F z) :
    decoded C φ m k =
      ∑ i, m i * (∑ e : {e : E // N.graph.head e = N.server}, φ e * globalColumn C e.val ⟨i, none⟩)
      + ∑ i, ∑ j, k i j *
        (∑ e : {e : E // N.graph.head e = N.server}, φ e * globalColumn C e.val ⟨i, some j⟩) := by
  classical
  unfold decoded
  simp only [exec_expand, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun e _ => by ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun e _ => by ring

theorem correct_iff [Fintype U] (C : LocalCode N F z) (φ : Decoder N F) :
    Correct C φ ↔ (fun c : Coord z => ∑ e : {e : E // N.graph.head e = N.server},
        φ e * globalColumn C e.val c) = target z := by
  classical
  constructor
  · intro h
    funext ⟨i, c⟩
    cases c with
    | none =>
      have := h (fun i' => if i = i' then 1 else 0) (fun _ _ => 0)
      rw [decoded_expand] at this
      simpa [target] using this
    | some j =>
      have := h (fun _ => 0) (fun i' j' => if (⟨i, j⟩ : Σ i, Fin (z i)) = ⟨i', j'⟩ then 1 else 0)
      rw [decoded_expand] at this
      set X : (i : U) → Fin (z i) → F := fun i j =>
        ∑ e : {e : E // N.graph.head e = N.server}, φ e * globalColumn C e.val ⟨i, some j⟩ with hX
      have key : ∑ i', ∑ j', (if (⟨i, j⟩ : Σ i, Fin (z i)) = ⟨i', j'⟩ then (1:F) else 0) * X i' j'
          = X i j := by
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · simp
          · intro j' _ hj'; simp [hj'.symm]
          · simp
        · intro i' _ hi'; simp [hi'.symm]
        · simp
      simp only [zero_mul, Finset.sum_const_zero, zero_add] at this
      rw [key] at this
      simpa [target] using this
  · intro hv m k
    rw [decoded_expand]
    have h1 : ∀ i, ∑ e : {e : E // N.graph.head e = N.server}, φ e * globalColumn C e.val ⟨i, none⟩ = 1 := by
      intro i; simpa [target] using congrFun hv ⟨i, none⟩
    have h2 : ∀ i j, ∑ e : {e : E // N.graph.head e = N.server}, φ e * globalColumn C e.val ⟨i, some j⟩ = 0 := by
      intro i j; simpa [target] using congrFun hv ⟨i, some j⟩
    simp [h1, h2]


noncomputable def srvEquiv (N : Network V E U) :
    {e : E // N.graph.head e = N.server} ≃ ↥(incoming N N.server) :=
  Equiv.subtypeEquivRight (fun e => by simp [incoming])

theorem exists_correct_iff [Fintype U] (C : LocalCode N F z) :
    (∃ φ : Decoder N F, Correct C φ) ↔
      target (F := F) z ∈ columnSpan (globalColumn C) (incoming N N.server) := by
  classical
  unfold columnSpan
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨fun e => φ ((srvEquiv N).symm e), ?_⟩
    rw [correct_iff] at hφ
    rw [← hφ]; funext c
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact (Equiv.sum_comp (srvEquiv N).symm (fun e => φ e * globalColumn C e.val c)).symm ▸ rfl
  · rintro ⟨c, hc⟩
    refine ⟨fun e => c (srvEquiv N e), ?_⟩
    rw [correct_iff, ← hc]; funext d
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Fintype.sum_equiv (srvEquiv N) _ _ (fun e => rfl)


theorem exists_null [Fintype U] (C : LocalCode N F z) (W : Finset E)
    (htarget : target (F := F) z ∉ columnSpan (globalColumn C) W) :
    ∃ (m0 : U → F) (κ0 : Keys F z), ∑ i, m0 i = 1 ∧ ∀ e ∈ W, execute C m0 κ0 e = 0 := by
  classical
  obtain ⟨f, hf0, hle⟩ := Submodule.exists_le_ker_of_notMem htarget
  have hker : ∀ e ∈ W, f (globalColumn C e) = 0 := fun e he =>
    hle (Submodule.subset_span ⟨⟨e, he⟩, rfl⟩)
  set w : Coord z → F := fun c => f (Pi.single c 1) with hw
  have hrep : ∀ v : Coord z → F, f v = ∑ c, w c * v c := by
    intro v
    conv_lhs => rw [pi_eq_sum_univ' v]
    simp only [map_sum, map_smul, smul_eq_mul, hw]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_comm]
  have hs : ∑ i, w ⟨i, none⟩ ≠ 0 := by
    intro h0
    apply hf0
    rw [hrep, Fintype.sum_sigma]
    simpa [target, Fintype.sum_option] using h0
  set s := ∑ i, w ⟨i, none⟩ with hsdef
  refine ⟨fun i => w ⟨i, none⟩ / s, fun i j => w ⟨i, some j⟩ / s, ?_, ?_⟩
  · simp only [← Finset.sum_div]; exact div_self hs
  · intro e he
    have h := hker e he
    rw [hrep, Fintype.sum_sigma] at h
    simp only [Fintype.sum_option] at h
    rw [exec_expand]
    have : ∑ x, w ⟨x, none⟩ / s * globalColumn C e ⟨x, none⟩
        + ∑ i, ∑ j, w ⟨i, some j⟩ / s * globalColumn C e ⟨i, some j⟩
        = (∑ x, (w ⟨x, none⟩ * globalColumn C e ⟨x, none⟩
            + ∑ i, w ⟨x, some i⟩ * globalColumn C e ⟨x, some i⟩)) / s := by
      rw [Finset.sum_add_distrib, add_div, Finset.sum_div, Finset.sum_div]
      congr 1
      · simp [div_mul_eq_mul_div]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_div]; simp [div_mul_eq_mul_div]
    rw [this, h]; simp


theorem exec_shift (C : LocalCode N F z) (m m0 : U → F) (k κ0 : Keys F z) (t : F) :
    execute C (m + t • m0) (k + t • κ0) = execute C m k + t • execute C m0 κ0 := by
  have := map_add (Psi C) (m, k) (t • (m0, κ0))
  rw [map_smul] at this
  exact this

theorem card_event_le [Fintype U] [Fintype F] (C : LocalCode N F z) (W : Finset E) (a b : F)
    (y : (e : W) → F) (m0 : U → F) (κ0 : Keys F z) (hm0 : ∑ i, m0 i = 1)
    (hnull : ∀ e ∈ W, execute C m0 κ0 e = 0) :
    (keyEvent C W a y).card ≤ (keyEvent C W b y).card := by
  classical
  refine Finset.card_le_card_of_injOn (fun k => k + (b - a) • κ0) ?_ ?_
  · intro k hk
    simp only [keyEvent, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hk ⊢
    obtain ⟨m, hm, hy⟩ := hk
    refine ⟨m + (b - a) • m0, ?_, ?_⟩
    · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hm0, hm]
    · intro e
      rw [exec_shift]
      simp [hy e, hnull e.val e.2]
  · intro k _ k' _ h
    simpa using h

theorem secure_of_notin [Fintype U] [Fintype F] (C : LocalCode N F z) (r : ℕ)
    (h : ∀ W : Finset E, W.card ≤ r → target (F := F) z ∉ columnSpan (globalColumn C) W) :
    SumSecure C r := by
  classical
  intro W hW y a b
  obtain ⟨m0, κ0, hm0, hnull⟩ := exists_null C W (h W hW)
  have e1 := card_event_le C W a b y m0 κ0 hm0 hnull
  have e2 := card_event_le C W b a y m0 κ0 hm0 hnull
  have : (keyEvent C W a y).card = (keyEvent C W b y).card := le_antisymm e1 e2
  unfold keyProbability
  rw [this]

theorem comb_expand [Fintype U] (C : LocalCode N F z) (W : Finset E) (c : W → F)
    (hc : ∑ e, c e • globalColumn C e.val = target (F := F) z) (m : U → F) (k : Keys F z) :
    ∑ e : W, c e * execute C m k e.val = ∑ i, m i := by
  classical
  have h1 : ∀ i, ∑ e : W, c e * globalColumn C e.val ⟨i, none⟩ = 1 := by
    intro i; simpa [target, Finset.sum_apply] using congrFun hc ⟨i, none⟩
  have h2 : ∀ i j, ∑ e : W, c e * globalColumn C e.val ⟨i, some j⟩ = 0 := by
    intro i j; simpa [target, Finset.sum_apply] using congrFun hc ⟨i, some j⟩
  simp only [exec_expand, mul_add, Finset.sum_add_distrib]
  have a1 : ∑ e : W, ∑ i, c e * (m i * globalColumn C e.val ⟨i, none⟩) = ∑ i, m i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := h1 i
    calc _ = m i * ∑ e : W, c e * globalColumn C e.val ⟨i, none⟩ := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ => by ring
      _ = m i := by rw [this, mul_one]
  have a2 : ∑ e : W, ∑ i, ∑ j, c e * (k i j * globalColumn C e.val ⟨i, some j⟩) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    calc _ = k i j * ∑ e : W, c e * globalColumn C e.val ⟨i, some j⟩ := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ => by ring
      _ = 0 := by rw [h2]; simp
  simp only [Finset.mul_sum] at a1 a2 ⊢
  rw [a1, a2]; simp


theorem notin_of_secure [Fintype U] [Fintype F] (C : LocalCode N F z) (r : ℕ)
    (hS : SumSecure C r) (W : Finset E) (hW : W.card ≤ r) :
    target (F := F) z ∉ columnSpan (globalColumn C) W := by
  classical
  intro hmem
  unfold columnSpan at hmem
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨c, hc⟩ := hmem
  have hy := hS W hW (fun _ => 0) 0 1
  have h0 : (0 : Keys F z) ∈ keyEvent C W 0 (fun _ => 0) := by
    simp only [keyEvent, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨0, by simp, fun e => ?_⟩
    simp [exec_expand]
  have h1 : keyEvent C W 1 (fun _ => 0) = ∅ := by
    ext k
    simp only [keyEvent, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false, not_exists, not_and]
    intro m hm hex
    have := comb_expand C W c hc m k
    simp only [hex, mul_zero, Finset.sum_const_zero] at this
    rw [hm] at this
    exact one_ne_zero this.symm
  unfold keyProbability at hy
  rw [h1] at hy
  have hpos : 0 < (keyEvent C W 0 (fun _ => 0)).card := Finset.card_pos.mpr ⟨_, h0⟩
  have hN : (0 : ℚ) < (Fintype.card (Keys F z) : ℚ) := by
    exact_mod_cast Fintype.card_pos
  have : ((keyEvent C W 0 (fun _ => 0)).card : ℚ) / (Fintype.card (Keys F z) : ℚ) = 0 := by
    simpa using hy
  have hpq : (0 : ℚ) < ((keyEvent C W 0 (fun _ => 0)).card : ℚ) := by exact_mod_cast hpos
  exact absurd this (ne_of_gt (div_pos hpq hN))


end Dev.Lin
end NetworkSumSecure.Solvability
end

section
namespace NetworkSumSecure.Solvability

theorem chk_theorem_5 {V E U F : Type} [Fintype V] [Fintype E] [Fintype U]
    [Field F] [Fintype F] (N : Network V E U) (r : ℕ)
    (z : U → ℕ) (C : LocalCode N F z) :
    ((∃ φ : Decoder N F, Correct C φ) ↔
      target (F := F) z ∈ columnSpan (globalColumn C) (incoming N N.server)) ∧
    (SumSecure C r ↔ ∀ W : Finset E, W.card ≤ r →
      target (F := F) z ∉ columnSpan (globalColumn C) W) :=
  ⟨Dev.Lin.exists_correct_iff C,
    ⟨fun hS W hW => Dev.Lin.notin_of_secure C r hS W hW, Dev.Lin.secure_of_notin C r⟩⟩

end NetworkSumSecure.Solvability
end

theorem solution : type_of% @NetworkSumSecure.Solvability.chk_theorem_5 := @NetworkSumSecure.Solvability.chk_theorem_5
