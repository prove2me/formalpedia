-- Prove2me | solution 1 for RecoveryStorage3SUM.Variant.support
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:18:41.763337+00:00
-- url     : https://prove2.me/submissions/84446188-6d24-4f78-bbed-d5a2420625d2

import Mathlib
import Definitions.hex_4b.hex_c9.Def_RecoveryStorage3SUM_VSpec

set_option autoImplicit false

namespace RS3_F1

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RecoveryStorage3SUM.FN
  RecoveryStorage3SUM.Sampler RecoveryStorage3SUM.Variant

lemma draw_lt' (u : unitInterval) (m : ℕ) : MatroidSensOracle.draw u m < max m 1 := by
  unfold MatroidSensOracle.draw; omega

def AllS {α : Type} (P : α → Prop) : Sampler α → Prop
  | .ret a => P a
  | .draw m k => ∀ v, v < max m 1 → AllS P (k v)

lemma AllS.run {α : Type} {P : α → Prop} {s : Sampler α} (h : AllS P s) (ω : Coins) (c : ℕ) :
    P (s.run ω c).1 := by
  induction s generalizing c with
  | ret a => exact h
  | draw m k ih => exact ih _ (h _ (draw_lt' _ _)) _

lemma AllS.bind {α β : Type} {P : α → Prop} {Q : β → Prop} {s : Sampler α} {f : α → Sampler β}
    (h : AllS P s) (hf : ∀ a, P a → AllS Q (f a)) : AllS Q (s.bind f) := by
  induction s with
  | ret a => exact hf a h
  | draw m k ih => intro v hv; exact ih v (h v hv)

lemma AllS.map {α β : Type} {P : α → Prop} {Q : β → Prop} {s : Sampler α} {f : α → β}
    (h : AllS P s) (hf : ∀ a, P a → Q (f a)) : AllS Q (s.map f) :=
  h.bind fun a ha => hf a ha

lemma AllS.mono {α : Type} {P Q : α → Prop} {s : Sampler α} (h : AllS P s) (hPQ : ∀ a, P a → Q a) :
    AllS Q s := by
  induction s with
  | ret a => exact hPQ a h
  | draw m k ih => intro v hv; exact ih v (h v hv)

lemma AllS.expect_congr {α : Type} {P : α → Prop} {s : Sampler α} (h : AllS P s) {g g' : α → ℝ}
    (hg : ∀ a, P a → g a = g' a) : s.expect g = s.expect g' := by
  induction s with
  | ret a => exact hg a h
  | draw m k ih =>
    simp only [Sampler.expect]
    split_ifs with hm
    · exact ih 0 (h 0 (by omega))
    · congr 1
      refine Finset.sum_congr rfl fun v hv => ih v (h v ?_)
      simp only [Finset.mem_range] at hv; omega

lemma expect_map' {α β : Type} (s : Sampler α) (f : α → β) (g : β → ℝ) :
    (s.map f).expect g = s.expect (fun a => g (f a)) :=
  Sampler.expect_bind _ _ _

lemma swapL_length (l : List ℤ) (i j : ℕ) : (swapL l i j).length = l.length := by
  simp [swapL]

lemma swapL_getElem (l : List ℤ) (i j : ℕ) (hi : i < l.length) (hj : j < l.length) (k : ℕ)
    (hk : k < (swapL l i j).length) :
    (swapL l i j)[k] = if k = j then l[i] else if k = i then l[j] else l[k]'(by
      rw [swapL_length] at hk; exact hk) := by
  simp only [swapL, List.getElem_set, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
  split_ifs <;> (try subst_vars) <;> simp_all

lemma swapL_perm (l : List ℤ) (i j : ℕ) (hi : i < l.length) (hj : j < l.length) :
    (swapL l i j).Perm l := by
  have key : swapL l i j = List.ofFn ((fun k : Fin l.length => l[(k : ℕ)]) ∘
      Equiv.swap (⟨i, hi⟩ : Fin l.length) ⟨j, hj⟩) := by
    apply List.ext_getElem
    · simp [swapL_length]
    · intro k hk1 hk2
      rw [swapL_getElem l i j hi hj k hk1, List.getElem_ofFn]
      simp only [Function.comp, Equiv.swap_apply_def, Fin.ext_iff]
      split_ifs <;> (try subst_vars) <;> simp_all
  rw [key]
  refine (Equiv.Perm.ofFn_comp_perm _ _).trans ?_
  rw [List.ofFn_getElem]

lemma swapL_take (l : List ℤ) (i j : ℕ) (hij : i ≤ j) (hj : j < l.length) :
    (swapL l i j).take i = l.take i := by
  apply List.ext_getElem
  · simp [swapL_length]
  · intro k hk1 hk2
    simp only [List.length_take] at hk1
    rw [List.getElem_take, List.getElem_take, swapL_getElem l i j (by omega) hj k
      (by rw [swapL_length]; omega), if_neg (by omega), if_neg (by omega)]

lemma fy_all (k : ℕ) : ∀ (l : List ℤ) (t : ℕ), t + k ≤ l.length →
    AllS (fun l' => l'.Perm l ∧ l'.take t = l.take t) (fySteps k l t) := by
  induction k with
  | zero => intro l t _; exact ⟨List.Perm.refl _, rfl⟩
  | succ k ih =>
    intro l t hk v hv
    have hv' : v < l.length - t := by omega
    have hsl := swapL_length l t (t + v)
    refine (ih (swapL l t (t + v)) (t + 1) (by omega)).mono ?_
    rintro l' ⟨h1, h2⟩
    refine ⟨h1.trans (swapL_perm l t (t + v) (by omega) (by omega)), ?_⟩
    have := congrArg (List.take t) h2
    rw [List.take_take, List.take_take, min_eq_left (by omega)] at this
    rw [this, swapL_take l t (t + v) (by omega) (by omega)]

lemma retry_all {β : Type} (s : Sampler β) (ok : β → Prop) (Q : β → Prop) (hs : AllS Q s) :
    ∀ m, AllS (fun o => ∀ x, o = some x → Q x ∧ ok x) (retry s ok m) := by
  classical
  intro m
  induction m with
  | zero => intro x hx; cases hx
  | succ m ih =>
    show AllS _ (Sampler.bind s _)
    refine hs.bind fun x hx => ?_
    split_ifs with h
    · intro y hy; cases hy; exact ⟨hx, h⟩
    · exact ih

lemma seqOpt_all {β : Type} (s : Sampler (Option β)) (Q : β → Prop)
    (hs : AllS (fun o => ∀ x, o = some x → Q x) s) :
    ∀ J, AllS (fun o => ∀ f, o = some f → ∀ j, Q (f j)) (seqOpt J s) := by
  intro J
  induction J with
  | zero => intro f _ j; exact j.elim0
  | succ J ih =>
    show AllS _ (Sampler.bind s _)
    refine hs.bind fun o ho => ?_
    rcases o with _ | x
    · intro f hf; cases hf
    · refine ih.map fun o' ho' f hf => ?_
      rcases o' with _ | g
      · cases hf
      · simp only [Option.map_some, Option.some.injEq] at hf
        subst hf
        intro j
        refine Fin.cases ?_ (fun i => ?_) j
        · simpa using ho x rfl
        · simpa using ho' g rfl i

lemma vecS_all {β : Type} (s : Sampler β) (Q : β → Prop) (hs : AllS Q s) :
    ∀ K, AllS (fun f => ∀ i, Q (f i)) (vecS K s) := by
  intro K
  induction K with
  | zero => intro i; exact i.elim0
  | succ K ih =>
    refine hs.bind fun x hx => ih.map fun f hf i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hx
    · simpa using hf j

lemma uniformVec_all (m : ℕ) (hm : 0 < m) :
    ∀ K, AllS (fun v : Fin K → ℕ => ∀ i, v i < m) (Sampler.uniformVec K m) := by
  intro K
  induction K with
  | zero => intro i; exact i.elim0
  | succ K ih =>
    intro v hv
    refine ih.map fun f hf i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]; omega
    · simpa using hf j

lemma blocksS_all {ι : Type} [DecidableEq ι] (len P : ι → ℕ) (hP : ∀ x, 0 < P x) :
    ∀ xs, AllS (fun dr : ι → ℕ → ℕ => ∀ x t, dr x t < P x) (blocksS len P xs) := by
  intro xs
  induction xs with
  | nil => intro x t; exact hP x
  | cons x xs ih =>
    refine (uniformVec_all (P x) (hP x) (len x)).bind fun v hv => ih.map fun dr hdr y t => ?_
    by_cases hy : y = x
    · subst hy
      rw [Function.update_self]
      split_ifs
      · exact hv _
      · exact hP _
    · rw [Function.update_of_ne hy]; exact hdr y t

lemma primeS_all (Rp : ℕ) (hRp : 2 ≤ Rp) : AllS (· ∈ primeSpaceP Rp) (primeS Rp) := by
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul Rp (by omega)
  have hp2 : p < 2 * Rp := by
    rcases lt_or_eq_of_le h2 with h | h
    · exact h
    · have := (Nat.Prime.even_iff hp).mp ⟨Rp, by omega⟩; omega
  have hmem : p ∈ primesIn Rp := by
    unfold primesIn
    rw [List.mem_filter, List.mem_range'_1]
    exact ⟨⟨by omega, by omega⟩, by simpa using hp⟩
  have hlen : 0 < (primesIn Rp).length := List.length_pos_of_mem hmem
  intro v hv
  have hv' : v < (primesIn Rp).length := by omega
  show (primesIn Rp).getD v 0 ∈ primeSpaceP Rp
  rw [List.getD_eq_getElem _ _ hv']
  have hall : ∀ q ∈ primesIn Rp, (Rp ≤ q ∧ q < Rp + Rp) ∧ decide (Nat.Prime q) = true := by
    intro q hq
    unfold primesIn at hq
    rwa [List.mem_filter, List.mem_range'_1] at hq
  have := hall _ (List.getElem_mem hv')
  simp only [primeSpaceP, Finset.mem_filter, Finset.mem_Ico]
  refine ⟨⟨this.1.1, by omega⟩, by simpa using this.2⟩

lemma count_bounds (n L r : ℕ) (hL : 0 < L) (hr : r < L) :
    n / L ≤ ((Finset.range n).filter (fun t => t % L = r)).card ∧
      ((Finset.range n).filter (fun t => t % L = r)).card ≤ (n + L - 1) / L := by
  have h := Nat.count_modEq_card n hL r
  rw [Nat.count_eq_card_filter_range] at h
  have hf : (Finset.range n).filter (fun t => t % L = r) =
      (Finset.range n).filter (fun x => x ≡ r [MOD L]) := by
    apply Finset.filter_congr
    intro x _
    unfold Nat.ModEq; rw [Nat.mod_eq_of_lt hr]
  rw [hf, h, Nat.mod_eq_of_lt hr]
  refine ⟨Nat.le_add_right _ _, ?_⟩
  split_ifs with hrn
  · rw [Nat.le_div_iff_mul_le hL]
    have := Nat.div_add_mod n L
    have e : (n / L + 1) * L = L * (n / L) + L := by ring
    rw [e]; omega
  · simp only [add_zero]
    exact Nat.div_le_div_right (by omega)

lemma balanced_of (L : ℕ) (hL : 0 < L) (as σ ρ : List ℤ) (has : as.Nodup) (hσ : σ.Perm as)
    (hρ : ρ.Perm ((List.range L).map fun i : ℕ => (i : ℤ))) :
    IsBalanced (fun a : as.toFinset => labelOf L hL σ ρ a.1) := by
  intro i
  have hρn : ρ.Nodup := hρ.nodup_iff.2 (List.nodup_range.map Nat.cast_injective)
  have hσn : σ.Nodup := hσ.nodup_iff.2 has
  have hρlen : ρ.length = L := by rw [hρ.length_eq]; simp
  have hσlen : σ.length = as.length := hσ.length_eq
  have hρmem : ∀ x ∈ ρ, ∃ j < L, x = (j : ℤ) := by
    intro x hx
    rw [hρ.mem_iff] at hx
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    exact ⟨j, hj, rfl⟩
  have hi : ((i : ℕ) : ℤ) ∈ ρ := hρ.mem_iff.2 (by simp)
  have hr : ρ.idxOf ((i : ℕ) : ℤ) < ρ.length := List.idxOf_lt_length_iff.2 hi
  have hρr : ρ[ρ.idxOf ((i : ℕ) : ℤ)] = ((i : ℕ) : ℤ) := List.getElem_idxOf hr
  set r := ρ.idxOf ((i : ℕ) : ℤ) with hr_def
  have hlab : ∀ t, ((ρ.getD (t % L) 0).toNat % L = (i : ℕ) ↔ t % L = r) := by
    intro t
    have ht : t % L < ρ.length := by rw [hρlen]; exact Nat.mod_lt _ hL
    rw [List.getD_eq_getElem _ _ ht]
    obtain ⟨j, hj, hjx⟩ := hρmem _ (List.getElem_mem ht)
    rw [hjx, Int.toNat_natCast, Nat.mod_eq_of_lt hj]
    constructor
    · intro hji
      have : ρ[t % L] = ρ[r] := by rw [hjx, hρr, hji]
      exact (hρn.getElem_inj_iff).1 this
    · intro htr
      have : ρ[t % L] = ρ[r] := by simp only [htr]
      rw [hjx, hρr] at this
      exact_mod_cast this
  have hpart : part (fun a : as.toFinset => labelOf L hL σ ρ a.1) i =
      as.toFinset.filter (fun a => σ.idxOf a % L = r) := by
    ext x
    simp only [part, labelOf, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and,
      Subtype.exists, exists_and_right, exists_eq_right, Fin.ext_iff]
    constructor
    · rintro ⟨hx, h⟩; exact ⟨hx, (hlab _).1 h⟩
    · rintro ⟨hx, h⟩; exact ⟨hx, (hlab _).2 h⟩
  have hcard : (as.toFinset.filter (fun a => σ.idxOf a % L = r)).card =
      ((Finset.range as.length).filter (fun t => t % L = r)).card := by
    apply Finset.card_nbij' (fun a => σ.idxOf a) (fun t => σ.getD t 0)
    · intro a ha
      simp only [Finset.coe_filter, List.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_range] at ha ⊢
      exact ⟨hσlen ▸ List.idxOf_lt_length_iff.2 (hσ.mem_iff.2 ha.1), ha.2⟩
    · intro t ht
      simp only [Finset.coe_filter, List.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_range] at ht ⊢
      have ht' : t < σ.length := by omega
      rw [List.getD_eq_getElem _ _ ht', hσn.idxOf_getElem]
      exact ⟨hσ.mem_iff.1 (List.getElem_mem ht'), ht.2⟩
    · intro a ha
      simp only [Finset.coe_filter, List.mem_toFinset, Set.mem_ofPred_eq] at ha
      have h := List.idxOf_lt_length_iff.2 (hσ.mem_iff.2 ha.1)
      simp only
      rw [List.getD_eq_getElem _ _ h, List.getElem_idxOf]
    · intro t ht
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range] at ht
      have ht' : t < σ.length := by omega
      simp only
      rw [List.getD_eq_getElem _ _ ht', hσn.idxOf_getElem]
  rw [hpart, hcard, List.toFinset_card_of_nodup has]
  exact count_bounds _ _ _ hL (hρlen ▸ hr)

lemma partS_all (as : List ℤ) (has : as.Nodup) (L : ℕ) (hL : 0 < L) :
    AllS (fun π => IsBalanced π) (partS as L hL) := by
  unfold partS
  refine (fy_all as.length as 0 (by omega)).bind fun σ hσ => ?_
  refine (fy_all L _ 0 (by simp)).map fun ρ hρ => ?_
  refine balanced_of L hL as σ ρ has hσ.1 (hρ.1.trans ?_)
  apply List.Perm.of_eq
  simp only [List.map_id']
  generalize List.range L = l
  induction l <;> simp_all

lemma attemptS_all (as : List ℤ) (has : as.Nodup) (Rp K L : ℕ) (hL : 0 < L) (hRp : 2 ≤ Rp) :
    AllS (· ∈ attemptSpaceP as.toFinset Rp K L) (attemptS as Rp K L hL) := by
  classical
  unfold attemptS
  refine (primeS_all Rp hRp).bind fun p hp => ?_
  refine (vecS_all _ _ (partS_all as has L hL) K).map fun πs hπs => ?_
  simp only [attemptSpaceP, Finset.mem_product, partitionsSpace, Fintype.mem_piFinset,
    balancedSpace, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨hp, hπs⟩

lemma sampleR_all (s : ℕ) (as : List ℤ) (has : as.Nodup) (hs : s ≤ as.length) :
    AllS (fun Rl => Rl.length = s ∧ Rl.Nodup ∧ ∀ x ∈ Rl, x ∈ as) (sampleR s as) := by
  unfold sampleR
  refine (fy_all s as 0 (by omega)).map fun l' hl' => ?_
  refine ⟨?_, (hl'.1.nodup_iff.2 has).sublist (List.take_sublist _ _),
    fun x hx => hl'.1.mem_iff.1 (List.mem_of_mem_take hx)⟩
  rw [List.length_take, hl'.1.length_eq]; omega

lemma Rp_ge (cfg : Cfg) (n : ℕ) (hn : 1 ≤ n) : 2 ≤ cfg.Rp n := by
  have h1 : 1 ≤ rootP n (3 * cfg.c + 2 * cfg.a) (2 * cfg.c) := by
    unfold rootP iroot
    exact Nat.le_findGreatest (Nat.one_le_pow _ _ hn) (by simpa using Nat.one_le_pow _ _ hn)
  have h2 : 2 ≤ lg n := by
    unfold lg
    have := Nat.log_pos (b := 2) (n := n + 2) (by norm_num) (by omega)
    omega
  have h3 : lg n ≤ lg n ^ 3 := Nat.le_self_pow (by norm_num) _
  unfold Cfg.Rp
  calc 2 ≤ lg n ^ 3 := by omega
    _ ≤ _ := Nat.le_mul_of_pos_left _ h1

lemma P_pos (N T D : ℕ) (f : ℕ → ℕ) : 0 < (params N T D f).P :=
  (Nat.find_spec (Nat.exists_infinite_primes N)).2.pos

end RS3_F1

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RecoveryStorage3SUM.FN
  RecoveryStorage3SUM.Sampler RecoveryStorage3SUM.Variant in
theorem solution (cfg : Cfg) (hc : 0 < cfg.c) (hac : 2 * cfg.a ≤ cfg.c) (as bs : List ℤ)
    (has : as.Nodup) (ω : Coins) :
    WFStored cfg as bs ((prepSampler cfg as bs).run ω 0).1 := by
  classical
  refine RS3_F1.AllS.run (P := WFStored cfg as bs) ?_ ω 0
  unfold prepSampler
  split_ifs with hn
  · exact hn
  · push Not at hn
    have hRp := RS3_F1.Rp_ge cfg as.length (by omega)
    refine (RS3_F1.sampleR_all _ as has (min_le_right _ _)).bind fun Rl hRl => ?_
    refine (RS3_F1.seqOpt_all _ _ (RS3_F1.retry_all _ _ _
      (RS3_F1.attemptS_all as has _ _ _ (cfg.L_pos as.length) hRp) _) _).bind fun o ho => ?_
    rcases o with _ | runs
    · trivial
    · refine (RS3_F1.blocksS_all _ _ (fun x => RS3_F1.P_pos _ _ _ _) _).map fun dr hdr => ?_
      refine ⟨hn, hRl.1, hRl.2.1, hRl.2.2, fun j => ?_, hdr⟩
      have := ho runs rfl j
      simp only [passingAttemptsP, Finset.mem_filter]
      exact this
