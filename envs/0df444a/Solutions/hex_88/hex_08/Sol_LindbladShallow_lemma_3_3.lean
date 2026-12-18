-- Prove2me | solution 1 for LindbladShallow.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:46:22.39946+00:00
-- url     : https://prove2.me/submissions/957bdcd5-87c5-4139-8d78-171de20ca10d

import Mathlib
import Definitions.hex_93.hex_ad.Def_LindbladShallow_activity

open LindbladShallow

namespace L33

open Finset

theorem add_pow_ge (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∀ m : ℕ, x ^ (m + 1) + (m + 1) * x ^ m * y ≤ (x + y) ^ (m + 1)
  | 0 => by simp
  | m + 1 => by
    have ih := add_pow_ge x y hx hy m
    have hxm : 0 ≤ x ^ m := pow_nonneg hx m
    have hxy : 0 ≤ x + y := by linarith
    calc x ^ (m + 1 + 1) + ((m + 1 : ℕ) + 1 : ℝ) * x ^ (m + 1) * y
        ≤ (x + y) * (x ^ (m + 1) + (m + 1) * x ^ m * y) := by
          push_cast
          have : 0 ≤ (m + 1 : ℝ) * x ^ m * y * y := by positivity
          have expand : (x + y) * (x ^ (m + 1) + (m + 1) * x ^ m * y) =
              x ^ (m + 1 + 1) + ((m : ℝ) + 1 + 1) * x ^ (m + 1) * y + (m + 1) * x ^ m * y * y := by
            ring
          linarith [expand, this]
      _ ≤ (x + y) * (x + y) ^ (m + 1) := mul_le_mul_of_nonneg_left ih hxy
      _ = (x + y) ^ (m + 1 + 1) := by ring

variable {β : Type*} [DecidableEq β]

/-- elementary symmetric bound `e_j(ω) ≤ (Σ ω)^j / j!` -/
theorem esymm_le (ω : β → ℝ) : ∀ (T : Finset β), (∀ v ∈ T, 0 ≤ ω v) → ∀ j : ℕ,
    ∑ L ∈ T.powersetCard j, ∏ v ∈ L, ω v ≤ (∑ v ∈ T, ω v) ^ j / (j.factorial : ℝ) := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _ j
    cases j with
    | zero => simp
    | succ j =>
      rw [Finset.powersetCard_eq_empty.mpr (by simp)]
      simp
  | insert a T haT ih =>
    intro hω j
    have hωT : ∀ v ∈ T, 0 ≤ ω v := fun v hv => hω v (Finset.mem_insert_of_mem hv)
    have hωa : 0 ≤ ω a := hω a (Finset.mem_insert_self a T)
    have hx : 0 ≤ ∑ v ∈ T, ω v := Finset.sum_nonneg hωT
    cases j with
    | zero => simp
    | succ j =>
      rw [Finset.powersetCard_succ_insert haT, Finset.sum_union]
      · rw [Finset.sum_image]
        · have h1 := ih hωT (j + 1)
          have h2 := ih hωT j
          have h3 : ∑ L ∈ T.powersetCard j, ∏ v ∈ insert a L, ω v =
              ω a * ∑ L ∈ T.powersetCard j, ∏ v ∈ L, ω v := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun L hL => ?_)
            have haL : a ∉ L := fun h => haT ((Finset.mem_powersetCard.mp hL).1 h)
            rw [Finset.prod_insert haL]
          rw [h3, Finset.sum_insert haT]
          set x := ∑ v ∈ T, ω v
          have hfac : ((j + 1).factorial : ℝ) = (j + 1) * (j.factorial : ℝ) := by
            push_cast [Nat.factorial_succ]; ring
          have hpos : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
          have key := add_pow_ge x (ω a) hx hωa j
          rw [hfac]
          rw [div_eq_mul_inv] at h1 h2 ⊢
          rw [hfac] at h1
          have e1 : ((j + 1 : ℝ) * j.factorial)⁻¹ = (j + 1 : ℝ)⁻¹ * (j.factorial : ℝ)⁻¹ := by
            rw [mul_inv]
          rw [e1] at h1 ⊢
          have hj : (0 : ℝ) < j + 1 := by positivity
          have hinv : 0 ≤ (j.factorial : ℝ)⁻¹ := inv_nonneg.mpr hpos.le
          calc (∑ L ∈ T.powersetCard (j + 1), ∏ v ∈ L, ω v) +
                ω a * ∑ L ∈ T.powersetCard j, ∏ v ∈ L, ω v
              ≤ x ^ (j + 1) * ((j + 1 : ℝ)⁻¹ * (j.factorial : ℝ)⁻¹) +
                ω a * (x ^ j * (j.factorial : ℝ)⁻¹) := by
                gcongr
            _ = (x ^ (j + 1) + (j + 1) * x ^ j * ω a) * ((j + 1 : ℝ)⁻¹ * (j.factorial : ℝ)⁻¹) := by
                field_simp
            _ ≤ (ω a + x) ^ (j + 1) * ((j + 1 : ℝ)⁻¹ * (j.factorial : ℝ)⁻¹) := by
                gcongr
                rw [add_comm (ω a) x]
                exact key
        · intro L hL L' hL' h
          have haL : a ∉ L := fun h' => haT ((Finset.mem_powersetCard.mp hL).1 h')
          have haL' : a ∉ L' := fun h' => haT ((Finset.mem_powersetCard.mp hL').1 h')
          rw [← Finset.erase_insert haL, ← Finset.erase_insert haL', h]
      · rw [Finset.disjoint_left]
        intro L hL hL'
        obtain ⟨L', hL'', rfl⟩ := Finset.mem_image.mp hL'
        have := (Finset.mem_powersetCard.mp hL).1 (Finset.mem_insert_self a L')
        exact haT this

variable {α : Type*} [DecidableEq α]

/-- the overlap neighbourhood of `K` inside `B` (it may contain `K` itself) -/
def nbr (B : Finset β) (X : β → Finset α) (K : Finset β) : Finset β :=
  K.biUnion fun u => B.filter fun v => (X u ∩ X v).Nonempty

/-- every nonempty part of `F` touches the rest of `K ∪ F` -/
def CutConn (X : β → Finset α) (K F : Finset β) : Prop :=
  ∀ S ⊆ F, S.Nonempty → ∃ s ∈ S, ∃ t ∈ K ∪ F, t ∉ S ∧ (X s ∩ X t).Nonempty

open Classical in
/-- admissible extensions of `K` of size `n` avoiding `U` -/
noncomputable def Adm (B : Finset β) (X : β → Finset α) (K U : Finset β) (n : ℕ) :
    Finset (Finset β) :=
  B.powerset.filter fun F => Disjoint F U ∧ F.card = n ∧ CutConn X K F

theorem sum_biUnion_le' {γ : Type*} [DecidableEq γ] (s : Finset γ) (t : γ → Finset β)
    (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert has]
    have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have h0 : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg (fun x _ => hf x)
    linarith

theorem nbr_weight (B : Finset β) (X : β → Finset α) (ω : β → ℝ) (d : ℝ)
    (hω : ∀ v ∈ B, 0 ≤ ω v)
    (hd : ∀ u ∈ B, ∑ c ∈ B.filter (fun c => (X c ∩ X u).Nonempty), ω c ≤ d)
    (K : Finset β) (hK : K ⊆ B) :
    ∑ v ∈ nbr B X K, ω v ≤ K.card * d := by
  classical
  have h1 : ∑ v ∈ nbr B X K, ω v = ∑ v ∈ nbr B X K, (if v ∈ B then ω v else 0) := by
    refine Finset.sum_congr rfl (fun v hv => ?_)
    have : v ∈ B := by
      unfold nbr at hv
      obtain ⟨u, _, hv'⟩ := Finset.mem_biUnion.mp hv
      exact (Finset.mem_filter.mp hv').1
    rw [if_pos this]
  rw [h1]
  refine (sum_biUnion_le' K _ _ (fun x => by split_ifs with h; exact hω x h; exact le_refl 0)).trans ?_
  calc ∑ u ∈ K, ∑ v ∈ B.filter (fun v => (X u ∩ X v).Nonempty), (if v ∈ B then ω v else 0)
      ≤ ∑ u ∈ K, d := by
        refine Finset.sum_le_sum (fun u hu => ?_)
        have e : ∑ v ∈ B.filter (fun v => (X u ∩ X v).Nonempty), (if v ∈ B then ω v else 0) =
            ∑ c ∈ B.filter (fun c => (X c ∩ X u).Nonempty), ω c := by
          have hfilt : B.filter (fun v => (X u ∩ X v).Nonempty) =
              B.filter (fun c => (X c ∩ X u).Nonempty) := by
            ext v; simp [Finset.inter_comm]
          rw [hfilt]
          refine Finset.sum_congr rfl (fun v hv => ?_)
          rw [if_pos (Finset.mem_filter.mp hv).1]
        rw [e]
        exact hd u (hK hu)
    _ = K.card * d := by rw [Finset.sum_const, nsmul_eq_mul]

theorem final_ineq (k : ℕ) (n : ℕ) (d : ℝ) (hd0 : 0 ≤ d) :
    ∑ j ∈ Finset.Icc 1 n, Real.exp ((j : ℝ) - 1) * (6 * d) ^ (n - j) * ((k : ℝ) * d) ^ j /
        (j.factorial : ℝ) ≤ Real.exp ((k : ℝ) - 1) * (6 * d) ^ n := by
  set x : ℝ := (k : ℝ) * Real.exp 1 / 6 with hx
  have hx0 : 0 ≤ x := by positivity
  have hterm : ∀ j ∈ Finset.Icc 1 n, Real.exp ((j : ℝ) - 1) * (6 * d) ^ (n - j) * ((k : ℝ) * d) ^ j /
      (j.factorial : ℝ) = Real.exp (-1) * (6 * d) ^ n * (x ^ j / (j.factorial : ℝ)) := by
    intro j hj
    have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
    have e1 : Real.exp ((j : ℝ) - 1) = Real.exp (-1) * Real.exp 1 ^ j := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
    have e2 : (6 * d) ^ n = (6 * d) ^ (n - j) * (6 * d) ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hjn]
    rw [e1, e2, hx, div_pow, mul_pow, mul_pow, mul_pow]
    have h6 : (6 : ℝ) ^ j ≠ 0 := by positivity
    field_simp
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hsum : ∑ j ∈ Finset.Icc 1 n, x ^ j / (j.factorial : ℝ) ≤ Real.exp x - 1 := by
    have h1 := Real.sum_le_exp_of_nonneg hx0 (n + 1)
    have h2 : ∑ i ∈ Finset.range (n + 1), x ^ i / (i.factorial : ℝ) =
        1 + ∑ j ∈ Finset.Icc 1 n, x ^ j / (j.factorial : ℝ) := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
      rfl
    linarith
  have hexp : Real.exp x - 1 ≤ Real.exp (k : ℝ) := by
    have : x ≤ (k : ℝ) := by
      rw [hx]
      have he : Real.exp 1 ≤ 6 := by
        have := Real.exp_one_lt_d9; linarith
      have hk : (0 : ℝ) ≤ k := by positivity
      nlinarith
    have := Real.exp_le_exp.mpr this
    linarith
  have hc : 0 ≤ Real.exp (-1) * (6 * d) ^ n := by positivity
  calc Real.exp (-1) * (6 * d) ^ n * ∑ j ∈ Finset.Icc 1 n, x ^ j / (j.factorial : ℝ)
      ≤ Real.exp (-1) * (6 * d) ^ n * Real.exp (k : ℝ) :=
        mul_le_mul_of_nonneg_left (hsum.trans hexp) hc
    _ = Real.exp ((k : ℝ) - 1) * (6 * d) ^ n := by
        rw [sub_eq_add_neg, Real.exp_add]; ring

theorem mem_nbr {B : Finset β} {X : β → Finset α} {K : Finset β} {s t : β} (hs : s ∈ B) (ht : t ∈ K)
    (hst : (X s ∩ X t).Nonempty) : s ∈ nbr B X K := by
  unfold nbr
  rw [Finset.mem_biUnion]
  refine ⟨t, ht, Finset.mem_filter.mpr ⟨hs, ?_⟩⟩
  rw [Finset.inter_comm]; exact hst

theorem nbr_subset (B : Finset β) (X : β → Finset α) (K : Finset β) : nbr B X K ⊆ B := by
  intro v hv
  unfold nbr at hv
  obtain ⟨u, _, hv'⟩ := Finset.mem_biUnion.mp hv
  exact (Finset.mem_filter.mp hv').1

theorem adm_bound (B : Finset β) (X : β → Finset α) (ω : β → ℝ) (d : ℝ)
    (hω : ∀ v ∈ B, 0 ≤ ω v) (hd0 : 0 ≤ d)
    (hd : ∀ u ∈ B, ∑ c ∈ B.filter (fun c => (X c ∩ X u).Nonempty), ω c ≤ d) :
    ∀ n : ℕ, ∀ K U : Finset β, K ⊆ B → K.Nonempty →
      ∑ F ∈ Adm B X K U n, ∏ v ∈ F, ω v ≤ Real.exp ((K.card : ℝ) - 1) * (6 * d) ^ n := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro K U hKB hKne
  have hprod_nonneg : ∀ F : Finset β, F ⊆ B → 0 ≤ ∏ v ∈ F, ω v :=
    fun F hF => Finset.prod_nonneg (fun v hv => hω v (hF hv))
  have hk1 : (1 : ℝ) ≤ K.card := by exact_mod_cast Finset.card_pos.mpr hKne
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- only the empty set
    have hsub : Adm B X K U 0 ⊆ {∅} := by
      intro F hF
      simp only [Adm, Finset.mem_filter, Finset.mem_powerset] at hF
      rw [Finset.mem_singleton]
      exact Finset.card_eq_zero.mp hF.2.2.1
    calc ∑ F ∈ Adm B X K U 0, ∏ v ∈ F, ω v ≤ ∑ F ∈ ({∅} : Finset (Finset β)), ∏ v ∈ F, ω v :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun F _ _ => by
            rw [Finset.mem_singleton.mp ‹F ∈ ({∅} : Finset (Finset β))›]; simp)
      _ = 1 := by simp
      _ ≤ Real.exp ((K.card : ℝ) - 1) * (6 * d) ^ 0 := by
          rw [pow_zero, mul_one]
          exact Real.one_le_exp (by linarith)
  · set N := nbr B X K with hN
    set Lset := ((N \ U).powerset.filter fun L => L.Nonempty ∧ L.card ≤ n) with hLset
    set Sig := Lset.sigma fun L => Adm B X L (U ∪ N) (n - L.card) with hSig
    let φ : Finset β → (Σ _ : Finset β, Finset β) := fun F => ⟨F ∩ N, F \ N⟩
    let ψ : (Σ _ : Finset β, Finset β) → ℝ := fun x => (∏ v ∈ x.1, ω v) * ∏ v ∈ x.2, ω v
    have hmaps : ∀ F ∈ Adm B X K U n, φ F ∈ Sig := by
      intro F hF
      simp only [Adm, Finset.mem_filter, Finset.mem_powerset] at hF
      obtain ⟨hFB, hFU, hFc, hFcut⟩ := hF
      simp only [hSig, Finset.mem_sigma, hLset, Finset.mem_filter, Finset.mem_powerset, φ]
      have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨s0, hs0, t0, ht0, ht0F, hst0⟩ := hFcut F (Finset.Subset.refl F) hFne
      have ht0K : t0 ∈ K := by
        rcases Finset.mem_union.mp ht0 with h | h
        · exact h
        · exact absurd h ht0F
      have hLne : (F ∩ N).Nonempty := ⟨s0, Finset.mem_inter.mpr ⟨hs0, mem_nbr (hFB hs0) ht0K hst0⟩⟩
      refine ⟨⟨?_, hLne, ?_⟩, ?_⟩
      · intro v hv
        rw [Finset.mem_inter] at hv
        rw [Finset.mem_sdiff]
        exact ⟨hv.2, fun hvU => Finset.disjoint_left.mp hFU hv.1 hvU⟩
      · rw [← hFc]; exact Finset.card_le_card Finset.inter_subset_left
      · simp only [Adm, Finset.mem_filter, Finset.mem_powerset]
        refine ⟨fun v hv => hFB (Finset.mem_sdiff.mp hv).1, ?_, ?_, ?_⟩
        · rw [Finset.disjoint_left]
          intro v hv hvUN
          rw [Finset.mem_sdiff] at hv
          rcases Finset.mem_union.mp hvUN with h | h
          · exact Finset.disjoint_left.mp hFU hv.1 h
          · exact hv.2 h
        · have := Finset.card_sdiff_add_card_inter F N
          omega
        · intro S hS hSne
          obtain ⟨s, hs, t, ht, htS, hst⟩ := hFcut S (hS.trans Finset.sdiff_subset) hSne
          refine ⟨s, hs, t, ?_, htS, hst⟩
          by_cases htK : t ∈ K
          · exfalso
            have hsN : s ∈ N := mem_nbr (hFB (Finset.mem_sdiff.mp (hS hs)).1) htK hst
            exact (Finset.mem_sdiff.mp (hS hs)).2 hsN
          · have htF : t ∈ F := by
              rcases Finset.mem_union.mp ht with h | h
              · exact absurd h htK
              · exact h
            rw [Finset.mem_union]
            by_cases htN : t ∈ N
            · exact Or.inl (Finset.mem_inter.mpr ⟨htF, htN⟩)
            · exact Or.inr (Finset.mem_sdiff.mpr ⟨htF, htN⟩)
    have hinj : Set.InjOn φ (Adm B X K U n : Set (Finset β)) := by
      intro F _ F' _ h
      simp only [φ, Sigma.mk.injEq, heq_eq_eq] at h
      rw [← Finset.sdiff_union_inter F N, ← Finset.sdiff_union_inter F' N, h.1, h.2]
    have hstep1 : ∑ F ∈ Adm B X K U n, ∏ v ∈ F, ω v ≤ ∑ x ∈ Sig, ψ x := by
      have e : ∀ F ∈ Adm B X K U n, ∏ v ∈ F, ω v = ψ (φ F) := by
        intro F _
        simp only [ψ, φ]
        rw [Finset.prod_inter_mul_prod_sdiff]
      rw [Finset.sum_congr rfl e, ← Finset.sum_image hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro x hx
        obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hx
        exact hmaps F hF
      · intro x hx _
        simp only [hSig, Finset.mem_sigma, hLset, Finset.mem_filter, Finset.mem_powerset, Adm] at hx
        refine mul_nonneg (hprod_nonneg _ ?_) (hprod_nonneg _ hx.2.1)
        exact hx.1.1.trans (Finset.sdiff_subset.trans (nbr_subset B X K))
    have hstep2 : ∑ x ∈ Sig, ψ x ≤ ∑ L ∈ Lset, (∏ v ∈ L, ω v) *
        (Real.exp ((L.card : ℝ) - 1) * (6 * d) ^ (n - L.card)) := by
      rw [hSig, Finset.sum_sigma]
      refine Finset.sum_le_sum (fun L hL => ?_)
      simp only [ψ]
      rw [← Finset.mul_sum]
      simp only [hLset, Finset.mem_filter, Finset.mem_powerset] at hL
      have hLB : L ⊆ B := hL.1.trans (Finset.sdiff_subset.trans (nbr_subset B X K))
      have hLpos : 0 < L.card := Finset.card_pos.mpr hL.2.1
      refine mul_le_mul_of_nonneg_left ?_ (hprod_nonneg L hLB)
      exact ih (n - L.card) (by omega) L (U ∪ N) hLB hL.2.1
    have hstep3 : ∑ L ∈ Lset, (∏ v ∈ L, ω v) * (Real.exp ((L.card : ℝ) - 1) * (6 * d) ^ (n - L.card)) =
        ∑ j ∈ Finset.Icc 1 n, Real.exp ((j : ℝ) - 1) * (6 * d) ^ (n - j) *
          ∑ L ∈ (N \ U).powersetCard j, ∏ v ∈ L, ω v := by
      have hL : Lset = (Finset.Icc 1 n).biUnion fun j => (N \ U).powersetCard j := by
        ext L
        simp only [hLset, Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_Icc,
          Finset.mem_powersetCard]
        constructor
        · rintro ⟨hLsub, hLne, hLn⟩
          exact ⟨L.card, ⟨Finset.card_pos.mpr hLne, hLn⟩, hLsub, rfl⟩
        · rintro ⟨j, ⟨hj1, hjn⟩, hLsub, rfl⟩
          exact ⟨hLsub, Finset.card_pos.mp hj1, hjn⟩
      rw [hL, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun L hL => ?_)
        rw [(Finset.mem_powersetCard.mp hL).2]
        ring
      · intro j _ j' _ hjj'
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro L hL hL'
        exact hjj' ((Finset.mem_powersetCard.mp hL).2.symm.trans (Finset.mem_powersetCard.mp hL').2)
    have hNw : ∑ v ∈ N \ U, ω v ≤ K.card * d := by
      refine le_trans ?_ (nbr_weight B X ω d hω hd K hKB)
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        (fun v hv _ => hω v (nbr_subset B X K hv))
    have hstep4 : ∑ j ∈ Finset.Icc 1 n, Real.exp ((j : ℝ) - 1) * (6 * d) ^ (n - j) *
          ∑ L ∈ (N \ U).powersetCard j, ∏ v ∈ L, ω v ≤
        ∑ j ∈ Finset.Icc 1 n, Real.exp ((j : ℝ) - 1) * (6 * d) ^ (n - j) * ((K.card : ℝ) * d) ^ j /
          (j.factorial : ℝ) := by
      refine Finset.sum_le_sum (fun j _ => ?_)
      have hc : 0 ≤ Real.exp ((j : ℝ) - 1) * (6 * d) ^ (n - j) := by positivity
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hc
      refine (esymm_le ω (N \ U) (fun v hv => hω v (nbr_subset B X K (Finset.mem_sdiff.mp hv).1)) j).trans ?_
      have hpos : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
      have h0 : 0 ≤ ∑ v ∈ N \ U, ω v :=
        Finset.sum_nonneg (fun v hv => hω v (nbr_subset B X K (Finset.mem_sdiff.mp hv).1))
      gcongr
    calc ∑ F ∈ Adm B X K U n, ∏ v ∈ F, ω v ≤ ∑ x ∈ Sig, ψ x := hstep1
      _ ≤ _ := hstep2
      _ = _ := hstep3
      _ ≤ _ := hstep4
      _ ≤ _ := final_ineq K.card n d hd0

theorem cutconn_of_conn (X : β → Finset α) (F : Finset β) (b : β) (hb : b ∈ F)
    (hc : IsConnSet X F) : CutConn X {b} (F.erase b) := by
  intro S hS hSne
  obtain ⟨s0, hs0⟩ := hSne
  have hs0F : s0 ∈ F := Finset.mem_of_mem_erase (hS hs0)
  have hbS : b ∉ S := fun h => (Finset.ne_of_mem_erase (hS h)) rfl
  obtain ⟨w⟩ := hc.preconnected ⟨s0, Finset.mem_coe.mpr hs0F⟩ ⟨b, Finset.mem_coe.mpr hb⟩
  obtain ⟨dt, _, hd1, hd2⟩ := w.exists_boundary_dart {x | x.val ∈ S} hs0 hbS
  refine ⟨dt.fst.val, hd1, dt.snd.val, ?_, hd2, ?_⟩
  · have hF : dt.snd.val ∈ F := Finset.mem_coe.mp dt.snd.2
    rw [Finset.mem_union]
    rcases eq_or_ne dt.snd.val b with h | h
    · left; rw [h]; exact Finset.mem_singleton_self b
    · right; exact Finset.mem_erase.mpr ⟨h, hF⟩
  · have hadj : (overlapGraph X).Adj dt.fst.val dt.snd.val := dt.adj
    unfold overlapGraph at hadj
    rw [SimpleGraph.fromRel_adj] at hadj
    rcases hadj.2 with h | h
    · exact h
    · rw [Finset.inter_comm]; exact h

end L33

/-- **Lemma 3.3** (Weighted connected-set bound; arXiv:2610.05362, held version
sha256 8f4637ef…, p.16). Let `B` be a finite label set with supports `X_b` and activities
`ω_b ≥ 0`, overlap graph `b ∼ c ⟺ X_b ∩ X_c ≠ ∅`, source and cut sets `S, C ⊆ B`,
`d_w := sup_b Σ_{c : X_c ∩ X_b ≠ ∅} ω_c`, `W_S := Σ_{b ∈ S} ω_b`, and assume every connected
crossing set (meeting `S` and `C`) has at least `m∗` vertices. If `6d_w < 1`, the total activity
`Σ_F ∏_{b ∈ F} ω_b` of all connected crossing sets is at most
`ζ = W_S (6d_w)^{m∗−1} / (1 − 6d_w)`.

**Formalization Note** Stated for an arbitrary weighted support family (the paper's application is
`ω_b = 64hλ_b` on occurrence labels, Theorem 3.4). `m∗ ≥ 1` (every crossing set has a vertex, and
the case `m∗ = 0` follows from `m∗ = 1`). -/
theorem solution {α β : Type*} [DecidableEq α] [DecidableEq β] (B S C : Finset β)
    (X : β → Finset α) (ω : β → ℝ) (hω : ∀ b ∈ B, 0 ≤ ω b) (hS : S ⊆ B) (hC : C ⊆ B)
    (mstar : ℕ) (hm : 1 ≤ mstar)
    (hcross : ∀ F ⊆ B, IsConnSet X F → (F ∩ S).Nonempty → (F ∩ C).Nonempty → mstar ≤ F.card)
    (hdw : 6 * dwt B X ω < 1) :
    crossActivity B S C X ω ≤ zeta B S X ω mstar := by
  classical
  set d := dwt B X ω with hd_def
  have hdB : ∀ u ∈ B, ∑ c ∈ B.filter (fun c => (X c ∩ X u).Nonempty), ω c ≤ d := by
    intro u hu
    have hbdd : BddAbove (Set.range fun b : B => ∑ c ∈ B.filter (fun c => (X c ∩ X b).Nonempty), ω c) :=
      (Set.finite_range _).bddAbove
    exact le_ciSup hbdd ⟨u, hu⟩
  have hd0 : 0 ≤ d := by
    by_cases hB : B.Nonempty
    · obtain ⟨u, hu⟩ := hB
      refine le_trans ?_ (hdB u hu)
      exact Finset.sum_nonneg (fun c hc => hω c (Finset.mem_filter.mp hc).1)
    · rw [Finset.not_nonempty_iff_eq_empty] at hB
      subst hB
      rw [hd_def, dwt]
      simp
  have hr1 : 0 < 1 - 6 * d := by linarith
  have hprod_nonneg : ∀ F : Finset β, F ⊆ B → 0 ≤ ∏ v ∈ F, ω v :=
    fun F hF => Finset.prod_nonneg (fun v hv => hω v (hF hv))
  unfold crossActivity zeta WSum
  rw [← hd_def]
  set 𝒞 := (B.powerset.filter fun F => IsConnSet X F ∧ (F ∩ S).Nonempty ∧ (F ∩ C).Nonempty) with h𝒞
  -- step A: distribute over source vertices
  have hA : ∑ F ∈ 𝒞, ∏ v ∈ F, ω v ≤ ∑ b ∈ S, ∑ F ∈ 𝒞, (if b ∈ F then ∏ v ∈ F, ω v else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum (fun F hF => ?_)
    rw [h𝒞, Finset.mem_filter, Finset.mem_powerset] at hF
    obtain ⟨b0, hb0⟩ := hF.2.2.1
    rw [Finset.mem_inter] at hb0
    have hnn : ∀ b ∈ S, 0 ≤ (if b ∈ F then ∏ v ∈ F, ω v else 0) := by
      intro b _; split_ifs; exact hprod_nonneg F hF.1; exact le_refl 0
    calc ∏ v ∈ F, ω v = (if b0 ∈ F then ∏ v ∈ F, ω v else 0) := by rw [if_pos hb0.1]
      _ ≤ ∑ b ∈ S, (if b ∈ F then ∏ v ∈ F, ω v else 0) :=
        Finset.single_le_sum hnn hb0.2
  -- step B: each source vertex
  have hB : ∀ b ∈ S, ∑ F ∈ 𝒞, (if b ∈ F then ∏ v ∈ F, ω v else 0) ≤
      ω b * ((6 * d) ^ (mstar - 1) / (1 - 6 * d)) := by
    intro b hbS
    have hbB : b ∈ B := hS hbS
    rw [← Finset.sum_filter]
    have e1 : ∀ F ∈ 𝒞.filter (fun F => b ∈ F), ∏ v ∈ F, ω v = ω b * ∏ v ∈ F.erase b, ω v := by
      intro F hF
      rw [Finset.mem_filter] at hF
      rw [Finset.mul_prod_erase F ω hF.2]
    rw [Finset.sum_congr rfl e1, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (hω b hbB)
    have hinj : Set.InjOn (fun F : Finset β => F.erase b) (𝒞.filter (fun F => b ∈ F) : Set (Finset β)) := by
      intro F hF G hG h
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hF hG
      simp only at h
      rw [← Finset.insert_erase hF.2, ← Finset.insert_erase hG.2, h]
    have himg := Finset.sum_image (f := fun F' => ∏ v ∈ F', ω v) hinj
    rw [← himg]
    have hsub : (𝒞.filter (fun F => b ∈ F)).image (fun F => F.erase b) ⊆
        (Finset.Icc (mstar - 1) B.card).biUnion (fun n => L33.Adm B X {b} {b} n) := by
      intro F' hF'
      obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hF'
      rw [Finset.mem_filter, h𝒞, Finset.mem_filter, Finset.mem_powerset] at hF
      obtain ⟨⟨hFB, hconn, hFS, hFC⟩, hbF⟩ := hF
      have hcard := hcross F hFB hconn hFS hFC
      have hFcard : F.card ≤ B.card := Finset.card_le_card hFB
      rw [Finset.mem_biUnion]
      refine ⟨F.card - 1, ?_, ?_⟩
      · rw [Finset.mem_Icc]; omega
      · simp only [L33.Adm, Finset.mem_filter, Finset.mem_powerset]
        refine ⟨(Finset.erase_subset b F).trans hFB, ?_, ?_, L33.cutconn_of_conn X F b hbF hconn⟩
        · rw [Finset.disjoint_singleton_right]; exact Finset.notMem_erase b F
        · rw [Finset.card_erase_of_mem hbF]
    have hdisj : ((Finset.Icc (mstar - 1) B.card : Finset ℕ) : Set ℕ).PairwiseDisjoint
        (fun n => L33.Adm B X {b} {b} n) := by
      intro n _ n' _ hnn'
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro F hF hF'
      simp only [L33.Adm, Finset.mem_filter] at hF hF'
      exact hnn' (hF.2.2.1.symm.trans hF'.2.2.1)
    calc ∑ F' ∈ (𝒞.filter (fun F => b ∈ F)).image (fun F => F.erase b), ∏ v ∈ F', ω v
        ≤ ∑ F' ∈ (Finset.Icc (mstar - 1) B.card).biUnion (fun n => L33.Adm B X {b} {b} n),
            ∏ v ∈ F', ω v := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub (fun F' hF' _ => ?_)
          obtain ⟨n, _, hn⟩ := Finset.mem_biUnion.mp hF'
          simp only [L33.Adm, Finset.mem_filter, Finset.mem_powerset] at hn
          exact hprod_nonneg F' hn.1
      _ = ∑ n ∈ Finset.Icc (mstar - 1) B.card, ∑ F' ∈ L33.Adm B X {b} {b} n, ∏ v ∈ F', ω v :=
          Finset.sum_biUnion hdisj
      _ ≤ ∑ n ∈ Finset.Icc (mstar - 1) B.card, (6 * d) ^ n := by
          refine Finset.sum_le_sum (fun n _ => ?_)
          have := L33.adm_bound B X ω d hω hd0 hdB n {b} {b}
            (Finset.singleton_subset_iff.mpr hbB) (Finset.singleton_nonempty b)
          simp only [Finset.card_singleton, Nat.cast_one, sub_self, Real.exp_zero, one_mul] at this
          exact this
      _ ≤ (6 * d) ^ (mstar - 1) / (1 - 6 * d) := by
          rw [← Finset.Ico_add_one_right_eq_Icc]
          exact geom_sum_Ico_le_of_lt_one (by linarith) hdw
  calc ∑ F ∈ 𝒞, ∏ v ∈ F, ω v ≤ ∑ b ∈ S, ∑ F ∈ 𝒞, (if b ∈ F then ∏ v ∈ F, ω v else 0) := hA
    _ ≤ ∑ b ∈ S, ω b * ((6 * d) ^ (mstar - 1) / (1 - 6 * d)) := Finset.sum_le_sum hB
    _ = (∑ b ∈ S, ω b) * (6 * d) ^ (mstar - 1) / (1 - 6 * d) := by
        rw [← Finset.sum_mul, mul_div_assoc]
