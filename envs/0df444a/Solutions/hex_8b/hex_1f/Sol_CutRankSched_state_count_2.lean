-- Prove2me | solution 2 for CutRankSched.state_count
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:21:45.240479+00:00
-- url     : https://prove2.me/submissions/3753cb84-7395-4ee9-a4b9-fe3d0e8c47d8

import Mathlib
import Definitions.hex_31.hex_55.Def_CutRankSched_Instance
import Definitions.hex_75.hex_4d.Def_CutRankSched_frontier
import Definitions.hex_d6.hex_2a.Def_CutRankSched_width
import Definitions.hex_a0.hex_1f.Def_CutRankSched_cutRank
import Definitions.hex_14.hex_09.Def_CutRankSched_rowSpace
import Definitions.hex_6d.hex_2b.Def_CutRankSched_dpSet
import Definitions.hex_78.hex_80.Def_CutRankSched_flagOf
import Definitions.hex_2c.hex_30.Def_CutRankSched_stateOf
import Theorems.hex_a9.hex_af.Thm_CutRankSched_dp_invariant

set_option autoImplicit false

open Module

namespace CutRankSched.MathB

universe u

/-- `∏_{j=1}^q (2^j - 1)`. -/
abbrev Pq (q : ℕ) : ℕ := ∏ j ∈ Finset.Icc 1 q, (2 ^ j - 1)

theorem Pq_succ (q : ℕ) : Pq (q + 1) = Pq q * (2 ^ (q + 1) - 1) :=
  Finset.prod_Icc_succ_top (by omega) _

theorem Pq_pos (q : ℕ) : 0 < Pq q := by
  induction q with
  | zero => simp [Pq]
  | succ q ih =>
    rw [Pq_succ]
    have : 1 ≤ 2 ^ (q + 1) - 1 := by
      have : 2 ≤ 2 ^ (q + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (q + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    exact Nat.mul_pos ih this

/-- Weak (descending) flags of length `L`. -/
abbrev WF (V : Type u) [AddCommGroup V] [Module (ZMod 2) V] (L : ℕ) : Type u :=
  {U : Fin L → Submodule (ZMod 2) V // Antitone U}

section
variable {V : Type u} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]

instance finite_submodule : Finite (Submodule (ZMod 2) V) := by
  have : Finite V := Module.finite_of_finite (ZMod 2)
  exact Finite.of_injective (fun p : Submodule (ZMod 2) V => (p : Set V)) SetLike.coe_injective

instance finite_WF (L : ℕ) : Finite (WF V L) := Subtype.finite

/-- Hyperplanes. -/
abbrev Hyp (V : Type u) [AddCommGroup V] [Module (ZMod 2) V] : Type u :=
  {H : Submodule (ZMod 2) V // finrank (ZMod 2) H + 1 = finrank (ZMod 2) V}

theorem ker_finrank (f : Module.Dual (ZMod 2) V) (hf : f ≠ 0) :
    finrank (ZMod 2) (LinearMap.ker f) + 1 = finrank (ZMod 2) V := by
  have h := LinearMap.finrank_range_add_finrank_ker f
  have h1 : finrank (ZMod 2) (LinearMap.range f) ≤ 1 := by
    have := Submodule.finrank_le (LinearMap.range f)
    simpa using this
  have h2 : finrank (ZMod 2) (LinearMap.range f) ≠ 0 := by
    intro h0
    rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h0
    exact hf h0
  omega

theorem exists_hyp (U : Submodule (ZMod 2) V) (hU : U ≠ ⊤) : ∃ H : Hyp V, U ≤ H.1 := by
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top U (lt_top_iff_ne_top.mpr hU)
  exact ⟨⟨LinearMap.ker f, ker_finrank f hf⟩, hle⟩

instance finite_hyp : Finite (Hyp V) := Subtype.finite

theorem card_hyp_le : Nat.card (Hyp V) + 1 ≤ 2 ^ finrank (ZMod 2) V := by
  classical
  -- each hyperplane is the kernel of a nonzero functional
  have hex : ∀ H : Hyp V, ∃ f : Module.Dual (ZMod 2) V, f ≠ 0 ∧ LinearMap.ker f = H.1 := by
    intro H
    have hne : H.1 ≠ ⊤ := by
      intro h
      have := H.2
      rw [h, finrank_top] at this
      omega
    obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top H.1 (lt_top_iff_ne_top.mpr hne)
    refine ⟨f, hf, (Submodule.eq_of_le_of_finrank_eq hle ?_).symm⟩
    have := ker_finrank f hf
    have := H.2
    omega
  choose F hF0 hFk using hex
  let g : Option (Hyp V) → Module.Dual (ZMod 2) V := fun o => o.elim 0 F
  have hg : Function.Injective g := by
    intro a b hab
    rcases a with _ | a <;> rcases b with _ | b
    · rfl
    · exact absurd hab.symm (hF0 b)
    · exact absurd hab (hF0 a)
    · simp only [g, Option.elim] at hab
      have : a.1 = b.1 := by rw [← hFk a, ← hFk b, hab]
      rw [Subtype.ext this]
  haveI : Finite (Module.Dual (ZMod 2) V) := Module.finite_of_finite (ZMod 2)
  have hc := Nat.card_le_card_of_injective g hg
  haveI : Fintype (Hyp V) := Fintype.ofFinite _
  have e1 : Nat.card (Option (Hyp V)) = Nat.card (Hyp V) + 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, Nat.card_eq_fintype_card]
  have e2 : Nat.card (Module.Dual (ZMod 2) V) = 2 ^ finrank (ZMod 2) V := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Subspace.dual_finrank_eq]
    simp
  rw [e1, e2] at hc
  exact hc

end

/-- The main count, by induction on the dimension and then on the length. -/
theorem card_WF_le : ∀ (q : ℕ) (V : Type u) [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V], finrank (ZMod 2) V = q → ∀ L : ℕ,
      Nat.card (WF V L) ≤ Pq q * (L + q).choose q := by
  intro q
  induction q with
  | zero =>
    intro V _ _ _ hq L
    have hsub : Subsingleton (Submodule (ZMod 2) V) := by
      have : Subsingleton V := Module.finrank_zero_iff.mp hq
      infer_instance
    have : Subsingleton (WF V L) := by
      constructor
      intro a b
      apply Subtype.ext
      funext s
      exact Subsingleton.elim _ _
    have := Finite.card_le_one_iff_subsingleton.mpr this
    simp [Pq]
    omega
  | succ q ihq =>
    intro V _ _ _ hq L
    induction L with
    | zero =>
      have : Subsingleton (WF V 0) := by
        constructor
        intro a b
        apply Subtype.ext
        funext s
        exact Fin.elim0 s
      have h1 := Finite.card_le_one_iff_subsingleton.mpr this
      have := Pq_pos (q + 1)
      simp
      omega
    | succ L ihL =>
      classical
      -- the map
      let Φ : WF V (L + 1) → WF V L ⊕ (Σ H : Hyp V, WF H.1 (L + 1)) := fun U =>
        if h : U.1 0 = ⊤ then
          Sum.inl ⟨fun i => U.1 i.succ, fun i j hij => U.2 (Fin.succ_le_succ_iff.mpr hij)⟩
        else
          Sum.inr ⟨(exists_hyp (U.1 0) h).choose,
            ⟨fun s => Submodule.comap ((exists_hyp (U.1 0) h).choose.1.subtype) (U.1 s),
              fun i j hij => Submodule.comap_mono (U.2 hij)⟩⟩
      let Ψ : WF V L ⊕ (Σ H : Hyp V, WF H.1 (L + 1)) → (Fin (L + 1) → Submodule (ZMod 2) V) :=
        fun x => x.elim (fun T => Fin.cons ⊤ T.1) (fun p => fun s => Submodule.map p.1.1.subtype (p.2.1 s))
      have hΨΦ : ∀ U, Ψ (Φ U) = U.1 := by
        intro U
        by_cases h : U.1 0 = ⊤
        · simp only [Φ, h, dif_pos, Ψ, Sum.elim_inl]
          funext s
          refine Fin.cases ?_ (fun i => ?_) s
          · simp [h]
          · simp
        · simp only [Φ, h, dif_neg, not_false_eq_true, Ψ, Sum.elim_inr]
          funext s
          rw [Submodule.map_comap_subtype]
          have h1 := (exists_hyp (U.1 0) h).choose_spec
          have h2 : U.1 s ≤ U.1 0 := U.2 (Fin.zero_le s)
          exact inf_eq_right.mpr (h2.trans h1)
      have hinj : Function.Injective Φ := by
        intro a b hab
        apply Subtype.ext
        rw [← hΨΦ a, ← hΨΦ b, hab]
      haveI : Fintype (Hyp V) := Fintype.ofFinite _
      have hc := Nat.card_le_card_of_injective Φ hinj
      rw [Nat.card_sum, Nat.card_sigma] at hc
      have hH : ∀ H : Hyp V, Nat.card (WF H.1 (L + 1)) ≤ Pq q * (L + 1 + q).choose q := by
        intro H
        exact ihq H.1 (by have := H.2; omega) (L + 1)
      have hsum : ∑ H : Hyp V, Nat.card (WF H.1 (L + 1)) ≤
          Fintype.card (Hyp V) * (Pq q * (L + 1 + q).choose q) := by
        have := Finset.sum_le_card_nsmul Finset.univ (fun H : Hyp V => Nat.card (WF H.1 (L + 1)))
          (Pq q * (L + 1 + q).choose q) (fun H _ => hH H)
        simpa using this
      have hcard : Fintype.card (Hyp V) ≤ 2 ^ (q + 1) - 1 := by
        have := card_hyp_le (V := V)
        rw [hq, Nat.card_eq_fintype_card] at this
        omega
      have hpas : (L + 1 + (q + 1)).choose (q + 1) =
          (L + (q + 1)).choose (q + 1) + (L + 1 + q).choose q := by
        have : L + 1 + (q + 1) = (L + 1 + q) + 1 := by omega
        rw [this, Nat.choose_succ_succ']
        have : L + 1 + q = L + (q + 1) := by omega
        rw [this]; ring
      rw [hpas, Pq_succ]
      refine hc.trans ?_
      calc _
          ≤ Pq q * (2 ^ (q + 1) - 1) * (L + (q + 1)).choose (q + 1) +
            (2 ^ (q + 1) - 1) * (Pq q * (L + 1 + q).choose q) := by
            have := ihL
            rw [Pq_succ] at this
            exact Nat.add_le_add this (hsum.trans (Nat.mul_le_mul_right _ hcard))
        _ = Pq q * (2 ^ (q + 1) - 1) * ((L + (q + 1)).choose (q + 1) + (L + 1 + q).choose q) := by
            ring

theorem Pq_le (q : ℕ) : Pq q ≤ 2 ^ (q * (q + 1) / 2) := by
  induction q with
  | zero => simp [Pq]
  | succ q ih =>
    rw [Pq_succ]
    have e : (q + 1) * (q + 1 + 1) / 2 = q * (q + 1) / 2 + (q + 1) := by
      have : (q + 1) * (q + 1 + 1) = q * (q + 1) + 2 * (q + 1) := by ring
      rw [this, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
    rw [e, pow_add 2 (q * (q + 1) / 2) (q + 1)]
    exact Nat.mul_le_mul ih (Nat.sub_le (2 ^ (q + 1)) 1)

theorem choose_le_pow' (L q : ℕ) : (L + q).choose q ≤ (L + 1) ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h := Nat.add_one_mul_choose_eq (L + q) q
    have e : L + (q + 1) = L + q + 1 := by omega
    rw [e]
    have h2 : (L + q + 1).choose (q + 1) * (q + 1) ≤ (L + 1) ^ (q + 1) * (q + 1) := by
      rw [← h]
      calc (L + q + 1) * (L + q).choose q ≤ (L + q + 1) * (L + 1) ^ q := Nat.mul_le_mul_left _ ih
        _ ≤ ((L + 1) * (q + 1)) * (L + 1) ^ q := Nat.mul_le_mul_right _ (by nlinarith)
        _ = (L + 1) ^ (q + 1) * (q + 1) := by ring
    exact Nat.le_of_mul_le_mul_right h2 (by omega)

theorem bound_le (q L : ℕ) :
    Pq q * (L + q).choose q ≤ 2 ^ (q * (q + 1) / 2) * (L + 1) ^ q :=
  Nat.mul_le_mul (Pq_le q) (choose_le_pow' L q)

theorem lemma_5_3' (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (q L : ℕ) (hq : Module.finrank (ZMod 2) V = q) :
    Nat.card {U : Fin L → Submodule (ZMod 2) V // Antitone U} ≤
        (∏ j ∈ Finset.Icc 1 q, (2 ^ j - 1)) * (L + q).choose q ∧
      (∏ j ∈ Finset.Icc 1 q, (2 ^ j - 1)) * (L + q).choose q ≤ 2 ^ (q * (q + 1) / 2) * (L + 1) ^ q :=
  ⟨card_WF_le q V hq L, bound_le q L⟩

end CutRankSched.MathB




namespace CutRankSched.MathB

/-- `flagOf` lies in the cut row space. -/
theorem flagOf_le_rowSpace (I : Instance) (L k : ℕ) (lam : Fin I.n → Fin L) (s : Fin L) :
    flagOf I L k lam s ≤ rowSpace I k := by
  apply Submodule.span_mono
  rintro v ⟨j, hj, -, rfl⟩
  exact ⟨j, hj, rfl⟩

theorem flagOf_antitone (I : Instance) (L k : ℕ) (lam : Fin I.n → Fin L) :
    Antitone (flagOf I L k lam) := by
  intro s s' hss
  apply Submodule.span_mono
  rintro v ⟨j, hj, hs, rfl⟩
  exact ⟨j, hj, hss.trans hs, rfl⟩

theorem mem_dpSet (I : Instance) (L : ℕ) (hL : 1 ≤ L) (k : ℕ) (hk : k ≤ I.n)
    (st : State I L) (hst : st ∈ dpSet I L k) :
    ∃ lam : Fin I.n → Fin L, LegalPrefix I L k lam ∧ st = stateOf I L k lam := by
  rw [dp_invariant I L hL k hk] at hst
  exact hst

theorem dp_flag_le_rowSpace (I : Instance) (L : ℕ) (hL : 1 ≤ L) (k : ℕ) (hk : k ≤ I.n)
    (st : State I L) (hst : st ∈ dpSet I L k) (s : Fin L) : st.1 s ≤ rowSpace I k := by
  obtain ⟨lam, -, rfl⟩ := mem_dpSet I L hL k hk st hst
  exact flagOf_le_rowSpace I L k lam s

theorem dp_flag_antitone (I : Instance) (L : ℕ) (hL : 1 ≤ L) (k : ℕ) (hk : k ≤ I.n)
    (st : State I L) (hst : st ∈ dpSet I L k) : Antitone st.1 := by
  obtain ⟨lam, -, rfl⟩ := mem_dpSet I L hL k hk st hst
  exact flagOf_antitone I L k lam

theorem dp_label (I : Instance) (L : ℕ) (hL : 1 ≤ L) (k : ℕ) (hk : k ≤ I.n)
    (st : State I L) (hst : st ∈ dpSet I L k) (j : Fin I.n) :
    (j ∉ frontier I k → st.2 j = none) ∧ (j ∈ frontier I k → ∃ x, st.2 j = some x) := by
  obtain ⟨lam, -, rfl⟩ := mem_dpSet I L hL k hk st hst
  constructor
  · intro h; simp [stateOf, h]
  · intro h; exact ⟨lam j, by simp [stateOf, h]⟩

/-- Zero-padding from the suffix coordinates into `𝔽₂^n`. -/
noncomputable def padMap (n k : ℕ) : ({b : Fin n // k ≤ b.val} → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
  LinearMap.pi fun c : Fin n =>
    if h : k ≤ c.val then LinearMap.proj (⟨c, h⟩ : {b : Fin n // k ≤ b.val}) else 0

theorem finrank_rowSpace_le_rank (I : Instance) (k : ℕ) :
    finrank (ZMod 2) (rowSpace I k) ≤ (cross I k).rank := by
  rw [Matrix.rank_eq_finrank_span_row]
  have hle : rowSpace I k ≤
      Submodule.map (padMap I.n k) (Submodule.span (ZMod 2) (Set.range (cross I k).row)) := by
    apply Submodule.span_le.mpr
    rintro v ⟨j, hj, rfl⟩
    refine ⟨(cross I k).row ⟨j, hj⟩, Submodule.subset_span ⟨_, rfl⟩, ?_⟩
    funext c
    simp only [padMap, LinearMap.pi_apply, signature]
    by_cases h : k ≤ c.val
    · simp [h, Matrix.row, cross]
    · simp [h]
  exact (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le _ _)

theorem finrank_rowSpace_le_cutRank (I : Instance) (k : ℕ) (hk : k ≤ I.n) :
    finrank (ZMod 2) (rowSpace I k) ≤ cutRank I :=
  (finrank_rowSpace_le_rank I k).trans
    (Finset.le_sup (f := fun k => (cross I k).rank) (Finset.mem_range.mpr (by omega)))

theorem card_frontier_le_width (I : Instance) (k : ℕ) (hk : k ≤ I.n) :
    (frontier I k).card ≤ width I :=
  Finset.le_sup (f := fun k => (frontier I k).card) (Finset.mem_range.mpr (by omega))

/-- Every subspace of a reachable flag has dimension at most `κ_π`. -/
theorem dim_flag_le (I : Instance) (L : ℕ) (hL : 1 ≤ L) (k : ℕ) (hk : k ≤ I.n)
    (st : State I L) (hst : st ∈ dpSet I L k) (s : Fin L) :
    finrank (ZMod 2) (st.1 s) ≤ cutRank I :=
  (Submodule.finrank_mono (dp_flag_le_rowSpace I L hL k hk st hst s)).trans
    (finrank_rowSpace_le_cutRank I k hk)

theorem state_count_aux (I : Instance) (L : ℕ) (hL : 1 ≤ L) (k : ℕ) (hk : k ≤ I.n) :
    (dpSet I L k).ncard ≤
      Nat.card (WF (rowSpace I k) L) * L ^ (frontier I k).card := by
  classical
  let R := rowSpace I k
  let g : dpSet I L k → WF R L × ((frontier I k) → Fin L) := fun st =>
    (⟨fun s => Submodule.comap R.subtype (st.1.1 s), fun i j hij =>
        Submodule.comap_mono (dp_flag_antitone I L hL k hk st.1 st.2 hij)⟩,
      fun j => (st.1.2 j.1).getD ⟨0, hL⟩)
  have hg : Function.Injective g := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    simp only [g, Prod.mk.injEq] at hab
    obtain ⟨h1, h2⟩ := hab
    apply Subtype.ext
    apply Prod.ext
    · funext s
      have e : Submodule.comap R.subtype (a.1 s) = Submodule.comap R.subtype (b.1 s) :=
        congrFun (congrArg Subtype.val h1) s
      have ea : Submodule.map R.subtype (Submodule.comap R.subtype (a.1 s)) = a.1 s := by
        rw [Submodule.map_comap_subtype]
        exact inf_eq_right.mpr (dp_flag_le_rowSpace I L hL k hk a ha s)
      have eb : Submodule.map R.subtype (Submodule.comap R.subtype (b.1 s)) = b.1 s := by
        rw [Submodule.map_comap_subtype]
        exact inf_eq_right.mpr (dp_flag_le_rowSpace I L hL k hk b hb s)
      rw [← ea, ← eb, e]
    · funext j
      by_cases hj : j ∈ frontier I k
      · obtain ⟨x, hx⟩ := (dp_label I L hL k hk a ha j).2 hj
        obtain ⟨y, hy⟩ := (dp_label I L hL k hk b hb j).2 hj
        have e := congrFun h2 ⟨j, hj⟩
        simp only [hx, hy, Option.getD_some] at e
        rw [hx, hy, e]
      · rw [(dp_label I L hL k hk a ha j).1 hj, (dp_label I L hL k hk b hb j).1 hj]
  have hc := Nat.card_le_card_of_injective g hg
  rw [Nat.card_coe_set_eq, Nat.card_prod, Nat.card_fun] at hc
  simpa using hc

theorem state_count' (I : Instance) (L : ℕ) (hL : 1 ≤ L) (k : ℕ) (hk : k ≤ I.n) :
    (dpSet I L k).ncard ≤
        2 ^ (Module.finrank (ZMod 2) (rowSpace I k) * (Module.finrank (ZMod 2) (rowSpace I k) + 1) / 2) *
          (L + 1) ^ Module.finrank (ZMod 2) (rowSpace I k) * L ^ (frontier I k).card ∧
      2 ^ (Module.finrank (ZMod 2) (rowSpace I k) * (Module.finrank (ZMod 2) (rowSpace I k) + 1) / 2) *
          (L + 1) ^ Module.finrank (ZMod 2) (rowSpace I k) * L ^ (frontier I k).card ≤
        2 ^ (cutRank I * (cutRank I + 1) / 2) * (L + 1) ^ cutRank I * L ^ width I := by
  set q := Module.finrank (ZMod 2) (rowSpace I k) with hq
  refine ⟨?_, ?_⟩
  · refine (state_count_aux I L hL k hk).trans (Nat.mul_le_mul_right _ ?_)
    exact (card_WF_le q (rowSpace I k) hq.symm L).trans (bound_le q L)
  · have h1 := finrank_rowSpace_le_cutRank I k hk
    have h2 := card_frontier_le_width I k hk
    rw [← hq] at h1
    refine Nat.mul_le_mul (Nat.mul_le_mul ?_ ?_) ?_
    · exact Nat.pow_le_pow_right (by norm_num) (Nat.div_le_div_right (Nat.mul_le_mul h1 (by omega)))
    · exact Nat.pow_le_pow_right (by omega) h1
    · exact Nat.pow_le_pow_right hL h2

end CutRankSched.MathB

open CutRankSched

theorem solution (I : Instance) (L : ℕ) (hL : 1 ≤ L) (k : ℕ) (hk : k ≤ I.n) :
    (dpSet I L k).ncard ≤
        2 ^ (Module.finrank (ZMod 2) (rowSpace I k) * (Module.finrank (ZMod 2) (rowSpace I k) + 1) / 2) *
          (L + 1) ^ Module.finrank (ZMod 2) (rowSpace I k) * L ^ (frontier I k).card ∧
      2 ^ (Module.finrank (ZMod 2) (rowSpace I k) * (Module.finrank (ZMod 2) (rowSpace I k) + 1) / 2) *
          (L + 1) ^ Module.finrank (ZMod 2) (rowSpace I k) * L ^ (frontier I k).card ≤
        2 ^ (cutRank I * (cutRank I + 1) / 2) * (L + 1) ^ cutRank I * L ^ width I :=
  CutRankSched.MathB.state_count' I L hL k hk
