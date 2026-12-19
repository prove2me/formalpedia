-- Prove2me | solution 1 for Gram.optimal_compress
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-19T15:25:51.76643+00:00
-- url     : https://prove2.me/submissions/d3aa6e3e-eae1-4719-9775-327bba2ea87d

import Definitions.hex_52.hex_4d.Def_GramFrameFiniteModel
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Finset.Max

open Finset Gram

private noncomputable def symFeature {I : Type} {n : ℕ} (x : I → ℝ) (σ : Sym I n) : ℝ :=
  (σ.1.map x).prod

private def funToSym {I : Type} {n : ℕ} (f : Fin n → I) : Sym I n :=
  ⟨Multiset.ofList (List.ofFn f), by simp⟩

private lemma feature_eq_symFeature {I : Type} {n : ℕ} (x : I → ℝ) (f : Fin n → I) :
    feature x f = symFeature x (funToSym f) := by
  unfold feature symFeature funToSym
  simp [Fin.prod_univ_def, List.ofFn_eq_map]; rfl

private lemma conic_caratheodory {J T : Type} [Fintype J] [DecidableEq T]
    (v : T → J → ℝ) (S : Finset T) (q : T → ℝ) (hq : ∀ t ∈ S, 0 ≤ q t) :
    ∃ (S' : Finset T) (q' : T → ℝ), S' ⊆ S ∧ S'.card ≤ Fintype.card J ∧
      (∀ t ∈ S', 0 ≤ q' t) ∧
      (∑ t ∈ S', q' t • v t = ∑ t ∈ S, q t • v t) := by
  induction hn : S.card using Nat.strong_induction_on generalizing S q with
  | h n ih =>
    by_cases hle : S.card ≤ Fintype.card J
    · exact ⟨S, q, Subset.rfl, hle, hq, rfl⟩
    · by_cases hzero : ∃ t ∈ S, q t = 0
      · obtain ⟨t0, ht0S, hqt0⟩ := hzero
        have hcard : (S.erase t0).card < n := by
          rw [← hn]; exact card_erase_lt_of_mem ht0S
        obtain ⟨S', q', hsub, hcle, hq', hsum⟩ :=
          ih _ hcard (S.erase t0) q (fun t ht => hq t (mem_of_mem_erase ht)) rfl
        refine ⟨S', q', Subset.trans hsub (erase_subset _ _), hcle, hq', ?_⟩
        rw [hsum, ← add_sum_erase S (fun t => q t • v t) ht0S, hqt0, zero_smul, zero_add]
      · push Not at hzero
        have hpos : ∀ t ∈ S, 0 < q t := fun t ht => lt_of_le_of_ne (hq t ht) (Ne.symm (hzero t ht))
        -- Vectors {v t | t ∈ S} are linearly dependent in (J → ℝ)
        have hdep : ¬ LinearIndependent ℝ (fun t : S => v t.1) := by
          intro hli
          have h1 := hli.fintype_card_le_finrank
          rw [Fintype.card_coe, Module.finrank_pi] at h1
          omega
        rw [Fintype.not_linearIndependent_iff] at hdep
        obtain ⟨c, hcsum, hcne⟩ := hdep
        -- WLOG some c t > 0
        have hexpos : ∃ c' : S → ℝ, (∑ t : S, c' t • v t.1 = 0) ∧ ∃ t : S, 0 < c' t := by
          obtain ⟨t1, ht1⟩ := hcne
          rcases lt_or_gt_of_ne ht1 with hlt | hgt
          · refine ⟨fun t => -c t, ?_, t1, by linarith⟩
            simp_rw [neg_smul, sum_neg_distrib, hcsum, neg_zero]
          · exact ⟨c, hcsum, t1, hgt⟩
        obtain ⟨c', hc'sum, t1, ht1pos⟩ := hexpos
        let P : Finset S := univ.filter (fun t : S => 0 < c' t)
        have hP : P.Nonempty := ⟨t1, mem_filter.mpr ⟨mem_univ _, ht1pos⟩⟩
        obtain ⟨t0, ht0P, ht0min⟩ := exists_min_image P (fun t : S => q t.1 / c' t) hP
        have hct0 : 0 < c' t0 := (mem_filter.mp ht0P).2
        set lam := q t0.1 / c' t0
        have hlam_pos : 0 < lam := div_pos (hpos t0.1 t0.2) hct0
        let q1 : T → ℝ := fun t => if ht : t ∈ S then q t - lam * c' ⟨t, ht⟩ else 0
        have hq1_nonneg : ∀ t ∈ S, 0 ≤ q1 t := by
          intro t ht
          dsimp [q1]
          rw [dif_pos ht]
          by_cases hc : 0 < c' ⟨t, ht⟩
          · have hmem : (⟨t, ht⟩ : S) ∈ P := mem_filter.mpr ⟨mem_univ _, hc⟩
            have hle' : lam ≤ q t / c' ⟨t, ht⟩ := ht0min ⟨t, ht⟩ hmem
            have hmul : lam * c' ⟨t, ht⟩ ≤ q t := (le_div_iff₀ hc).mp hle'
            linarith
          · have hcn : c' ⟨t, ht⟩ ≤ 0 := not_lt.mp hc
            have hqt : 0 ≤ q t := hq t ht
            nlinarith
        have hq1_zero : q1 t0.1 = 0 := by
          dsimp [q1, lam]
          rw [if_pos t0.2, div_mul_cancel₀ _ (ne_of_gt hct0), sub_self]
        have hsum_eq : ∑ t ∈ S, q1 t • v t = ∑ t ∈ S, q t • v t := by
          have h1 : ∑ t ∈ S, q1 t • v t = ∑ t : S, (q t.1 - lam * c' t) • v t.1 := by
            rw [← Finset.sum_coe_sort S (fun t => q1 t • v t)]
            refine sum_congr rfl (fun t _ => ?_)
            dsimp [q1]; rw [if_pos t.2]
          rw [h1]
          simp_rw [sub_smul, mul_smul, sum_sub_distrib, ← smul_sum, hc'sum, smul_zero, sub_zero]
          exact Finset.sum_coe_sort S (fun t => q t • v t)
        have hcard : (S.erase t0.1).card < n := by
          rw [← hn]; exact card_erase_lt_of_mem t0.2
        obtain ⟨S', q', hsub, hcle, hq', hsum'⟩ :=
          ih _ hcard (S.erase t0.1) q1 (fun t ht => hq1_nonneg t (mem_of_mem_erase ht)) rfl
        refine ⟨S', q', Subset.trans hsub (erase_subset _ _), hcle, hq', ?_⟩
        rw [hsum', ← hsum_eq, ← add_sum_erase S (fun t => q1 t • v t) t0.2, hq1_zero, zero_smul, zero_add]

private lemma form_eq_sum_moment {I S : Type} [Fintype I] [Fintype S] (n : ℕ)
    (p : S → ℝ) (X : S → I → ℝ) (x : I → ℝ) :
    form n p X x = ∑ f : Fin n → I, moment n p X f * feature x f := by
  unfold form moment feature dot
  have hpow : ∀ s : S, (∑ i : I, X s i * x i) ^ n =
      ∑ f : Fin n → I, (∏ j : Fin n, X s (f j)) * (∏ j : Fin n, x (f j)) := by
    intro s
    rw [Fintype.sum_pow]
    refine sum_congr rfl (fun f _ => ?_)
    rw [Finset.prod_mul_distrib]
  simp_rw [hpow, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl (fun f _ => sum_congr rfl (fun s _ => by ring))

private lemma rad_pow_eq_sum_feature {I : Type} [Fintype I] (b : I → ℝ) (r : ℕ) (x : I → ℝ) :
    rad b x ^ r = ∑ g : Fin r → I, (∏ j : Fin r, b (g j)) * (∏ j : Fin r, x (g j) ^ 2) := by
  unfold rad
  rw [Fintype.sum_pow]
  refine sum_congr rfl (fun g _ => ?_)
  rw [Finset.prod_mul_distrib]

private lemma sum_rad_pow_of_moment_eq {I S T : Type} [Fintype I] [Fintype S] [Fintype T]
    {k : ℕ} {b : I → ℝ} {p : S → ℝ} {X : S → I → ℝ} {q : T → ℝ} {Y : T → I → ℝ}
    (hmom : moment (2 * k) p X = moment (2 * k) q Y) :
    ∑ s, p s * rad b (X s) ^ k = ∑ t, q t * rad b (Y t) ^ k := by
  have hexp : ∀ (U : Type) [Fintype U] (w : U → ℝ) (Z : U → I → ℝ),
      ∑ u, w u * rad b (Z u) ^ k =
        ∑ g : Fin k → I, (∏ j : Fin k, b (g j)) *
          moment (2 * k) w Z (fun j : Fin (2 * k) => g ⟨j.val / 2, by omega⟩) := by
    intro U _ w Z
    simp_rw [rad_pow_eq_sum_feature b k, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl (fun g _ => ?_)
    unfold moment feature
    rw [mul_sum]
    refine sum_congr rfl (fun u _ => ?_)
    have hprod : ∏ j : Fin (2 * k), Z u (g ⟨j.val / 2, by omega⟩) = ∏ j : Fin k, Z u (g j) ^ 2 := by
      let e : Fin k × Fin 2 ≃ Fin (2 * k) :=
        { toFun := fun ⟨a, c⟩ => ⟨2 * a.val + c.val, by omega⟩
          invFun := fun j => (⟨j.val / 2, by omega⟩, ⟨j.val % 2, by omega⟩)
          left_inv := fun ⟨a, c⟩ => by ext <;> dsimp <;> omega
          right_inv := fun j => by ext; dsimp; omega }
      rw [← Equiv.prod_comp e]
      rw [Fintype.prod_prod_type]
      refine prod_congr rfl (fun a _ => ?_)
      have h1 : (2 * a.val + 1) / 2 = a.val := by omega
      simp [e, Fin.prod_univ_two, h1, sq]
    rw [hprod]; ring
  rw [hexp S p X, hexp T q Y, hmom]

private lemma form2_rad_pow_of_moment_eq {I S T : Type} [Fintype I] [Fintype S] [Fintype T]
    {k : ℕ} (hk : 1 ≤ k) {b : I → ℝ} {p : S → ℝ} {X : S → I → ℝ} {q : T → ℝ} {Y : T → I → ℝ}
    (hmom : moment (2 * k) p X = moment (2 * k) q Y) (x : I → ℝ) :
    ∑ s, p s * (dot (X s) x ^ 2 * rad b (X s) ^ (k - 1)) =
    ∑ t, q t * (dot (Y t) x ^ 2 * rad b (Y t) ^ (k - 1)) := by
  have hexp : ∀ (U : Type) [Fintype U] (w : U → ℝ) (Z : U → I → ℝ),
      ∑ u, w u * (dot (Z u) x ^ 2 * rad b (Z u) ^ (k - 1)) =
        ∑ i1 : I, ∑ i2 : I, ∑ g : Fin (k - 1) → I,
          (x i1 * x i2 * ∏ j : Fin (k - 1), b (g j)) *
          moment (2 * k) w Z (fun j : Fin (2 * k) =>
            if h0 : j.val = 0 then i1 else if h1 : j.val = 1 then i2 else g ⟨(j.val - 2) / 2, by omega⟩) := by
    intro U _ w Z
    have hpt : ∀ u : U, dot (Z u) x ^ 2 * rad b (Z u) ^ (k - 1) =
        ∑ i1 : I, ∑ i2 : I, ∑ g : Fin (k - 1) → I,
          (x i1 * x i2 * ∏ j : Fin (k - 1), b (g j)) *
          feature (Z u) (fun j : Fin (2 * k) =>
            if h0 : j.val = 0 then i1 else if h1 : j.val = 1 then i2 else g ⟨(j.val - 2) / 2, by omega⟩) := by
      intro u
      rw [rad_pow_eq_sum_feature b (k - 1), sq]
      unfold dot
      simp_rw [sum_mul, mul_sum, sum_mul]
      refine sum_congr rfl (fun i1 _ => ?_)
      rw [sum_comm]
      refine sum_congr rfl (fun i2 _ => sum_congr rfl (fun g _ => ?_))
      unfold feature
      have hprod : ∏ j : Fin (2 * k),
          Z u (if h0 : j.val = 0 then i1 else if h1 : j.val = 1 then i2 else g ⟨(j.val - 2) / 2, by omega⟩) =
          Z u i1 * Z u i2 * ∏ j : Fin (k - 1), Z u (g j) ^ 2 := by
        let e : Fin 2 ⊕ (Fin (k - 1) × Fin 2) ≃ Fin (2 * k) :=
          { toFun := fun s => match s with
              | Sum.inl c => ⟨c.val, by omega⟩
              | Sum.inr ⟨a, c⟩ => ⟨2 + 2 * a.val + c.val, by omega⟩
            invFun := fun j =>
              if h : j.val < 2 then Sum.inl ⟨j.val, h⟩
              else Sum.inr (⟨(j.val - 2) / 2, by omega⟩, ⟨(j.val - 2) % 2, by omega⟩)
            left_inv := fun s => by
              cases s with
              | inl c => simp [c.isLt]
              | inr ac =>
                rcases ac with ⟨a, c⟩
                have hnot : ¬ (2 + 2 * a.val + c.val < 2) := by omega
                simp [hnot]
                constructor <;> ext <;> dsimp <;> omega
            right_inv := fun j => by
              by_cases h : j.val < 2
              · simp [h]
              · simp [h]; ext; dsimp; omega }
        rw [← Equiv.prod_comp e, Fintype.prod_sum_type, Fintype.prod_prod_type]
        congr 1
        · simp [e, Fin.prod_univ_two]
        · refine prod_congr rfl (fun a _ => ?_)
          have h2' : ¬ (2 + 2 * a.val = 1) := by omega
          have h6' : (1 + 2 * a.val) / 2 = a.val := by omega
          simp [e, Fin.prod_univ_two, h2', h6', sq]
      rw [hprod]; ring
    simp_rw [hpt, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl (fun i1 _ => ?_)
    rw [sum_comm]
    refine sum_congr rfl (fun i2 _ => ?_)
    rw [sum_comm]
    refine sum_congr rfl (fun g _ => ?_)
    unfold moment
    rw [mul_sum]
    refine sum_congr rfl (fun u _ => by ring)
  rw [hexp S p X, hexp T q Y, hmom]

theorem _root_.solution {I T : Type} [Fintype I] [DecidableEq I] [Fintype T]
    (k : ℕ) (hk : 2 ≤ k) {l b : I → ℝ} {L : ℝ} {q : T → ℝ} {Y : T → I → ℝ}
    (h : Gram.Optimal k l b L q Y) :
    ∃ (q' : Sym I (2*k) → ℝ) (Y' : Sym I (2*k) → I → ℝ), Gram.Optimal k l b L q' Y' := by
  classical
  rcases h with ⟨hb, hdot, hc, hfits, henergy, hopt⟩
  have hTne : Nonempty T := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have := hc.mass
    simp at this
  obtain ⟨t0⟩ := hTne
  let v : T → Sym I (2 * k) → ℝ := fun t σ => symFeature (Y t) σ
  obtain ⟨S', w', _, hcard, hw', hsumv⟩ :=
    conic_caratheodory v univ q (fun t _ => hc.weights t)
  -- Embed S' into Sym I (2*k)
  have hcard_eq : Fintype.card S' ≤ Fintype.card (Sym I (2 * k)) := by
    rw [Fintype.card_coe]; exact hcard
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard_eq
  let q' : Sym I (2 * k) → ℝ := fun σ =>
    if h : ∃ s : S', emb s = σ then w' (Classical.choose h).1 else 0
  let Y' : Sym I (2 * k) → I → ℝ := fun σ =>
    if h : ∃ s : S', emb s = σ then Y (Classical.choose h).1 else Y t0
  have hq'_nonneg : ∀ σ, 0 ≤ q' σ := by
    intro σ; dsimp [q']
    split_ifs with h
    · exact hw' _ (Classical.choose h).2
    · exact le_rfl
  have hlevel' : ∀ σ, rad b (Y' σ) = 1 := by
    intro σ; dsimp [Y']
    split_ifs with h
    · exact hc.level _
    · exact hc.level t0
  have hmom_eq : moment (2 * k) q' Y' = moment (2 * k) q Y := by
    ext f
    unfold moment
    simp_rw [feature_eq_symFeature]
    set σ0 := funToSym f
    have hlhs : ∑ σ : Sym I (2 * k), q' σ * symFeature (Y' σ) σ0 =
        ∑ t ∈ S', w' t * v t σ0 := by
      have hsub : (Finset.univ : Finset S').image (fun s : S' => emb s) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image (fun a _ b _ h => emb.injective h), ← Finset.sum_coe_sort S' (fun t => w' t * v t σ0)]
        refine sum_congr rfl (fun s _ => ?_)
        have hex : ∃ s' : S', emb s' = emb s := ⟨s, rfl⟩
        have hch : Classical.choose hex = s := emb.injective (Classical.choose_spec hex)
        dsimp [q', Y', v]
        rw [dif_pos hex, dif_pos hex, hch]
      · intro σ _ hnot
        have hno : ¬ ∃ s : S', emb s = σ := by
          rintro ⟨s, rfl⟩
          exact hnot (Finset.mem_image_of_mem _ (Finset.mem_univ s))
        dsimp [q']
        rw [dif_neg hno, zero_mul]
    have hsum_at : ∑ t ∈ S', w' t * v t σ0 = ∑ t : T, q t * v t σ0 := by
      have := congrFun hsumv σ0
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    rw [hlhs, hsum_at]
  have hmass' : ∑ σ : Sym I (2 * k), q' σ = 1 := by
    have h1 := sum_rad_pow_of_moment_eq (b := b) hmom_eq
    simp_rw [hlevel', hc.level, one_pow, mul_one] at h1
    rw [h1, hc.mass]
  have hpoly' : ∀ x, form (2 * k) q' Y' x = L * rad b x ^ k := by
    intro x
    rw [form_eq_sum_moment, hmom_eq, ← form_eq_sum_moment]
    exact hc.polynomial x
  have hform2' : ∀ x, form 2 q' Y' x = rad l x := by
    intro x
    have h1 := form2_rad_pow_of_moment_eq (by omega : 1 ≤ k) (b := b) hmom_eq x
    simp_rw [hlevel', hc.level, one_pow, mul_one] at h1
    change form 2 q' Y' x = form 2 q Y x at h1
    rw [h1]
    exact hfits.2.2 x
  have henergy' : energy (2 * k) q' Y' = L := by
    unfold energy
    simp_rw [hpoly', hlevel', one_pow, mul_one, ← sum_mul, hmass', one_mul]
  refine ⟨q', Y', hb, hdot, ⟨hmass', hq'_nonneg, hlevel', hpoly', hc.positive, hc.radius⟩,
    ⟨hq'_nonneg, hmass', hform2'⟩, henergy', ?_⟩
  intro A _ p X hFp
  have h0 := hopt A p X hFp
  have hgap : gap (2 * k) p X q' Y' = gap (2 * k) p X q Y := by unfold gap; rw [hmom_eq]
  rw [hmom_eq, hgap]
  exact h0
