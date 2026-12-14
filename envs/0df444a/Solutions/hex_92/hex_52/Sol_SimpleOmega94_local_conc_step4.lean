-- Prove2me | solution 1 for SimpleOmega94.local_conc_step4
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T18:05:40.841962+00:00
-- url     : https://prove2.me/submissions/9f529734-3804-456b-b7d9-415ad531ac7e

import Definitions.hex_0c.hex_9c.Def_SimpleOmega94_CauchyPairing
import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Theorems.hex_1b.hex_b9.Thm_SimpleOmega94_local_conc_step1
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false

noncomputable section

open BigOperators
open scoped Classical

namespace SimpleOmega94.LocalConcStep4

/-! ## Section 1: Graph `walkReach` properties & 1-step Linial `q^2`-coloring reduction (4a) -/

private def walkReachOf {numHost : ℕ} (adj : Fin numHost → Fin numHost → Bool) :
    ℕ → Fin numHost → Fin numHost → Prop :=
  Nat.rec (fun u v => u = v)
    (fun _ prev u v => prev u v ∨ ∃ w, prev u w ∧ adj w v = true)

private lemma walkReachOf_zero {numHost : ℕ} (adj : Fin numHost → Fin numHost → Bool)
    (u v : Fin numHost) : walkReachOf adj 0 u v ↔ u = v := Iff.rfl

private lemma walkReachOf_succ {numHost : ℕ} (adj : Fin numHost → Fin numHost → Bool)
    (k : ℕ) (u v : Fin numHost) :
    walkReachOf adj (k + 1) u v ↔
      walkReachOf adj k u v ∨ ∃ w, walkReachOf adj k u w ∧ adj w v = true := Iff.rfl

private lemma walkReachOf_refl {numHost : ℕ} (adj : Fin numHost → Fin numHost → Bool) :
    ∀ (k : ℕ) (u : Fin numHost), walkReachOf adj k u u
  | 0, _ => rfl
  | k + 1, u => Or.inl (walkReachOf_refl adj k u)

private lemma walkReachOf_mono {numHost : ℕ} (adj : Fin numHost → Fin numHost → Bool)
    {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) {u v : Fin numHost} (h : walkReachOf adj k₁ u v) :
    walkReachOf adj k₂ u v := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

private lemma walkReachOf_trans {numHost : ℕ} (adj : Fin numHost → Fin numHost → Bool)
    {k₁ k₂ : ℕ} {u v w : Fin numHost}
    (h1 : walkReachOf adj k₁ u v) (h2 : walkReachOf adj k₂ v w) :
    walkReachOf adj (k₁ + k₂) u w := by
  induction k₂ generalizing w with
  | zero =>
    rw [walkReachOf_zero] at h2; subst h2; simpa using h1
  | succ k ih =>
    rcases h2 with hprev | ⟨x, hx, hadj⟩
    · exact Or.inl (ih hprev)
    · exact Or.inr ⟨x, ih hx, hadj⟩

private lemma walkReachOf_symm {numHost : ℕ} (adj : Fin numHost → Fin numHost → Bool)
    (hsym : ∀ u v, adj u v = adj v u) :
    ∀ (k : ℕ) {u v : Fin numHost}, walkReachOf adj k u v → walkReachOf adj k v u
  | 0, _, _, h => h.symm
  | k + 1, u, v, h => by
    rcases h with hprev | ⟨w, hw, hadj⟩
    · exact Or.inl (walkReachOf_symm adj hsym k hprev)
    · have h1 : walkReachOf adj 1 v w := Or.inr ⟨v, rfl, by rw [hsym]; exact hadj⟩
      have h2 : walkReachOf adj k w u := walkReachOf_symm adj hsym k hw
      have ht := walkReachOf_trans adj h1 h2
      rwa [Nat.add_comm] at ht

private lemma walkReachOf_card_le {numHost g : ℕ} (adj : Fin numHost → Fin numHost → Bool)
    (hdeg : ∀ u, (Finset.univ.filter fun v => adj u v = true).card ≤ g) :
    ∀ (k : ℕ) (u : Fin numHost),
      (@Finset.filter (Fin numHost) (fun v => walkReachOf adj k u v) (Classical.decPred _)
        Finset.univ).card ≤ (g + 1) ^ k
  | 0, u => by
    have hsub : @Finset.filter (Fin numHost) (fun v => walkReachOf adj 0 u v) (Classical.decPred _)
        Finset.univ ⊆ {u} := fun v hv => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact Finset.mem_singleton.mpr hv.symm
    calc _ ≤ ({u} : Finset (Fin numHost)).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton u
      _ = (g + 1) ^ 0 := rfl
  | k + 1, u => by
    let S := @Finset.filter (Fin numHost) (fun v => walkReachOf adj k u v) (Classical.decPred _)
      Finset.univ
    let T := @Finset.filter (Fin numHost) (fun v => walkReachOf adj (k + 1) u v) (Classical.decPred _)
      Finset.univ
    have hsub : T ⊆ S ∪ S.biUnion (fun w => Finset.univ.filter fun v => adj w v = true) := by
      intro v hv
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rw [Finset.mem_union, Finset.mem_biUnion]
      rcases hv with hprev | ⟨w, hw, hadj⟩
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprev⟩)
      · exact Or.inr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩⟩
    have hcard_union : T.card ≤ S.card + S.card * g := by
      calc T.card
          ≤ (S ∪ S.biUnion (fun w => Finset.univ.filter fun v => adj w v = true)).card :=
            Finset.card_le_card hsub
        _ ≤ S.card + (S.biUnion (fun w => Finset.univ.filter fun v => adj w v = true)).card :=
            Finset.card_union_le _ _
        _ ≤ S.card + ∑ w ∈ S, (Finset.univ.filter fun v => adj w v = true).card :=
            Nat.add_le_add_left Finset.card_biUnion_le _
        _ ≤ S.card + ∑ _w ∈ S, g :=
            Nat.add_le_add_left (Finset.sum_le_sum fun w _ => hdeg w) _
        _ = S.card + S.card * g := by rw [Finset.sum_const, smul_eq_mul]
    have ih := walkReachOf_card_le adj hdeg k u
    calc T.card ≤ S.card * (g + 1) := by linarith
      _ ≤ (g + 1) ^ k * (g + 1) := Nat.mul_le_mul_right _ ih
      _ = (g + 1) ^ (k + 1) := by rw [pow_succ]

/-- Polynomial over `ZMod q` encoded by base-`q` digits of `c` of length `≤ d_poly + 1`. -/
private def digitPoly (q d_poly c : ℕ) : Polynomial (ZMod q) :=
  ∑ i : Fin (d_poly + 1), Polynomial.C (((c / q ^ i.1) % q : ℕ) : ZMod q) * Polynomial.X ^ i.1

private lemma digitPoly_natDegree_le (q d_poly c : ℕ) :
    (digitPoly q d_poly c).natDegree ≤ d_poly := by
  unfold digitPoly
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun i _ => ?_⟩
  refine le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) ?_
  exact Nat.lt_succ_iff.mp i.2

private lemma digitPoly_coeff (q d_poly c : ℕ) (i : Fin (d_poly + 1)) :
    (digitPoly q d_poly c).coeff i.1 = (((c / q ^ i.1) % q : ℕ) : ZMod q) := by
  unfold digitPoly
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [Polynomial.coeff_C_mul_X_pow, if_neg (Fin.val_ne_of_ne hji.symm)]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma nat_eq_of_base_digits {q : ℕ} (hq : 1 < q) :
    ∀ (k a b : ℕ), a < q ^ k → b < q ^ k →
      (∀ i < k, (a / q ^ i) % q = (b / q ^ i) % q) → a = b
  | 0, a, b, ha, hb, _ => by simp at ha hb; omega
  | k + 1, a, b, ha, hb, hdig => by
    have hqpos : 0 < q := by omega
    have h0 : a % q = b % q := by simpa using hdig 0 (Nat.succ_pos k)
    have ha' : a / q < q ^ k := (Nat.div_lt_iff_lt_mul hqpos).mpr (by rwa [pow_succ] at ha)
    have hb' : b / q < q ^ k := (Nat.div_lt_iff_lt_mul hqpos).mpr (by rwa [pow_succ] at hb)
    have hdiv_eq : a / q = b / q := nat_eq_of_base_digits hq k (a / q) (b / q) ha' hb' (fun i hi => by
      have h1 := hdig (i + 1) (Nat.succ_lt_succ hi)
      rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at h1)
    rw [← Nat.div_add_mod a q, ← Nat.div_add_mod b q, hdiv_eq, h0]

private lemma digitPoly_injective {q : ℕ} (hq : 1 < q) (d_poly : ℕ) {a b : ℕ}
    (ha : a < q ^ (d_poly + 1)) (hb : b < q ^ (d_poly + 1))
    (heq : digitPoly q d_poly a = digitPoly q d_poly b) : a = b := by
  have : NeZero q := ⟨by omega⟩
  apply nat_eq_of_base_digits hq (d_poly + 1) a b ha hb
  intro i hi
  have hc := congrArg (fun P => P.coeff i) heq
  rw [digitPoly_coeff q d_poly a ⟨i, hi⟩, digitPoly_coeff q d_poly b ⟨i, hi⟩] at hc
  have hlt_a : (a / q ^ i) % q < q := Nat.mod_lt _ (by omega)
  have hlt_b : (b / q ^ i) % q < q := Nat.mod_lt _ (by omega)
  have hval := congrArg ZMod.val hc
  rw [ZMod.val_natCast_of_lt hlt_a, ZMod.val_natCast_of_lt hlt_b] at hval
  exact hval

private lemma part4a_linial_coloring (g R_rad C_D_0 : ℕ)
    (_hg : 1 ≤ g) (hR : 1 ≤ R_rad) (_hC0 : 1 ≤ C_D_0) :
    ∃ (q C_D : ℕ)
      (linialColor : ∀ (numCols : ℕ), numCols ≤ C_D →
        Fin numCols → (Fin numCols → Bool) → Fin (q ^ 2)),
      Nat.Prime q ∧ 1 ≤ q ∧ C_D_0 ≤ C_D ∧
      (g + 1) ^ (2 * R_rad) + 1 ≤ C_D ∧
      (q ^ 2 + 2) * R_rad ≤ C_D ∧
      ∀ (numHost numCols : ℕ) (hnc : numCols ≤ C_D)
        (adj : Fin numHost → Fin numHost → Bool),
        (∀ u v, adj u v = adj v u) →
        (∀ u, adj u u = false) →
        (∀ u, (Finset.univ.filter fun v => adj u v = true).card ≤ g) →
        let walkReach : ℕ → Fin numHost → Fin numHost → Prop :=
          Nat.rec (fun u v => u = v)
            (fun _ prev u v => prev u v ∨ ∃ w, prev u w ∧ adj w v = true)
        (∀ (k : ℕ) (u : Fin numHost),
          (@Finset.filter (Fin numHost) (fun v => walkReach k u v) (Classical.decPred _)
            Finset.univ).card ≤ (g + 1) ^ k) ∧
        (∀ (k : ℕ) (u : Fin numHost), walkReach k u u) ∧
        (∀ (k₁ k₂ : ℕ) (u v : Fin numHost), k₁ ≤ k₂ → walkReach k₁ u v → walkReach k₂ u v) ∧
        (∀ (k₁ k₂ : ℕ) (u v w : Fin numHost), walkReach k₁ u v → walkReach k₂ v w → walkReach (k₁ + k₂) u w) ∧
        (∀ (k : ℕ) (u v : Fin numHost), walkReach k u v → walkReach k v u) ∧
        ∀ (col : Fin numHost → Fin numCols),
          (∀ u v, u ≠ v → walkReach (2 * R_rad) u v → col u ≠ col v) →
          let col' : Fin numHost → Fin (q ^ 2) := fun h =>
            linialColor numCols hnc (col h)
              (fun c => @decide (∃ h' : Fin numHost, walkReach (2 * R_rad) h h' ∧ col h' = c)
                (Classical.propDecidable _))
          ∀ u v, u ≠ v → walkReach (2 * R_rad) u v → col' u ≠ col' v := by
  let Δ_G : ℕ := (g + 1) ^ (2 * R_rad)
  let d_poly : ℕ := Nat.log 2 C_D_0 + 10
  let q_lo : ℕ := max (d_poly * Δ_G + 1) (2 * R_rad + 10)
  obtain ⟨q, hq_prime, hq_gt, _⟩ := Nat.exists_prime_lt_and_le_two_mul q_lo (by omega)
  have hq_pos : 1 ≤ q := hq_prime.one_le
  have hq_gt1 : 1 < q := hq_prime.one_lt
  have : Fact (Nat.Prime q) := ⟨hq_prime⟩
  let C_D : ℕ := max (max C_D_0 (Δ_G + 1)) ((q ^ 2 + 2) * R_rad)
  have hCD_lt_qpow : C_D ≤ q ^ (d_poly + 1) := by
    have h1 : C_D_0 ≤ q ^ (d_poly + 1) := by
      have hlog : C_D_0 < 2 ^ (Nat.log 2 C_D_0 + 1) := Nat.lt_pow_succ_log_self (by omega) C_D_0
      have hle1 : 2 ^ (Nat.log 2 C_D_0 + 1) ≤ 2 ^ (d_poly + 1) :=
        Nat.pow_le_pow_right (by omega) (by dsimp only [d_poly]; omega)
      have hle2 : 2 ^ (d_poly + 1) ≤ q ^ (d_poly + 1) := Nat.pow_le_pow_left hq_prime.two_le _
      omega
    have h2 : Δ_G + 1 ≤ q ^ (d_poly + 1) := by
      have hdp : 1 ≤ d_poly := by dsimp only [d_poly]; omega
      have hle_d : Δ_G ≤ d_poly * Δ_G := Nat.le_mul_of_pos_left Δ_G hdp
      have hq_lo1 : d_poly * Δ_G + 1 ≤ q_lo := le_max_left _ _
      have hq1 : Δ_G + 1 ≤ q := by omega
      calc Δ_G + 1 ≤ q ^ 1 := by simpa using hq1
        _ ≤ q ^ (d_poly + 1) := Nat.pow_le_pow_right hq_pos (by omega)
    have h3 : (q ^ 2 + 2) * R_rad ≤ q ^ (d_poly + 1) := by
      have hqR : 2 * R_rad + 10 ≤ q := by dsimp only [q_lo] at hq_gt; omega
      have hq3 : (q ^ 2 + 2) * R_rad ≤ q ^ 3 := by nlinarith
      have hpow : q ^ 3 ≤ q ^ (d_poly + 1) := Nat.pow_le_pow_right hq_pos (by dsimp only [d_poly]; omega)
      exact le_trans hq3 hpow
    exact max_le (max_le h1 h2) h3
  let linialColor : ∀ (numCols : ℕ), numCols ≤ C_D →
      Fin numCols → (Fin numCols → Bool) → Fin (q ^ 2) :=
    fun numCols _ c_self nbrPresent =>
      let goodX (x : Fin q) : Prop :=
        ∀ c' : Fin numCols, c' ≠ c_self → nbrPresent c' = true →
          (digitPoly q d_poly c_self.1).eval (x.1 : ZMod q) ≠
          (digitPoly q d_poly c'.1).eval (x.1 : ZMod q)
      let x_pick : Fin q :=
        if hex : ∃ x : Fin q, goodX x then Classical.choose hex else ⟨0, hq_pos⟩
      let y_val : ℕ := ((digitPoly q d_poly c_self.1).eval (x_pick.1 : ZMod q)).val
      ⟨x_pick.1 * q + y_val, by
        have hx := x_pick.2
        have hy : y_val < q := ZMod.val_lt _
        calc x_pick.1 * q + y_val < x_pick.1 * q + q := by omega
          _ = (x_pick.1 + 1) * q := by ring
          _ ≤ q * q := Nat.mul_le_mul_right q hx
          _ = q ^ 2 := by ring⟩
  refine ⟨q, C_D, linialColor, hq_prime, hq_pos,
    le_trans (le_max_left _ _) (le_max_left _ _),
    le_trans (le_max_right _ _) (le_max_left _ _),
    le_max_right _ _, ?_⟩
  intro numHost numCols hnc adj hsym hirr hdeg
  refine ⟨walkReachOf_card_le adj hdeg, walkReachOf_refl adj,
    fun _ _ _ _ hle h => walkReachOf_mono adj hle h,
    fun _ _ _ _ _ h1 h2 => walkReachOf_trans adj h1 h2,
    fun k _ _ h => walkReachOf_symm adj hsym k h, ?_⟩
  intro col hcol_prop col' u v huv hreach
  -- Show `goodX` has a witness at `u`!
  let nbr_u : Fin numCols → Bool := fun c =>
    @decide (∃ h' : Fin numHost, walkReachOf adj (2 * R_rad) u h' ∧ col h' = c)
      (Classical.propDecidable _)
  let S_other : Finset (Fin numCols) :=
    Finset.univ.filter fun c' => c' ≠ col u ∧ nbr_u c' = true
  have hS_card : S_other.card ≤ Δ_G := by
    let ball_u := @Finset.filter (Fin numHost) (fun h' => walkReachOf adj (2 * R_rad) u h')
      (Classical.decPred _) Finset.univ
    have hsub : S_other ⊆ ball_u.image col := by
      intro c' hc'
      simp only [S_other, Finset.mem_filter, Finset.mem_univ, true_and] at hc'
      have hex : ∃ h' : Fin numHost, walkReachOf adj (2 * R_rad) u h' ∧ col h' = c' :=
        @of_decide_eq_true _ (Classical.propDecidable _) hc'.2
      obtain ⟨h', hh', rfl⟩ := hex
      exact Finset.mem_image.mpr ⟨h', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh'⟩, rfl⟩
    calc S_other.card ≤ (ball_u.image col).card := Finset.card_le_card hsub
      _ ≤ ball_u.card := Finset.card_image_le
      _ ≤ Δ_G := walkReachOf_card_le adj hdeg (2 * R_rad) u
  have hex_u : ∃ x : Fin q, ∀ c' : Fin numCols, c' ≠ col u → nbr_u c' = true →
      (digitPoly q d_poly (col u).1).eval (x.1 : ZMod q) ≠
      (digitPoly q d_poly c'.1).eval (x.1 : ZMod q) := by
    let badX : Finset (Fin q) := S_other.biUnion fun c' =>
      Finset.univ.filter fun x : Fin q =>
        (digitPoly q d_poly (col u).1).eval (x.1 : ZMod q) =
        (digitPoly q d_poly c'.1).eval (x.1 : ZMod q)
    have hbad_le : badX.card ≤ S_other.card * d_poly := by
      calc badX.card
          ≤ ∑ c' ∈ S_other, (Finset.univ.filter fun x : Fin q =>
              (digitPoly q d_poly (col u).1).eval (x.1 : ZMod q) =
              (digitPoly q d_poly c'.1).eval (x.1 : ZMod q)).card := Finset.card_biUnion_le
        _ ≤ ∑ _c' ∈ S_other, d_poly := by
            refine Finset.sum_le_sum fun c' hc' => ?_
            have hne_c : c' ≠ col u := (Finset.mem_filter.mp hc').2.1
            let P_diff : Polynomial (ZMod q) :=
              digitPoly q d_poly (col u).1 - digitPoly q d_poly c'.1
            have hP_ne : P_diff ≠ 0 := by
              intro h0
              have heq_p : digitPoly q d_poly (col u).1 = digitPoly q d_poly c'.1 := sub_eq_zero.mp h0
              have hval := digitPoly_injective hq_gt1 d_poly
                (lt_of_lt_of_le (lt_of_lt_of_le (col u).2 hnc) hCD_lt_qpow)
                (lt_of_lt_of_le (lt_of_lt_of_le c'.2 hnc) hCD_lt_qpow) heq_p
              exact hne_c (Fin.ext hval.symm)
            have hdeg_P : P_diff.natDegree ≤ d_poly :=
              le_trans (Polynomial.natDegree_sub_le _ _)
                (max_le (digitPoly_natDegree_le q d_poly _) (digitPoly_natDegree_le q d_poly _))
            let castZ : Fin q → ZMod q := fun x => (x.1 : ZMod q)
            have hcast_inj : Function.Injective castZ := fun x y h => by
              have hval := congrArg ZMod.val h
              rw [ZMod.val_natCast_of_lt x.2, ZMod.val_natCast_of_lt y.2] at hval
              exact Fin.ext hval
            let roots_u := Finset.univ.filter fun x : Fin q =>
              (digitPoly q d_poly (col u).1).eval (x.1 : ZMod q) =
              (digitPoly q d_poly c'.1).eval (x.1 : ZMod q)
            have hsub_r : roots_u.image castZ ⊆ P_diff.roots.toFinset := by
              intro z hz
              obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
              rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def,
                Polynomial.eval_sub]
              exact sub_eq_zero.mpr (Finset.mem_filter.mp hx).2
            calc roots_u.card = (roots_u.image castZ).card :=
                  (Finset.card_image_of_injective _ hcast_inj).symm
              _ ≤ P_diff.roots.toFinset.card := Finset.card_le_card hsub_r
              _ ≤ P_diff.roots.card := Multiset.toFinset_card_le _
              _ ≤ P_diff.natDegree := Polynomial.card_roots' P_diff
              _ ≤ d_poly := hdeg_P
        _ = S_other.card * d_poly := by rw [Finset.sum_const, smul_eq_mul]
    have hlt_q : badX.card < (Finset.univ : Finset (Fin q)).card := by
      rw [Finset.card_fin]
      have hq1 : d_poly * Δ_G + 1 ≤ q := by dsimp only [q_lo] at hq_gt; omega
      have hmul : S_other.card * d_poly ≤ Δ_G * d_poly := Nat.mul_le_mul_right _ hS_card
      nlinarith
    obtain ⟨x, _, hx_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_q
    refine ⟨x, fun c' hne hnb heq => hx_not ?_⟩
    exact Finset.mem_biUnion.mpr ⟨c', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hnb⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩⟩
  -- Deduce `col' u ≠ col' v`!
  intro hcol'_eq
  have hval_eq := congrArg Fin.val hcol'_eq
  have hhex_u : ∃ x : Fin q, ∀ c' : Fin numCols, c' ≠ col u →
      (@decide (∃ h' : Fin numHost,
        Nat.rec (motive := fun _ => Fin numHost → Fin numHost → Prop)
          (fun u v => u = v) (fun _ prev u v => prev u v ∨ ∃ w, prev u w ∧ adj w v = true)
          (2 * R_rad) u h' ∧ col h' = c') (Classical.propDecidable _)) = true →
      (digitPoly q d_poly (col u).1).eval (x.1 : ZMod q) ≠
      (digitPoly q d_poly c'.1).eval (x.1 : ZMod q) := hex_u
  dsimp only [col', linialColor] at hval_eq
  rw [dif_pos hhex_u] at hval_eq
  set xu : Fin q := Classical.choose hhex_u
  have hxu_good := Classical.choose_spec hhex_u
  set xv : Fin q :=
    if hex : ∃ x : Fin q, ∀ c' : Fin numCols, c' ≠ col v →
        (@decide (∃ h' : Fin numHost,
          Nat.rec (motive := fun _ => Fin numHost → Fin numHost → Prop)
            (fun u v => u = v) (fun _ prev u v => prev u v ∨ ∃ w, prev u w ∧ adj w v = true)
            (2 * R_rad) v h' ∧ col h' = c') (Classical.propDecidable _)) = true →
        (digitPoly q d_poly (col v).1).eval (x.1 : ZMod q) ≠
        (digitPoly q d_poly c'.1).eval (x.1 : ZMod q)
    then Classical.choose hex else ⟨0, hq_pos⟩
  have hyu_lt : ((digitPoly q d_poly (col u).1).eval (xu.1 : ZMod q)).val < q := ZMod.val_lt _
  have hyv_lt : ((digitPoly q d_poly (col v).1).eval (xv.1 : ZMod q)).val < q := ZMod.val_lt _
  have hdiv_eq : xu.1 = xv.1 := by
    have h1 := congrArg (· / q) hval_eq
    rw [mul_comm xu.1 q, mul_comm xv.1 q, Nat.mul_add_div hq_pos, Nat.mul_add_div hq_pos,
        Nat.div_eq_of_lt hyu_lt, Nat.div_eq_of_lt hyv_lt, add_zero, add_zero] at h1
    exact h1
  have hmod_eq : ((digitPoly q d_poly (col u).1).eval (xu.1 : ZMod q)).val =
      ((digitPoly q d_poly (col v).1).eval (xv.1 : ZMod q)).val := by
    have h1 := congrArg (· % q) hval_eq
    rw [mul_comm xu.1 q, mul_comm xv.1 q, Nat.mul_add_mod, Nat.mul_add_mod,
        Nat.mod_eq_of_lt hyu_lt, Nat.mod_eq_of_lt hyv_lt] at h1
    exact h1
  have hxv_eq : xv = xu := Fin.ext hdiv_eq.symm
  rw [hxv_eq] at hmod_eq
  have hev_eq : (digitPoly q d_poly (col u).1).eval (xu.1 : ZMod q) =
      (digitPoly q d_poly (col v).1).eval (xu.1 : ZMod q) :=
    ZMod.val_injective q hmod_eq
  have hne_col : col v ≠ col u := (hcol_prop u v huv hreach).symm
  have hnb_v : (@decide (∃ h' : Fin numHost,
      Nat.rec (motive := fun _ => Fin numHost → Fin numHost → Prop)
        (fun u v => u = v) (fun _ prev u v => prev u v ∨ ∃ w, prev u w ∧ adj w v = true)
        (2 * R_rad) u h' ∧ col h' = col v) (Classical.propDecidable _)) = true :=
    @decide_eq_true _ (Classical.propDecidable _) ⟨v, hreach, rfl⟩
  exact hxu_good (col v) hne_col hnb_v hev_eq

/-! ## Section 2: Canonical bundled output network builder (4b) -/

/-- Exact prefix-sum decomposition of `p < ∑ i : Fin N, w i` into a unique `(i, j)` with `j < w i`. -/
private lemma fin_prefix_sum_unique {N : ℕ} (w : Fin N → ℕ) (p : ℕ) (hp : p < ∑ i : Fin N, w i) :
    ∃! ij : Σ i : Fin N, Fin (w i),
      p = (∑ i' ∈ Finset.univ.filter (fun i' : Fin N => i'.1 < ij.1.1), w i') + ij.2.1 := by
  have hex : ∃ i : Fin N,
      (∑ i' ∈ Finset.univ.filter (fun i' : Fin N => i'.1 < i.1), w i') ≤ p ∧
      p < (∑ i' ∈ Finset.univ.filter (fun i' : Fin N => i'.1 < i.1), w i') + w i := by
    induction N with
    | zero => simp at hp
    | succ N ih =>
      rw [Fin.sum_univ_castSucc] at hp
      by_cases hlt : p < ∑ i : Fin N, w i.castSucc
      · obtain ⟨i, hlo, hhi⟩ := ih (fun i => w i.castSucc) hlt
        refine ⟨i.castSucc, ?_, ?_⟩
        · have heq : (Finset.univ.filter fun i' : Fin (N + 1) => i'.1 < i.castSucc.1) =
              (Finset.univ.filter fun i' : Fin N => i'.1 < i.1).image Fin.castSucc := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            cases x using Fin.lastCases with
            | last =>
              simp only [Fin.val_last, Fin.val_castSucc]
              constructor
              · omega
              · rintro ⟨a, _, ha⟩; exact ((Fin.castSucc_lt_last a).ne ha).elim
            | cast y =>
              simp only [Fin.val_castSucc]
              exact ⟨fun h => ⟨y, h, rfl⟩, fun ⟨a, ha, hya⟩ => by
                have := Fin.castSucc_injective N hya; subst this; exact ha⟩
          rw [heq, Finset.sum_image (fun _ _ _ _ h => Fin.castSucc_injective N h)]; exact hlo
        · have heq : (Finset.univ.filter fun i' : Fin (N + 1) => i'.1 < i.castSucc.1) =
              (Finset.univ.filter fun i' : Fin N => i'.1 < i.1).image Fin.castSucc := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            cases x using Fin.lastCases with
            | last =>
              simp only [Fin.val_last, Fin.val_castSucc]
              constructor
              · omega
              · rintro ⟨a, _, ha⟩; exact ((Fin.castSucc_lt_last a).ne ha).elim
            | cast y =>
              simp only [Fin.val_castSucc]
              exact ⟨fun h => ⟨y, h, rfl⟩, fun ⟨a, ha, hya⟩ => by
                have := Fin.castSucc_injective N hya; subst this; exact ha⟩
          rw [heq, Finset.sum_image (fun _ _ _ _ h => Fin.castSucc_injective N h)]; exact hhi
      · refine ⟨Fin.last N, ?_, ?_⟩
        · have heq : (Finset.univ.filter fun i' : Fin (N + 1) => i'.1 < (Fin.last N).1) =
              Finset.univ.image Fin.castSucc := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            cases x using Fin.lastCases with
            | last => simp
            | cast y => simp
          rw [heq, Finset.sum_image (fun _ _ _ _ h => Fin.castSucc_injective N h)]; omega
        · have heq : (Finset.univ.filter fun i' : Fin (N + 1) => i'.1 < (Fin.last N).1) =
              Finset.univ.image Fin.castSucc := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            cases x using Fin.lastCases with
            | last => simp
            | cast y => simp
          rw [heq, Finset.sum_image (fun _ _ _ _ h => Fin.castSucc_injective N h)]; omega
  obtain ⟨i, hlo, hhi⟩ := hex
  refine ⟨⟨i, ⟨p - ∑ i' ∈ Finset.univ.filter (fun i' : Fin N => i'.1 < i.1), w i', by omega⟩⟩,
    by dsimp; omega, ?_⟩
  rintro ⟨i₂, j₂⟩ hp2
  dsimp at hp2
  have hi_eq : i₂ = i := by
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hsub : insert i₂ (Finset.univ.filter fun i' : Fin N => i'.1 < i₂.1) ⊆
          Finset.univ.filter fun i' : Fin N => i'.1 < i.1 := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rcases hx with rfl | hx <;> omega
      have hnot : i₂ ∉ Finset.univ.filter (fun i' : Fin N => i'.1 < i₂.1) := by simp
      have hle := Finset.sum_le_sum_of_subset (f := w) hsub
      rw [Finset.sum_insert hnot] at hle
      have := j₂.2; omega
    · have hsub : insert i (Finset.univ.filter fun i' : Fin N => i'.1 < i.1) ⊆
          Finset.univ.filter fun i' : Fin N => i'.1 < i₂.1 := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rcases hx with rfl | hx <;> omega
      have hnot : i ∉ Finset.univ.filter (fun i' : Fin N => i'.1 < i.1) := by simp
      have hle := Finset.sum_le_sum_of_subset (f := w) hsub
      rw [Finset.sum_insert hnot] at hle
      omega
  subst hi_eq
  exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega)))

private lemma part4b_canonical_net
    (numHost numCols D_c nExt : ℕ) (hDc : 1 ≤ D_c)
    (adj : Fin numHost → Fin numHost → Bool)
    (hsym : ∀ u v, adj u v = adj v u) (_hirr : ∀ u, adj u u = false)
    (col : Fin numHost → Fin numCols)
    (hcol2 : ∀ u v, u ≠ v →
      (adj u v = true ∨ ∃ w, adj u w = true ∧ adj w v = true) → col u ≠ col v)
    (occ : Fin numHost → Fin D_c → Bool)
    (isFrz : Fin numHost → Fin D_c → Bool)
    (extCnt : Fin numHost → Fin D_c → ℕ)
    (extBit : ∀ h s, Fin (extCnt h s) → Fin nExt)
    (nbrBW : Fin numHost → Fin D_c → Fin numCols × Fin D_c → ℕ)
    (hext_inj : ∀ h₁ s₁ p₁ h₂ s₂ p₂,
      occ h₁ s₁ = true → occ h₂ s₂ = true →
      extBit h₁ s₁ p₁ = extBit h₂ s₂ p₂ →
      h₁ = h₂ ∧ s₁ = s₂ ∧ p₁.1 = p₂.1)
    (hno_self : ∀ h s, occ h s = true → nbrBW h s (col h, s) = 0)
    (hnbr_sym : ∀ h s c' s', occ h s = true → 0 < nbrBW h s (c', s') →
      ∃ h' : Fin numHost, (h' = h ∨ adj h h' = true) ∧ col h' = c' ∧
        occ h' s' = true ∧ nbrBW h' s' (col h, s) = nbrBW h s (c', s')) :
    ∃ (outNumVerts outNumIntEdges outNumBundles : ℕ)
      (outDeg : Fin outNumVerts → ℕ)
      (outWire : ∀ v : Fin outNumVerts, Fin (outDeg v) → Fin outNumIntEdges ⊕ Fin nExt)
      (_outInt : ∀ e : Fin outNumIntEdges,
        (Finset.univ.filter fun vp : Σ v : Fin outNumVerts, Fin (outDeg v) =>
          outWire vp.1 vp.2 = Sum.inl e).card ≤ 2)
      (_outExt : ∀ b : Fin nExt,
        (Finset.univ.filter fun vp : Σ v : Fin outNumVerts, Fin (outDeg v) =>
          outWire vp.1 vp.2 = Sum.inr b).card ≤ 1)
      (outSlot : Fin outNumVerts → Fin numHost × Fin D_c)
      (outFrozen : Fin outNumVerts → Bool)
      (outBundle : Fin outNumIntEdges → Fin outNumBundles)
      (edgeEquiv :
        Fin outNumIntEdges ≃
          Σ p : Fin outNumVerts × Fin outNumVerts,
            Fin (if p.1.1 < p.2.1 ∧
                    ((outSlot p.1).1 = (outSlot p.2).1 ∨
                      adj (outSlot p.1).1 (outSlot p.2).1 = true)
                 then nbrBW (outSlot p.1).1 (outSlot p.1).2
                   (col (outSlot p.2).1, (outSlot p.2).2)
                 else 0)),
      Function.Injective outSlot ∧
      (∀ h s, occ h s = false → ∀ v : Fin outNumVerts, outSlot v ≠ (h, s)) ∧
      (∀ h s, occ h s = true →
        ∃ v : Fin outNumVerts,
          outSlot v = (h, s) ∧
          outFrozen v = isFrz h s ∧
          outDeg v = extCnt h s + ∑ cs : Fin numCols × Fin D_c, nbrBW h s cs ∧
          (∀ p : Fin (outDeg v), p.1 < extCnt h s ↔ ∃ b, outWire v p = Sum.inr b) ∧
          (∀ (p : Fin (outDeg v)) (hp : p.1 < extCnt h s),
            outWire v p = Sum.inr (extBit h s ⟨p.1, hp⟩))) ∧
      (∀ (h : Fin numHost) (s : Fin D_c) (v : Fin outNumVerts)
          (c' : Fin numCols) (s' : Fin D_c) (h' : Fin numHost) (v' : Fin outNumVerts),
        outSlot v = (h, s) → (h' = h ∨ adj h h' = true) → col h' = c' →
        outSlot v' = (h', s') → v' ≠ v →
        (Finset.univ.filter (fun e : Fin outNumIntEdges =>
          (∃ p, outWire v p = Sum.inl e) ∧ (∃ q, outWire v' q = Sum.inl e))).card =
          nbrBW h s (c', s') ∧
        ∀ j : ℕ, j < nbrBW h s (c', s') →
          ∃ (e : Fin outNumIntEdges) (pv : Fin (outDeg v)) (pv' : Fin (outDeg v')),
            pv.1 = extCnt h s +
              (∑ cs' ∈ Finset.univ.filter (fun cs' : Fin numCols × Fin D_c =>
                cs'.1.1 * D_c + cs'.2.1 < c'.1 * D_c + s'.1),
                nbrBW h s cs') + j ∧
            pv'.1 = extCnt h' s' +
              (∑ cs' ∈ Finset.univ.filter (fun cs' : Fin numCols × Fin D_c =>
                cs'.1.1 * D_c + cs'.2.1 < (col h).1 * D_c + s.1),
                nbrBW h' s' cs') + j ∧
            outWire v pv = Sum.inl e ∧ outWire v' pv' = Sum.inl e ∧
            (v.1 < v'.1 → (edgeEquiv e).1 = (v, v') ∧ (edgeEquiv e).2.1 = j) ∧
            (v'.1 < v.1 → (edgeEquiv e).1 = (v', v) ∧ (edgeEquiv e).2.1 = j)) ∧
      (∀ v₁ p₁ v₂ p₂ e,
        outWire v₁ p₁ = Sum.inl e → outWire v₂ p₂ = Sum.inl e →
        (outSlot v₁).1 = (outSlot v₂).1 ∨ adj (outSlot v₁).1 (outSlot v₂).1 = true) ∧
      (∀ v₁ p₁ v₂ p₂ e,
        outWire v₁ p₁ = Sum.inl e → outWire v₂ p₂ = Sum.inl e →
        (⟨v₁, p₁⟩ : Σ v, Fin (outDeg v)) ≠ ⟨v₂, p₂⟩ → v₁ ≠ v₂) ∧
      (∀ v : Fin outNumVerts,
        (Finset.univ.filter fun b : Fin outNumBundles =>
          ∃ p e, outWire v p = Sum.inl e ∧ outBundle e = b).card =
        (Finset.univ.filter fun cs : Fin numCols × Fin D_c =>
          0 < nbrBW (outSlot v).1 (outSlot v).2 cs).card) ∧
      (∀ b : Fin outNumBundles,
        ∃ u v : Fin outNumVerts, u ≠ v ∧
          (∀ e : Fin outNumIntEdges, outBundle e = b →
            ∀ w p, outWire w p = Sum.inl e → w = u ∨ w = v) ∧
          (Finset.univ.filter fun e => outBundle e = b).card =
            nbrBW (outSlot u).1 (outSlot u).2 (col (outSlot v).1, (outSlot v).2) ∧
          0 < nbrBW (outSlot u).1 (outSlot u).2 (col (outSlot v).1, (outSlot v).2)) := by
  -- Helper: unique neighbor of `h` with color `c'`
  have hnbr_uniq : ∀ {h h₁ h₂ : Fin numHost},
      (h₁ = h ∨ adj h h₁ = true) → (h₂ = h ∨ adj h h₂ = true) → col h₁ = col h₂ → h₁ = h₂ := by
    intro h h₁ h₂ h1 h2 hc
    by_contra hne
    apply hcol2 h₁ h₂ hne _ hc
    rcases h1 with rfl | ha1 <;> rcases h2 with rfl | ha2
    · exact (hne rfl).elim
    · exact Or.inl ha2
    · exact Or.inl (by rw [hsym]; exact ha1)
    · exact Or.inr ⟨h, by rw [hsym]; exact ha1, ha2⟩
  -- Vertices = occupied `(h, s)` pairs
  let OccSub := { hs : Fin numHost × Fin D_c // occ hs.1 hs.2 = true }
  let outNumVerts : ℕ := Fintype.card OccSub
  let eVert : Fin outNumVerts ≃ OccSub := (Fintype.equivFin OccSub).symm
  let outSlot : Fin outNumVerts → Fin numHost × Fin D_c := fun v => (eVert v).1
  have houtSlot_inj : Function.Injective outSlot := Subtype.val_injective.comp eVert.injective
  have houtSlot_occ : ∀ v : Fin outNumVerts, occ (outSlot v).1 (outSlot v).2 = true :=
    fun v => (eVert v).2
  let outFrozen : Fin outNumVerts → Bool := fun v => isFrz (outSlot v).1 (outSlot v).2
  let outDeg : Fin outNumVerts → ℕ := fun v =>
    extCnt (outSlot v).1 (outSlot v).2 +
      ∑ cs : Fin numCols × Fin D_c, nbrBW (outSlot v).1 (outSlot v).2 cs
  -- Edges = ordered pairs `(u, v)` with `u < v`, adjacent/same host, and `j < nbrBW u v`
  let pairW : Fin outNumVerts × Fin outNumVerts → ℕ := fun p =>
    if p.1.1 < p.2.1 ∧
        ((outSlot p.1).1 = (outSlot p.2).1 ∨ adj (outSlot p.1).1 (outSlot p.2).1 = true)
    then nbrBW (outSlot p.1).1 (outSlot p.1).2 (col (outSlot p.2).1, (outSlot p.2).2)
    else 0
  let EdgeT := Σ p : Fin outNumVerts × Fin outNumVerts, Fin (pairW p)
  let outNumIntEdges : ℕ := Fintype.card EdgeT
  let edgeEquiv : Fin outNumIntEdges ≃ EdgeT := (Fintype.equivFin EdgeT).symm
  -- Bundles = pairs `p` with `0 < pairW p`
  let BundleT := { p : Fin outNumVerts × Fin outNumVerts // 0 < pairW p }
  let outNumBundles : ℕ := Fintype.card BundleT
  let bundleEquiv : Fin outNumBundles ≃ BundleT := (Fintype.equivFin BundleT).symm
  let outBundle : Fin outNumIntEdges → Fin outNumBundles := fun e =>
    bundleEquiv.symm ⟨(edgeEquiv e).1, Nat.lt_of_le_of_lt (Nat.zero_le _) (edgeEquiv e).2.2⟩
  -- Equivalence between `Fin numCols × Fin D_c` and `Fin (numCols * D_c)` respecting lex order!
  let csEquiv : Fin numCols × Fin D_c ≃ Fin (numCols * D_c) :=
    { toFun := fun cs => ⟨cs.1.1 * D_c + cs.2.1, by
        have h1 := cs.1.2; have h2 := cs.2.2
        calc cs.1.1 * D_c + cs.2.1 < cs.1.1 * D_c + D_c := by omega
          _ = (cs.1.1 + 1) * D_c := by ring
          _ ≤ numCols * D_c := Nat.mul_le_mul_right D_c h1⟩
      invFun := fun k => ⟨⟨k.1 / D_c, (Nat.div_lt_iff_lt_mul hDc).mpr k.2⟩, ⟨k.1 % D_c, Nat.mod_lt _ hDc⟩⟩
      left_inv := fun ⟨c, s⟩ => Prod.ext
        (Fin.ext (by dsimp; rw [mul_comm c.1 D_c, Nat.mul_add_div hDc, Nat.div_eq_of_lt s.2, add_zero]))
        (Fin.ext (by dsimp; rw [mul_comm c.1 D_c, Nat.mul_add_mod, Nat.mod_eq_of_lt s.2]))
      right_inv := fun k => Fin.ext (by dsimp; rw [mul_comm, Nat.div_add_mod]) }
  have hsum_lex : ∀ (f : Fin numCols × Fin D_c → ℕ) (cs : Fin numCols × Fin D_c),
      (∑ cs' ∈ Finset.univ.filter (fun cs' : Fin numCols × Fin D_c =>
        cs'.1.1 * D_c + cs'.2.1 < cs.1.1 * D_c + cs.2.1), f cs') =
      ∑ k' ∈ Finset.univ.filter (fun k' : Fin (numCols * D_c) => k'.1 < (csEquiv cs).1),
        f (csEquiv.symm k') := by
    intro f cs
    symm
    refine Finset.sum_bij (fun k' _ => csEquiv.symm k') ?_ ?_ ?_ ?_
    · intro k' hk'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk' ⊢
      calc (csEquiv.symm k').1.1 * D_c + (csEquiv.symm k').2.1
          = (csEquiv (csEquiv.symm k')).1 := rfl
        _ = k'.1 := congrArg Fin.val (Equiv.apply_symm_apply csEquiv k')
        _ < (csEquiv cs).1 := hk'
    · intro _ _ _ _ h; exact csEquiv.symm.injective h
    · intro cs' hcs'
      refine ⟨csEquiv cs', ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcs' ⊢
      exact hcs'
    · intro _ _; rfl
  -- Port decomposition for internal ports of `v`
  have hport_decomp : ∀ (v : Fin outNumVerts) (p : Fin (outDeg v)),
      extCnt (outSlot v).1 (outSlot v).2 ≤ p.1 →
      ∃! csj : Σ cs : Fin numCols × Fin D_c, Fin (nbrBW (outSlot v).1 (outSlot v).2 cs),
        p.1 = extCnt (outSlot v).1 (outSlot v).2 +
          (∑ cs' ∈ Finset.univ.filter (fun cs' : Fin numCols × Fin D_c =>
            cs'.1.1 * D_c + cs'.2.1 < csj.1.1.1 * D_c + csj.1.2.1),
            nbrBW (outSlot v).1 (outSlot v).2 cs') + csj.2.1 := by
    intro v p hge
    let wK : Fin (numCols * D_c) → ℕ := fun k => nbrBW (outSlot v).1 (outSlot v).2 (csEquiv.symm k)
    have hsum_eq : ∑ k : Fin (numCols * D_c), wK k =
        ∑ cs : Fin numCols × Fin D_c, nbrBW (outSlot v).1 (outSlot v).2 cs :=
      Fintype.sum_equiv csEquiv.symm _ _ (fun _ => rfl)
    have hlt_rem : p.1 - extCnt (outSlot v).1 (outSlot v).2 < ∑ k : Fin (numCols * D_c), wK k := by
      rw [hsum_eq]; have hp := p.2; dsimp only [outDeg] at hp; omega
    obtain ⟨⟨k0, j0⟩, hkj, huniq⟩ := fin_prefix_sum_unique wK (p.1 - extCnt (outSlot v).1 (outSlot v).2) hlt_rem
    refine ⟨⟨csEquiv.symm k0, j0⟩, ?_, ?_⟩
    · dsimp only
      rw [hsum_lex (fun cs => nbrBW (outSlot v).1 (outSlot v).2 cs) (csEquiv.symm k0)]
      dsimp only [wK] at hkj; simp only [Equiv.apply_symm_apply]; omega
    · rintro ⟨cs₁, j₁⟩ hp₁
      dsimp only at hp₁
      have h1 : p.1 - extCnt (outSlot v).1 (outSlot v).2 =
          (∑ k' ∈ Finset.univ.filter (fun k' : Fin (numCols * D_c) => k'.1 < (csEquiv cs₁).1), wK k') + j₁.1 := by
        rw [← hsum_lex (fun cs => nbrBW (outSlot v).1 (outSlot v).2 cs) cs₁]; omega
      have hsig := huniq ⟨csEquiv cs₁, ⟨j₁.1, by dsimp only [wK]; simp [j₁.2]⟩⟩ h1
      have hk_eq : csEquiv cs₁ = k0 := congrArg Sigma.fst hsig
      have hj_eq : j₁.1 = j0.1 := by
        have hv : (⟨csEquiv cs₁, ⟨j₁.1, by dsimp only [wK]; simp [j₁.2]⟩⟩ :
            Σ k : Fin (numCols * D_c), Fin (wK k)).2.1 = j0.1 := by
          rw [hsig]
        exact hv
      have hcs_eq : cs₁ = csEquiv.symm k0 := by rw [← hk_eq, Equiv.symm_apply_apply]
      subst hcs_eq
      exact Sigma.ext rfl (heq_of_eq (Fin.ext hj_eq))
  -- Neighbor vertex lookup when `0 < nbrBW (outSlot v) cs`
  have hnbr_vert : ∀ (v : Fin outNumVerts) (cs : Fin numCols × Fin D_c),
      0 < nbrBW (outSlot v).1 (outSlot v).2 cs →
      ∃! v' : Fin outNumVerts,
        ((outSlot v').1 = (outSlot v).1 ∨ adj (outSlot v).1 (outSlot v').1 = true) ∧
        col (outSlot v').1 = cs.1 ∧ (outSlot v').2 = cs.2 ∧
        nbrBW (outSlot v').1 (outSlot v').2 (col (outSlot v).1, (outSlot v).2) =
          nbrBW (outSlot v).1 (outSlot v).2 cs := by
    intro v cs hpos
    obtain ⟨h', hadj', hcol', hocc', hsym'⟩ :=
      hnbr_sym (outSlot v).1 (outSlot v).2 cs.1 cs.2 (houtSlot_occ v) hpos
    let v' : Fin outNumVerts := eVert.symm ⟨(h', cs.2), hocc'⟩
    have hv'_slot : outSlot v' = (h', cs.2) := by simp [outSlot, v']
    refine ⟨v', ⟨by rw [hv'_slot]; exact hadj', by rw [hv'_slot]; exact hcol',
      by rw [hv'_slot], by rw [hv'_slot]; exact hsym'⟩, ?_⟩
    intro v₂ ⟨hadj₂, hcol₂, hs₂, _⟩
    have hh_eq : (outSlot v₂).1 = h' := hnbr_uniq hadj₂ hadj' (hcol₂.trans hcol'.symm)
    exact houtSlot_inj (Prod.ext (by rw [hv'_slot]; exact hh_eq) (by rw [hv'_slot]; exact hs₂))
  -- Define `outWire`!
  let pairEdge (v v' : Fin outNumVerts) (hadj : (outSlot v).1 = (outSlot v').1 ∨ adj (outSlot v).1 (outSlot v').1 = true)
      (hne : v ≠ v') (j : ℕ)
      (hj : j < nbrBW (outSlot v).1 (outSlot v).2 (col (outSlot v').1, (outSlot v').2))
      (hj' : j < nbrBW (outSlot v').1 (outSlot v').2 (col (outSlot v).1, (outSlot v).2)) :
      Fin outNumIntEdges :=
    if hlt : v.1 < v'.1 then
      edgeEquiv.symm ⟨(v, v'), ⟨j, by dsimp only [pairW]; rw [if_pos ⟨hlt, hadj⟩]; exact hj⟩⟩
    else
      have hgt : v'.1 < v.1 := lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hne.symm)
      have hadj' : (outSlot v').1 = (outSlot v).1 ∨ adj (outSlot v').1 (outSlot v).1 = true := by
        rcases hadj with h | h
        · exact Or.inl h.symm
        · exact Or.inr (by rw [hsym]; exact h)
      edgeEquiv.symm ⟨(v', v), ⟨j, by dsimp only [pairW]; rw [if_pos ⟨hgt, hadj'⟩]; exact hj'⟩⟩
  have hpairEdge_eq : ∀ (v v' : Fin outNumVerts) hadj hne j hj hj',
      (v.1 < v'.1 → (edgeEquiv (pairEdge v v' hadj hne j hj hj')).1 = (v, v') ∧
        (edgeEquiv (pairEdge v v' hadj hne j hj hj')).2.1 = j) ∧
      (¬ v.1 < v'.1 → (edgeEquiv (pairEdge v v' hadj hne j hj hj')).1 = (v', v) ∧
        (edgeEquiv (pairEdge v v' hadj hne j hj hj')).2.1 = j) := by
    intro v v' hadj hne j hj hj'
    constructor <;> intro h <;> dsimp only [pairEdge]
    · rw [dif_pos h, Equiv.apply_symm_apply]; exact ⟨rfl, rfl⟩
    · rw [dif_neg h, Equiv.apply_symm_apply]; exact ⟨rfl, rfl⟩
  let outWire : ∀ v : Fin outNumVerts, Fin (outDeg v) → Fin outNumIntEdges ⊕ Fin nExt := fun v p =>
    if hp : p.1 < extCnt (outSlot v).1 (outSlot v).2 then
      Sum.inr (extBit (outSlot v).1 (outSlot v).2 ⟨p.1, hp⟩)
    else
      let csj := (hport_decomp v p (not_lt.mp hp)).choose
      have hpos : 0 < nbrBW (outSlot v).1 (outSlot v).2 csj.1 :=
        Nat.lt_of_le_of_lt (Nat.zero_le _) csj.2.2
      let v' := (hnbr_vert v csj.1 hpos).choose
      have hv' := (hnbr_vert v csj.1 hpos).choose_spec.1
      have hne : v ≠ v' := by
        intro heq
        have h0 := hno_self (outSlot v).1 (outSlot v).2 (houtSlot_occ v)
        have hcs : csj.1 = (col (outSlot v).1, (outSlot v).2) :=
          Prod.ext (hv'.2.1.symm.trans (congrArg (fun x => col (outSlot x).1) heq.symm))
            (hv'.2.2.1.symm.trans (congrArg (fun x => (outSlot x).2) heq.symm))
        rw [hcs] at hpos; omega
      have hadj : (outSlot v).1 = (outSlot v').1 ∨ adj (outSlot v).1 (outSlot v').1 = true := by
        rcases hv'.1 with h | h; exact Or.inl h.symm; exact Or.inr h
      have hcs_eq : (col (outSlot v').1, (outSlot v').2) = csj.1 := Prod.ext hv'.2.1 hv'.2.2.1
      have hj : csj.2.1 < nbrBW (outSlot v).1 (outSlot v).2 (col (outSlot v').1, (outSlot v').2) := by
        rw [hcs_eq]; exact csj.2.2
      have hj' : csj.2.1 < nbrBW (outSlot v').1 (outSlot v').2 (col (outSlot v).1, (outSlot v).2) := by
        rw [hv'.2.2.2]; exact csj.2.2
      Sum.inl (pairEdge v v' hadj hne csj.2.1 hj hj')
  -- Key characterization of `outWire v p = Sum.inl e`!
  have hwire_inl_iff : ∀ (v : Fin outNumVerts) (p : Fin (outDeg v)) (e : Fin outNumIntEdges),
      outWire v p = Sum.inl e ↔
        let ep := edgeEquiv e
        ((ep.1.1 = v ∧
            p.1 = extCnt (outSlot v).1 (outSlot v).2 +
              (∑ cs' ∈ Finset.univ.filter (fun cs' : Fin numCols × Fin D_c =>
                cs'.1.1 * D_c + cs'.2.1 < (col (outSlot ep.1.2).1).1 * D_c + (outSlot ep.1.2).2.1),
                nbrBW (outSlot v).1 (outSlot v).2 cs') + ep.2.1) ∨
         (ep.1.2 = v ∧
            p.1 = extCnt (outSlot v).1 (outSlot v).2 +
              (∑ cs' ∈ Finset.univ.filter (fun cs' : Fin numCols × Fin D_c =>
                cs'.1.1 * D_c + cs'.2.1 < (col (outSlot ep.1.1).1).1 * D_c + (outSlot ep.1.1).2.1),
                nbrBW (outSlot v).1 (outSlot v).2 cs') + ep.2.1)) := by
    intro v p e
    constructor
    · intro heq
      dsimp only [outWire] at heq
      by_cases hp : p.1 < extCnt (outSlot v).1 (outSlot v).2
      · rw [dif_pos hp] at heq; cases heq
      · rw [dif_neg hp] at heq; injection heq with heq_e
        set csj := (hport_decomp v p (not_lt.mp hp)).choose
        have hcsj_spec := (hport_decomp v p (not_lt.mp hp)).choose_spec.1
        have hpos : 0 < nbrBW (outSlot v).1 (outSlot v).2 csj.1 :=
          Nat.lt_of_le_of_lt (Nat.zero_le _) csj.2.2
        set v' := (hnbr_vert v csj.1 hpos).choose
        have hv' := (hnbr_vert v csj.1 hpos).choose_spec.1
        have hne_vv' : v ≠ v' := by
          intro heq_v
          have h0 := hno_self (outSlot v).1 (outSlot v).2 (houtSlot_occ v)
          have hcs : csj.1 = (col (outSlot v).1, (outSlot v).2) :=
            Prod.ext (hv'.2.1.symm.trans (congrArg (fun x => col (outSlot x).1) heq_v.symm))
              (hv'.2.2.1.symm.trans (congrArg (fun x => (outSlot x).2) heq_v.symm))
          rw [hcs] at hpos; omega
        have hadj_vv' : (outSlot v).1 = (outSlot v').1 ∨ adj (outSlot v).1 (outSlot v').1 = true := by
          rcases hv'.1 with h | h; exact Or.inl h.symm; exact Or.inr h
        have hcs_eq : (col (outSlot v').1, (outSlot v').2) = csj.1 := Prod.ext hv'.2.1 hv'.2.2.1
        have hj_vv' : csj.2.1 < nbrBW (outSlot v).1 (outSlot v).2 (col (outSlot v').1, (outSlot v').2) := by
          rw [hcs_eq]; exact csj.2.2
        have hj'_vv' : csj.2.1 < nbrBW (outSlot v').1 (outSlot v').2 (col (outSlot v).1, (outSlot v).2) := by
          rw [hv'.2.2.2]; exact csj.2.2
        have hpe := hpairEdge_eq v v' hadj_vv' hne_vv' csj.2.1 hj_vv' hj'_vv'
        have hep : edgeEquiv e = edgeEquiv (pairEdge v v' hadj_vv' hne_vv' csj.2.1 hj_vv' hj'_vv') :=
          congrArg edgeEquiv heq_e.symm
        by_cases hlt : v.1 < v'.1
        · obtain ⟨h1, h2⟩ := hpe.1 hlt
          have h11 : (edgeEquiv e).1.1 = v := by rw [hep, h1]
          have h12 : (edgeEquiv e).1.2 = v' := by rw [hep, h1]
          have h2e : (edgeEquiv e).2.1 = csj.2.1 := by rw [hep, h2]
          left; refine ⟨h11, ?_⟩
          rw [h12, h2e, hv'.2.1, hv'.2.2.1]; exact hcsj_spec
        · obtain ⟨h1, h2⟩ := hpe.2 hlt
          have h11 : (edgeEquiv e).1.1 = v' := by rw [hep, h1]
          have h12 : (edgeEquiv e).1.2 = v := by rw [hep, h1]
          have h2e : (edgeEquiv e).2.1 = csj.2.1 := by rw [hep, h2]
          right; refine ⟨h12, ?_⟩
          rw [h11, h2e, hv'.2.1, hv'.2.2.1]; exact hcsj_spec
    · intro hdisj
      have hp_ge : extCnt (outSlot v).1 (outSlot v).2 ≤ p.1 := by rcases hdisj with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
      have hp_not : ¬ p.1 < extCnt (outSlot v).1 (outSlot v).2 := not_lt.mpr hp_ge
      dsimp only [outWire]; rw [dif_neg hp_not]
      have hpair_pos : 0 < pairW (edgeEquiv e).1 := Nat.lt_of_le_of_lt (Nat.zero_le _) (edgeEquiv e).2.2
      have hpair_cond : (edgeEquiv e).1.1.1 < (edgeEquiv e).1.2.1 ∧
          ((outSlot (edgeEquiv e).1.1).1 = (outSlot (edgeEquiv e).1.2).1 ∨
            adj (outSlot (edgeEquiv e).1.1).1 (outSlot (edgeEquiv e).1.2).1 = true) := by
        by_contra hnot; dsimp only [pairW] at hpair_pos; rw [if_neg hnot] at hpair_pos; omega
      have hpw_eq : pairW (edgeEquiv e).1 = nbrBW (outSlot (edgeEquiv e).1.1).1 (outSlot (edgeEquiv e).1.1).2
          (col (outSlot (edgeEquiv e).1.2).1, (outSlot (edgeEquiv e).1.2).2) := by
        dsimp only [pairW]; rw [if_pos hpair_cond]
      have hbw_pos : 0 < nbrBW (outSlot (edgeEquiv e).1.1).1 (outSlot (edgeEquiv e).1.1).2
          (col (outSlot (edgeEquiv e).1.2).1, (outSlot (edgeEquiv e).1.2).2) := hpw_eq ▸ hpair_pos
      have hj_lt : (edgeEquiv e).2.1 < nbrBW (outSlot (edgeEquiv e).1.1).1 (outSlot (edgeEquiv e).1.1).2
          (col (outSlot (edgeEquiv e).1.2).1, (outSlot (edgeEquiv e).1.2).2) := hpw_eq ▸ (edgeEquiv e).2.2
      rcases hdisj with ⟨he1, hp_eq⟩ | ⟨he2, hp_eq⟩
      · set cs0 : Fin numCols × Fin D_c := (col (outSlot (edgeEquiv e).1.2).1, (outSlot (edgeEquiv e).1.2).2)
        let csj0 : Σ cs : Fin numCols × Fin D_c, Fin (nbrBW (outSlot v).1 (outSlot v).2 cs) :=
          ⟨cs0, ⟨(edgeEquiv e).2.1, by rw [← he1]; exact hj_lt⟩⟩
        have hcsj_eq : (hport_decomp v p hp_ge).choose = csj0 :=
          ((hport_decomp v p hp_ge).choose_spec.2 csj0 hp_eq).symm
        have hcsj1 : (hport_decomp v p hp_ge).choose.1 = cs0 := congrArg Sigma.fst hcsj_eq
        have hcsj2 : (hport_decomp v p hp_ge).choose.2.1 = (edgeEquiv e).2.1 := by
          rw [hcsj_eq]
        have hcsj_pos : 0 < nbrBW (outSlot v).1 (outSlot v).2 (hport_decomp v p hp_ge).choose.1 :=
          Nat.lt_of_le_of_lt (Nat.zero_le _) (hport_decomp v p hp_ge).choose.2.2
        have hv'_eq : (hnbr_vert v (hport_decomp v p hp_ge).choose.1 hcsj_pos).choose = (edgeEquiv e).1.2 := by
          apply ((hnbr_vert v _ hcsj_pos).choose_spec.2 (edgeEquiv e).1.2 ?_).symm
          rw [hcsj1]; dsimp only [cs0]
          have hadj1 : (outSlot (edgeEquiv e).1.2).1 = (outSlot v).1 ∨
              adj (outSlot v).1 (outSlot (edgeEquiv e).1.2).1 = true := by
            rw [← he1]; rcases hpair_cond.2 with h | h; exact Or.inl h.symm; exact Or.inr h
          have hsym2 : nbrBW (outSlot (edgeEquiv e).1.2).1 (outSlot (edgeEquiv e).1.2).2
              (col (outSlot v).1, (outSlot v).2) =
              nbrBW (outSlot v).1 (outSlot v).2 (col (outSlot (edgeEquiv e).1.2).1, (outSlot (edgeEquiv e).1.2).2) := by
            obtain ⟨h', hadj', hcol', _, hbw'⟩ := hnbr_sym (outSlot v).1 (outSlot v).2
              (col (outSlot (edgeEquiv e).1.2).1) (outSlot (edgeEquiv e).1.2).2 (houtSlot_occ v)
              (by rw [← he1]; exact hbw_pos)
            have hh_eq := hnbr_uniq (by rcases hadj1 with h | h; exact Or.inl h; exact Or.inr h) hadj' hcol'.symm
            exact (congrArg (fun x => nbrBW x _ _) hh_eq).trans hbw'
          exact ⟨hadj1, rfl, rfl, hsym2⟩
        congr 1; apply edgeEquiv.injective
        dsimp only [pairEdge]
        have hlt : v.1 < (hnbr_vert v (hport_decomp v p hp_ge).choose.1 hcsj_pos).choose.1 := by
          rw [hv'_eq, ← he1]; exact hpair_cond.1
        rw [dif_pos hlt, Equiv.apply_symm_apply]
        have hp_pair : (v, (hnbr_vert v (hport_decomp v p hp_ge).choose.1 hcsj_pos).choose) = (edgeEquiv e).1 :=
          Prod.ext he1.symm hv'_eq
        have hsig_ext : ∀ {a b : Fin outNumVerts × Fin outNumVerts} (h : a = b)
            (x : Fin (pairW a)) (y : Fin (pairW b)), x.1 = y.1 →
            (⟨a, x⟩ : EdgeT) = ⟨b, y⟩ := by
          rintro a _ rfl x y hxy; exact Sigma.ext rfl (heq_of_eq (Fin.ext hxy))
        exact hsig_ext hp_pair _ _ hcsj2
      · -- symmetric case `ep.1.2 = v`
        obtain ⟨h', hadj', hcol', _, hbw_sym⟩ := hnbr_sym (outSlot (edgeEquiv e).1.1).1
          (outSlot (edgeEquiv e).1.1).2 (col (outSlot (edgeEquiv e).1.2).1) (outSlot (edgeEquiv e).1.2).2
          (houtSlot_occ _) hbw_pos
        have hh_eq : (outSlot (edgeEquiv e).1.2).1 = h' :=
          hnbr_uniq (by rcases hpair_cond.2 with h | h; exact Or.inl h.symm; exact Or.inr h) hadj' hcol'.symm
        have hbw_eq : nbrBW (outSlot v).1 (outSlot v).2 (col (outSlot (edgeEquiv e).1.1).1, (outSlot (edgeEquiv e).1.1).2) =
            nbrBW (outSlot (edgeEquiv e).1.1).1 (outSlot (edgeEquiv e).1.1).2
              (col (outSlot (edgeEquiv e).1.2).1, (outSlot (edgeEquiv e).1.2).2) := by
          have h1 : nbrBW (outSlot (edgeEquiv e).1.2).1 (outSlot (edgeEquiv e).1.2).2
              (col (outSlot (edgeEquiv e).1.1).1, (outSlot (edgeEquiv e).1.1).2) =
              nbrBW h' (outSlot (edgeEquiv e).1.2).2
              (col (outSlot (edgeEquiv e).1.1).1, (outSlot (edgeEquiv e).1.1).2) :=
            congrArg (fun x => nbrBW x _ _) hh_eq
          rw [← he2, h1]; exact hbw_sym
        set cs0 : Fin numCols × Fin D_c := (col (outSlot (edgeEquiv e).1.1).1, (outSlot (edgeEquiv e).1.1).2)
        let csj0 : Σ cs : Fin numCols × Fin D_c, Fin (nbrBW (outSlot v).1 (outSlot v).2 cs) :=
          ⟨cs0, ⟨(edgeEquiv e).2.1, by dsimp only [cs0]; rw [hbw_eq]; exact hj_lt⟩⟩
        have hcsj_eq : (hport_decomp v p hp_ge).choose = csj0 :=
          ((hport_decomp v p hp_ge).choose_spec.2 csj0 hp_eq).symm
        have hcsj1 : (hport_decomp v p hp_ge).choose.1 = cs0 := congrArg Sigma.fst hcsj_eq
        have hcsj2 : (hport_decomp v p hp_ge).choose.2.1 = (edgeEquiv e).2.1 := by
          rw [hcsj_eq]
        have hcsj_pos : 0 < nbrBW (outSlot v).1 (outSlot v).2 (hport_decomp v p hp_ge).choose.1 :=
          Nat.lt_of_le_of_lt (Nat.zero_le _) (hport_decomp v p hp_ge).choose.2.2
        have hv'_eq : (hnbr_vert v (hport_decomp v p hp_ge).choose.1 hcsj_pos).choose = (edgeEquiv e).1.1 := by
          apply ((hnbr_vert v _ hcsj_pos).choose_spec.2 (edgeEquiv e).1.1 ?_).symm
          rw [hcsj1]; dsimp only [cs0]
          have hadj1 : (outSlot (edgeEquiv e).1.1).1 = (outSlot v).1 ∨
              adj (outSlot v).1 (outSlot (edgeEquiv e).1.1).1 = true := by
            rw [← he2]; rcases hpair_cond.2 with h | h
            · exact Or.inl h
            · exact Or.inr (by rw [hsym]; exact h)
          exact ⟨hadj1, rfl, rfl, by rw [← he2] at hbw_eq ⊢; exact hbw_eq.symm⟩
        congr 1; apply edgeEquiv.injective
        dsimp only [pairEdge]
        have hnlt : ¬ v.1 < (hnbr_vert v (hport_decomp v p hp_ge).choose.1 hcsj_pos).choose.1 := by
          rw [hv'_eq, ← he2]; exact not_lt.mpr (le_of_lt hpair_cond.1)
        rw [dif_neg hnlt, Equiv.apply_symm_apply]
        have hp_pair : ((hnbr_vert v (hport_decomp v p hp_ge).choose.1 hcsj_pos).choose, v) = (edgeEquiv e).1 :=
          Prod.ext hv'_eq he2.symm
        have hsig_ext : ∀ {a b : Fin outNumVerts × Fin outNumVerts} (h : a = b)
            (x : Fin (pairW a)) (y : Fin (pairW b)), x.1 = y.1 →
            (⟨a, x⟩ : EdgeT) = ⟨b, y⟩ := by
          rintro a _ rfl x y hxy; exact Sigma.ext rfl (heq_of_eq (Fin.ext hxy))
        exact hsig_ext hp_pair _ _ hcsj2
  -- Prove `outInt` (each edge has ≤ 2 incident ports) and `outExt` (each external bit has ≤ 1 port)
  have outInt : ∀ e : Fin outNumIntEdges,
      (Finset.univ.filter fun vp : Σ v : Fin outNumVerts, Fin (outDeg v) =>
        outWire vp.1 vp.2 = Sum.inl e).card ≤ 2 := by
    intro e
    let S := Finset.univ.filter fun vp : Σ v : Fin outNumVerts, Fin (outDeg v) =>
      outWire vp.1 vp.2 = Sum.inl e
    have hcard_le : ∀ v0 : Fin outNumVerts,
        (S.filter fun vp => vp.1 = v0).card ≤ 1 := fun v0 => by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      have ha1 := (hwire_inl_iff a.1 a.2 e).mp ha.1
      have hb1 := (hwire_inl_iff b.1 b.2 e).mp hb.1
      have hneq_pair : (edgeEquiv e).1.1 ≠ (edgeEquiv e).1.2 := by
        have hpos : 0 < pairW (edgeEquiv e).1 := Nat.lt_of_le_of_lt (Nat.zero_le _) (edgeEquiv e).2.2
        intro heq; dsimp only [pairW] at hpos; rw [if_neg (by intro hc; rw [heq] at hc; omega)] at hpos; omega
      have hv_eq : a.1 = b.1 := ha.2.trans hb.2.symm
      have hp_eq : a.2.1 = b.2.1 := by
        rcases ha1 with ⟨h1, hp1⟩ | ⟨h1, hp1⟩ <;> rcases hb1 with ⟨h2, hp2⟩ | ⟨h2, hp2⟩
        · rw [hp1, hp2, hv_eq]
        · exact (hneq_pair (h1.trans (hv_eq.trans h2.symm))).elim
        · exact (hneq_pair (h2.trans (hv_eq.symm.trans h1.symm))).elim
        · rw [hp1, hp2, hv_eq]
      cases a; cases b; dsimp at hv_eq hp_eq; subst hv_eq; congr 1; exact Fin.ext hp_eq
    have hsub : S ⊆ (S.filter fun vp => vp.1 = (edgeEquiv e).1.1) ∪
        (S.filter fun vp => vp.1 = (edgeEquiv e).1.2) := by
      intro vp hvp
      rcases (hwire_inl_iff vp.1 vp.2 e).mp (Finset.mem_filter.mp hvp).2 with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvp, h1.symm⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvp, h2.symm⟩)
    calc S.card ≤ ((S.filter fun vp => vp.1 = (edgeEquiv e).1.1) ∪
            (S.filter fun vp => vp.1 = (edgeEquiv e).1.2)).card := Finset.card_le_card hsub
      _ ≤ (S.filter fun vp => vp.1 = (edgeEquiv e).1.1).card +
          (S.filter fun vp => vp.1 = (edgeEquiv e).1.2).card := Finset.card_union_le _ _
      _ ≤ 1 + 1 := Nat.add_le_add (hcard_le _) (hcard_le _)
  have outExt : ∀ b : Fin nExt,
      (Finset.univ.filter fun vp : Σ v : Fin outNumVerts, Fin (outDeg v) =>
        outWire vp.1 vp.2 = Sum.inr b).card ≤ 1 := by
    intro b
    rw [Finset.card_le_one]
    intro x hx y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    dsimp only [outWire] at hx hy
    by_cases hpx : x.2.1 < extCnt (outSlot x.1).1 (outSlot x.1).2
    · rw [dif_pos hpx] at hx
      by_cases hpy : y.2.1 < extCnt (outSlot y.1).1 (outSlot y.1).2
      · rw [dif_pos hpy] at hy
        injection hx with hbx; injection hy with hby
        have h3 := hext_inj (outSlot x.1).1 (outSlot x.1).2 ⟨x.2.1, hpx⟩
          (outSlot y.1).1 (outSlot y.1).2 ⟨y.2.1, hpy⟩
          (houtSlot_occ x.1) (houtSlot_occ y.1) (hbx.trans hby.symm)
        have hv : x.1 = y.1 := houtSlot_inj (Prod.ext h3.1 h3.2.1)
        cases x; cases y; dsimp at hv h3; subst hv; congr 1; exact Fin.ext h3.2.2
      · rw [dif_neg hpy] at hy; cases hy
    · rw [dif_neg hpx] at hx; cases hx
  refine ⟨outNumVerts, outNumIntEdges, outNumBundles, outDeg, outWire, outInt, outExt,
    outSlot, outFrozen, outBundle, edgeEquiv, houtSlot_inj, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- unoccupied slots have no vertex
    intro h s hfalse v hslot
    have := houtSlot_occ v; rw [hslot] at this; simp [hfalse] at this
  · -- occupied slot witness
    intro h s htrue
    let v0 : Fin outNumVerts := eVert.symm ⟨(h, s), htrue⟩
    have hv0 : outSlot v0 = (h, s) := by simp [outSlot, v0]
    have hext_eq : ∀ {a b : Fin numHost × Fin D_c} (hab : a = b)
        (p : Fin (extCnt a.1 a.2)) (q : Fin (extCnt b.1 b.2)),
        p.1 = q.1 → extBit a.1 a.2 p = extBit b.1 b.2 q := by
      rintro ⟨h1, s1⟩ _ rfl p q h; exact congrArg (extBit h1 s1) (Fin.ext h)
    refine ⟨v0, hv0, by simp [outFrozen, hv0], by simp [outDeg, hv0], ?_, ?_⟩
    · intro p
      have hcnt : extCnt (outSlot v0).1 (outSlot v0).2 = extCnt h s := by rw [hv0]
      constructor
      · intro hp
        have hp' : p.1 < extCnt (outSlot v0).1 (outSlot v0).2 := by omega
        refine ⟨extBit h s ⟨p.1, hp⟩, ?_⟩
        dsimp only [outWire]; rw [dif_pos hp']
        exact congrArg Sum.inr (hext_eq hv0 _ _ rfl)
      · rintro ⟨b, hb⟩; dsimp only [outWire] at hb
        by_cases hp' : p.1 < extCnt (outSlot v0).1 (outSlot v0).2
        · omega
        · rw [dif_neg hp'] at hb; cases hb
    · intro p hp
      have hp' : p.1 < extCnt (outSlot v0).1 (outSlot v0).2 := by rw [hv0]; exact hp
      dsimp only [outWire]; rw [dif_pos hp']
      exact congrArg Sum.inr (hext_eq hv0 _ _ rfl)
  · -- canonical port pairing and edge counts between `v` and `v'`
    intro h s v c' s' h' v' hv hadj hcol' hv' hne_v'v
    have hne : v ≠ v' := hne_v'v.symm
    have hocc_v : occ h s = true := by have := houtSlot_occ v; rwa [hv] at this
    have hocc_v' : occ h' s' = true := by have := houtSlot_occ v'; rwa [hv'] at this
    have hadj_v : (outSlot v).1 = (outSlot v').1 ∨ adj (outSlot v).1 (outSlot v').1 = true := by
      rw [hv, hv']; rcases hadj with rfl | ha; exact Or.inl rfl; exact Or.inr ha
    have hbw_sym_v : nbrBW h s (c', s') = nbrBW h' s' (col h, s) := by
      by_cases h0 : nbrBW h s (c', s') = 0
      · rw [h0]
        by_contra hne0
        have hpos : 0 < nbrBW h' s' (col h, s) := Nat.pos_of_ne_zero (Ne.symm hne0)
        obtain ⟨h₂, hadj₂, hcol₂, _, hsym₂⟩ := hnbr_sym h' s' (col h) s hocc_v' hpos
        have hh_eq : h₂ = h := hnbr_uniq hadj₂ (by rcases hadj with rfl | ha; exact Or.inl rfl; exact Or.inr (by rw [hsym]; exact ha)) hcol₂
        rw [hh_eq, hcol'] at hsym₂; omega
      · have hpos : 0 < nbrBW h s (c', s') := Nat.pos_of_ne_zero h0
        obtain ⟨h₂, hadj₂, hcol₂, _, hsym₂⟩ := hnbr_sym h s c' s' hocc_v hpos
        have hh_eq : h₂ = h' := hnbr_uniq hadj₂ hadj (hcol₂.trans hcol'.symm)
        rw [hh_eq] at hsym₂; exact hsym₂.symm
    have hle_sum : ∀ (u0 : Fin outNumVerts) (cs0 : Fin numCols × Fin D_c) (j0 : ℕ),
        j0 < nbrBW (outSlot u0).1 (outSlot u0).2 cs0 →
        extCnt (outSlot u0).1 (outSlot u0).2 +
          (∑ cs' ∈ Finset.univ.filter (fun cs' : Fin numCols × Fin D_c =>
            cs'.1.1 * D_c + cs'.2.1 < cs0.1.1 * D_c + cs0.2.1),
            nbrBW (outSlot u0).1 (outSlot u0).2 cs') + j0 < outDeg u0 := fun u0 cs0 j0 hj0 => by
      have hsub : insert cs0 (Finset.univ.filter fun cs' : Fin numCols × Fin D_c =>
          cs'.1.1 * D_c + cs'.2.1 < cs0.1.1 * D_c + cs0.2.1) ⊆ Finset.univ := Finset.subset_univ _
      have hnot : cs0 ∉ Finset.univ.filter (fun cs' : Fin numCols × Fin D_c =>
          cs'.1.1 * D_c + cs'.2.1 < cs0.1.1 * D_c + cs0.2.1) := by simp
      have hle := Finset.sum_le_sum_of_subset (f := fun cs => nbrBW (outSlot u0).1 (outSlot u0).2 cs) hsub
      rw [Finset.sum_insert hnot] at hle
      dsimp only [outDeg]; omega
    constructor
    · -- edge count between `v` and `v'` equals `nbrBW h s (c', s')`
      let E_vv' := Finset.univ.filter fun e : Fin outNumIntEdges =>
        (∃ p, outWire v p = Sum.inl e) ∧ (∃ q, outWire v' q = Sum.inl e)
      by_cases hpos : 0 < nbrBW h s (c', s')
      · let fEdge : Fin (nbrBW h s (c', s')) → Fin outNumIntEdges := fun j =>
          pairEdge v v' hadj_v hne j.1 (by rw [hv, hv', hcol']; exact j.2)
            (by rw [hv, hv', ← hbw_sym_v]; exact j.2)
        have hf_inj : Function.Injective fEdge := fun j₁ j₂ heq => by
          have h1 := congrArg (fun e => (edgeEquiv e).2.1) heq
          dsimp only [fEdge, pairEdge] at h1
          by_cases hlt : v.1 < v'.1
          · rw [dif_pos hlt, dif_pos hlt, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1; exact Fin.ext h1
          · rw [dif_neg hlt, dif_neg hlt, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1; exact Fin.ext h1
        have hsig_ext : ∀ {a b : Fin outNumVerts × Fin outNumVerts} (h : a = b)
            (x : Fin (pairW a)) (y : Fin (pairW b)), x.1 = y.1 →
            (⟨a, x⟩ : EdgeT) = ⟨b, y⟩ := by
          rintro a _ rfl x y hxy; exact Sigma.ext rfl (heq_of_eq (Fin.ext hxy))
        have hE_eq : E_vv' = Finset.univ.image fEdge := by
          ext e
          simp only [E_vv', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · rintro ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
            have h1 := (hwire_inl_iff v p e).mp hp
            have h2 := (hwire_inl_iff v' q e).mp hq
            have hpair_lt : (edgeEquiv e).1.1.1 < (edgeEquiv e).1.2.1 := by
              have hpp : 0 < pairW (edgeEquiv e).1 := Nat.lt_of_le_of_lt (Nat.zero_le _) (edgeEquiv e).2.2
              by_contra hnot; dsimp only [pairW] at hpp; rw [if_neg (fun hc => hnot hc.1)] at hpp; omega
            have hpair_vv' : ((edgeEquiv e).1 = (v, v') ∧ v.1 < v'.1) ∨
                ((edgeEquiv e).1 = (v', v) ∧ v'.1 < v.1) := by
              rcases h1 with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rcases h2 with ⟨hb, _⟩ | ⟨hb, _⟩
              · exact (hne (ha.symm.trans hb)).elim
              · exact Or.inl ⟨Prod.ext ha hb, ha ▸ hb ▸ hpair_lt⟩
              · exact Or.inr ⟨Prod.ext hb ha, ha ▸ hb ▸ hpair_lt⟩
              · exact (hne (ha.symm.trans hb)).elim
            have hj_lt : (edgeEquiv e).2.1 < nbrBW h s (c', s') := by
              rcases hpair_vv' with ⟨hpair, hlt⟩ | ⟨hpair, hlt⟩
              · have hpw : pairW (edgeEquiv e).1 = nbrBW h s (c', s') := by
                  rw [hpair]; dsimp only [pairW]; rw [if_pos ⟨hlt, hadj_v⟩, hv, hv', hcol']
                exact Nat.lt_of_lt_of_eq (edgeEquiv e).2.2 hpw
              · have hadj_v' : (outSlot v').1 = (outSlot v).1 ∨ adj (outSlot v').1 (outSlot v).1 = true := by
                  rcases hadj_v with h0 | h0; exact Or.inl h0.symm; exact Or.inr (by rw [hsym]; exact h0)
                have hpw : pairW (edgeEquiv e).1 = nbrBW h s (c', s') := by
                  rw [hpair]; dsimp only [pairW]; rw [if_pos ⟨hlt, hadj_v'⟩, hv, hv', ← hbw_sym_v]
                exact Nat.lt_of_lt_of_eq (edgeEquiv e).2.2 hpw
            refine ⟨⟨(edgeEquiv e).2.1, hj_lt⟩, ?_⟩
            apply edgeEquiv.injective; dsimp only [fEdge, pairEdge]
            rcases hpair_vv' with ⟨hpair, hlt⟩ | ⟨hpair, hlt⟩
            · rw [dif_pos hlt, Equiv.apply_symm_apply]
              exact hsig_ext hpair.symm _ _ rfl
            · rw [dif_neg (not_lt.mpr (le_of_lt hlt)), Equiv.apply_symm_apply]
              exact hsig_ext hpair.symm _ _ rfl
          · rintro ⟨j, rfl⟩
            let pv : Fin (outDeg v) := ⟨extCnt (outSlot v).1 (outSlot v).2 +
              (∑ cs' ∈ Finset.univ.filter (fun cs' : Fin numCols × Fin D_c =>
                cs'.1.1 * D_c + cs'.2.1 < (col (outSlot v').1).1 * D_c + (outSlot v').2.1),
                nbrBW (outSlot v).1 (outSlot v).2 cs') + j.1,
              hle_sum v (col (outSlot v').1, (outSlot v').2) j.1 (by rw [hv, hv', hcol']; exact j.2)⟩
            let pv' : Fin (outDeg v') := ⟨extCnt (outSlot v').1 (outSlot v').2 +
              (∑ cs' ∈ Finset.univ.filter (fun cs' : Fin numCols × Fin D_c =>
                cs'.1.1 * D_c + cs'.2.1 < (col (outSlot v).1).1 * D_c + (outSlot v).2.1),
                nbrBW (outSlot v').1 (outSlot v').2 cs') + j.1,
              hle_sum v' (col (outSlot v).1, (outSlot v).2) j.1 (by rw [hv, hv', ← hbw_sym_v]; exact j.2)⟩
            refine ⟨⟨pv, (hwire_inl_iff v pv (fEdge j)).mpr ?_⟩,
                    ⟨pv', (hwire_inl_iff v' pv' (fEdge j)).mpr ?_⟩⟩
            · have hpe := hpairEdge_eq v v' hadj_v hne j.1 (by rw [hv, hv', hcol']; exact j.2)
                (by rw [hv, hv', ← hbw_sym_v]; exact j.2)
              by_cases hlt : v.1 < v'.1
              · obtain ⟨h1, h2⟩ := hpe.1 hlt
                have h11 : (edgeEquiv (fEdge j)).1.1 = v := congrArg Prod.fst h1
                have h12 : (edgeEquiv (fEdge j)).1.2 = v' := congrArg Prod.snd h1
                left; exact ⟨h11, by rw [h12, h2]⟩
              · obtain ⟨h1, h2⟩ := hpe.2 hlt
                have h11 : (edgeEquiv (fEdge j)).1.1 = v' := congrArg Prod.fst h1
                have h12 : (edgeEquiv (fEdge j)).1.2 = v := congrArg Prod.snd h1
                right; exact ⟨h12, by rw [h11, h2]⟩
            · have hpe := hpairEdge_eq v v' hadj_v hne j.1 (by rw [hv, hv', hcol']; exact j.2)
                (by rw [hv, hv', ← hbw_sym_v]; exact j.2)
              by_cases hlt : v.1 < v'.1
              · obtain ⟨h1, h2⟩ := hpe.1 hlt
                have h11 : (edgeEquiv (fEdge j)).1.1 = v := congrArg Prod.fst h1
                have h12 : (edgeEquiv (fEdge j)).1.2 = v' := congrArg Prod.snd h1
                right; exact ⟨h12, by rw [h11, h2]⟩
              · obtain ⟨h1, h2⟩ := hpe.2 hlt
                have h11 : (edgeEquiv (fEdge j)).1.1 = v' := congrArg Prod.fst h1
                have h12 : (edgeEquiv (fEdge j)).1.2 = v := congrArg Prod.snd h1
                left; exact ⟨h11, by rw [h12, h2]⟩
        change E_vv'.card = nbrBW h s (c', s')
        rw [hE_eq, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
      · have h0 : nbrBW h s (c', s') = 0 := by omega
        rw [h0, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro e he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
        rcases he with ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
        have h1 := (hwire_inl_iff v p e).mp hp
        have h2 := (hwire_inl_iff v' q e).mp hq
        have hpp : 0 < pairW (edgeEquiv e).1 := Nat.lt_of_le_of_lt (Nat.zero_le _) (edgeEquiv e).2.2
        rcases h1 with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rcases h2 with ⟨hb, _⟩ | ⟨hb, _⟩
        · exact hne (ha.symm.trans hb)
        · have hpair : (edgeEquiv e).1 = (v, v') := Prod.ext ha hb
          rw [hpair] at hpp; dsimp only [pairW] at hpp; split_ifs at hpp
          · simp only [hv, hv', hcol'] at hpp; omega
          · omega
        · have hpair : (edgeEquiv e).1 = (v', v) := Prod.ext hb ha
          rw [hpair] at hpp; dsimp only [pairW] at hpp; split_ifs at hpp
          · simp only [hv, hv', ← hbw_sym_v] at hpp; omega
          · omega
        · exact hne (ha.symm.trans hb)
    · -- explicit canonical witness `(e, pv, pv')` for every `j < nbrBW h s (c', s')`
      intro j hj
      let e0 : Fin outNumIntEdges :=
        pairEdge v v' hadj_v hne j (by rw [hv, hv', hcol']; exact hj)
          (by rw [hv, hv', ← hbw_sym_v]; exact hj)
      let pv : Fin (outDeg v) := ⟨extCnt (outSlot v).1 (outSlot v).2 +
        (∑ cs' ∈ Finset.univ.filter (fun cs' : Fin numCols × Fin D_c =>
          cs'.1.1 * D_c + cs'.2.1 < (col (outSlot v').1).1 * D_c + (outSlot v').2.1),
          nbrBW (outSlot v).1 (outSlot v).2 cs') + j,
        hle_sum v (col (outSlot v').1, (outSlot v').2) j (by rw [hv, hv', hcol']; exact hj)⟩
      let pv' : Fin (outDeg v') := ⟨extCnt (outSlot v').1 (outSlot v').2 +
        (∑ cs' ∈ Finset.univ.filter (fun cs' : Fin numCols × Fin D_c =>
          cs'.1.1 * D_c + cs'.2.1 < (col (outSlot v).1).1 * D_c + (outSlot v).2.1),
          nbrBW (outSlot v').1 (outSlot v').2 cs') + j,
        hle_sum v' (col (outSlot v).1, (outSlot v).2) j (by rw [hv, hv', ← hbw_sym_v]; exact hj)⟩
      have hpe0 := hpairEdge_eq v v' hadj_v hne j (by rw [hv, hv', hcol']; exact hj)
        (by rw [hv, hv', ← hbw_sym_v]; exact hj)
      refine ⟨e0, pv, pv', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [pv]; rw [hv, hv', hcol']
      · dsimp only [pv']; rw [hv, hv']
      · apply (hwire_inl_iff v pv e0).mpr
        by_cases hlt : v.1 < v'.1
        · obtain ⟨h1, h2⟩ := hpe0.1 hlt
          have h11 : (edgeEquiv e0).1.1 = v := congrArg Prod.fst h1
          have h12 : (edgeEquiv e0).1.2 = v' := congrArg Prod.snd h1
          left; exact ⟨h11, by rw [h12, h2]⟩
        · obtain ⟨h1, h2⟩ := hpe0.2 hlt
          have h11 : (edgeEquiv e0).1.1 = v' := congrArg Prod.fst h1
          have h12 : (edgeEquiv e0).1.2 = v := congrArg Prod.snd h1
          right; exact ⟨h12, by rw [h11, h2]⟩
      · apply (hwire_inl_iff v' pv' e0).mpr
        by_cases hlt : v.1 < v'.1
        · obtain ⟨h1, h2⟩ := hpe0.1 hlt
          have h11 : (edgeEquiv e0).1.1 = v := congrArg Prod.fst h1
          have h12 : (edgeEquiv e0).1.2 = v' := congrArg Prod.snd h1
          right; exact ⟨h12, by rw [h11, h2]⟩
        · obtain ⟨h1, h2⟩ := hpe0.2 hlt
          have h11 : (edgeEquiv e0).1.1 = v' := congrArg Prod.fst h1
          have h12 : (edgeEquiv e0).1.2 = v := congrArg Prod.snd h1
          left; exact ⟨h11, by rw [h12, h2]⟩
      · intro hlt; exact hpe0.1 hlt
      · intro hgt; exact hpe0.2 (not_lt.mpr (le_of_lt hgt))
  · -- adjacency of internal edge endpoints
    intro v₁ p₁ v₂ p₂ e h1 h2
    have h1' := (hwire_inl_iff v₁ p₁ e).mp h1
    have h2' := (hwire_inl_iff v₂ p₂ e).mp h2
    have hpp : 0 < pairW (edgeEquiv e).1 := Nat.lt_of_le_of_lt (Nat.zero_le _) (edgeEquiv e).2.2
    have hadj_ep : (outSlot (edgeEquiv e).1.1).1 = (outSlot (edgeEquiv e).1.2).1 ∨
        adj (outSlot (edgeEquiv e).1.1).1 (outSlot (edgeEquiv e).1.2).1 = true := by
      by_contra hn; dsimp only [pairW] at hpp; rw [if_neg (fun hc => hn hc.2)] at hpp; omega
    rcases h1' with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rcases h2' with ⟨hb, _⟩ | ⟨hb, _⟩
    · rw [← ha, ← hb]; exact Or.inl rfl
    · rw [← ha, ← hb]; exact hadj_ep
    · rw [← ha, ← hb]; rcases hadj_ep with h | h; exact Or.inl h.symm; exact Or.inr (by rw [hsym]; exact h)
    · rw [← ha, ← hb]; exact Or.inl rfl
  · -- no self-loops (distinct ports on same edge belong to distinct vertices)
    intro v₁ p₁ v₂ p₂ e h1 h2 hne_vp heq_v
    subst heq_v
    have h1' := (hwire_inl_iff v₁ p₁ e).mp h1
    have h2' := (hwire_inl_iff v₁ p₂ e).mp h2
    have hpp : 0 < pairW (edgeEquiv e).1 := Nat.lt_of_le_of_lt (Nat.zero_le _) (edgeEquiv e).2.2
    have hne_ep : (edgeEquiv e).1.1 ≠ (edgeEquiv e).1.2 := by
      intro h; dsimp only [pairW] at hpp; rw [if_neg (by intro hc; rw [h] at hc; omega)] at hpp; omega
    have hp_eq : p₁ = p₂ := by
      rcases h1' with ⟨ha, hp1⟩ | ⟨ha, hp1⟩ <;> rcases h2' with ⟨hb, hp2⟩ | ⟨hb, hp2⟩
      · exact Fin.ext (hp1.trans hp2.symm)
      · exact (hne_ep (ha.trans hb.symm)).elim
      · exact (hne_ep (hb.trans ha.symm)).elim
      · exact Fin.ext (hp1.trans hp2.symm)
    subst hp_eq; exact hne_vp rfl
  · -- bundle degree of `v` equals number of nonzero `nbrBW` entries at `outSlot v`
    intro v
    let B_v := Finset.univ.filter fun b : Fin outNumBundles =>
      ∃ p e, outWire v p = Sum.inl e ∧ outBundle e = b
    let CS_v := Finset.univ.filter fun cs : Fin numCols × Fin D_c =>
      0 < nbrBW (outSlot v).1 (outSlot v).2 cs
    -- Bijection `B_v → CS_v` mapping bundle `b` to the color-slot of the OTHER endpoint!
    let otherCS (b : Fin outNumBundles) : Fin numCols × Fin D_c :=
      let p := (bundleEquiv b).1
      if p.1 = v then (col (outSlot p.2).1, (outSlot p.2).2)
      else (col (outSlot p.1).1, (outSlot p.1).2)
    refine Finset.card_bij (fun b _ => otherCS b) ?_ ?_ ?_
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      obtain ⟨p, e, hwe, rfl⟩ := hb
      have hpp : 0 < pairW (edgeEquiv e).1 := Nat.lt_of_le_of_lt (Nat.zero_le _) (edgeEquiv e).2.2
      have hcond : (edgeEquiv e).1.1.1 < (edgeEquiv e).1.2.1 ∧
          ((outSlot (edgeEquiv e).1.1).1 = (outSlot (edgeEquiv e).1.2).1 ∨
            adj (outSlot (edgeEquiv e).1.1).1 (outSlot (edgeEquiv e).1.2).1 = true) := by
        by_contra hn; dsimp only [pairW] at hpp; rw [if_neg hn] at hpp; omega
      have hbw1 : 0 < nbrBW (outSlot (edgeEquiv e).1.1).1 (outSlot (edgeEquiv e).1.1).2
          (col (outSlot (edgeEquiv e).1.2).1, (outSlot (edgeEquiv e).1.2).2) := by
        dsimp only [pairW] at hpp; rw [if_pos hcond] at hpp; exact hpp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, otherCS, outBundle, Equiv.apply_symm_apply]
      rcases (hwire_inl_iff v p e).mp hwe with ⟨ha, _⟩ | ⟨ha, _⟩
      · rw [if_pos ha, ← ha]; exact hbw1
      · have hne1 : (edgeEquiv e).1.1 ≠ v := by rw [← ha]; exact Fin.ne_of_lt hcond.1
        rw [if_neg hne1]
        obtain ⟨h', hadj', hcol', _, hsym'⟩ := hnbr_sym (outSlot (edgeEquiv e).1.1).1
          (outSlot (edgeEquiv e).1.1).2 (col (outSlot (edgeEquiv e).1.2).1)
          (outSlot (edgeEquiv e).1.2).2 (houtSlot_occ _) hbw1
        have hh_eq : (outSlot (edgeEquiv e).1.2).1 = h' :=
          hnbr_uniq (by rcases hcond.2 with h | h; exact Or.inl h.symm; exact Or.inr h) hadj' hcol'.symm
        rw [← ha, hh_eq, hsym']; exact hbw1
    · intro b₁ hb₁ b₂ hb₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb₁ hb₂
      obtain ⟨p₁, e₁, hwe₁, rfl⟩ := hb₁
      obtain ⟨p₂, e₂, hwe₂, rfl⟩ := hb₂
      have hget : ∀ (e : Fin outNumIntEdges) (p : Fin (outDeg v)), outWire v p = Sum.inl e →
          ∃ v' : Fin outNumVerts,
            ((edgeEquiv e).1 = (v, v') ∨ (edgeEquiv e).1 = (v', v)) ∧
            ((outSlot v').1 = (outSlot v).1 ∨ adj (outSlot v).1 (outSlot v').1 = true) ∧
            otherCS (outBundle e) = (col (outSlot v').1, (outSlot v').2) := by
        intro e p hwe
        have hpp : 0 < pairW (edgeEquiv e).1 := Nat.lt_of_le_of_lt (Nat.zero_le _) (edgeEquiv e).2.2
        have hcond : (edgeEquiv e).1.1.1 < (edgeEquiv e).1.2.1 ∧
            ((outSlot (edgeEquiv e).1.1).1 = (outSlot (edgeEquiv e).1.2).1 ∨
              adj (outSlot (edgeEquiv e).1.1).1 (outSlot (edgeEquiv e).1.2).1 = true) := by
          by_contra hn; dsimp only [pairW] at hpp; rw [if_neg hn] at hpp; omega
        rcases (hwire_inl_iff v p e).mp hwe with ⟨ha, _⟩ | ⟨ha, _⟩
        · refine ⟨(edgeEquiv e).1.2, Or.inl (Prod.ext ha rfl), ?_, ?_⟩
          · rw [← ha]; rcases hcond.2 with h | h; exact Or.inl h.symm; exact Or.inr h
          · simp only [otherCS, outBundle, Equiv.apply_symm_apply, if_pos ha]
        · have hne1 : (edgeEquiv e).1.1 ≠ v := by rw [← ha]; exact Fin.ne_of_lt hcond.1
          refine ⟨(edgeEquiv e).1.1, Or.inr (Prod.ext rfl ha), ?_, ?_⟩
          · rw [← ha]; rcases hcond.2 with h | h; exact Or.inl h; exact Or.inr (by rw [hsym]; exact h)
          · simp only [otherCS, outBundle, Equiv.apply_symm_apply, if_neg hne1]
      obtain ⟨v₁', hv1_eq, hv1_adj, hv1_cs⟩ := hget e₁ p₁ hwe₁
      obtain ⟨v₂', hv2_eq, hv2_adj, hv2_cs⟩ := hget e₂ p₂ hwe₂
      have hcs_eq : (col (outSlot v₁').1, (outSlot v₁').2) = (col (outSlot v₂').1, (outSlot v₂').2) :=
        hv1_cs.symm.trans (heq.trans hv2_cs)
      injection hcs_eq with hcol_eq hs_eq
      have hh_eq : (outSlot v₁').1 = (outSlot v₂').1 := hnbr_uniq hv1_adj hv2_adj hcol_eq
      have hv'_eq : v₁' = v₂' := houtSlot_inj (Prod.ext hh_eq hs_eq)
      subst hv'_eq
      apply bundleEquiv.injective; apply Subtype.ext
      simp only [outBundle, Equiv.apply_symm_apply]
      have hlt1 : (edgeEquiv e₁).1.1.1 < (edgeEquiv e₁).1.2.1 := by
        have hpp : 0 < pairW (edgeEquiv e₁).1 := Nat.lt_of_le_of_lt (Nat.zero_le _) (edgeEquiv e₁).2.2
        by_contra hn; dsimp only [pairW] at hpp; rw [if_neg (fun hc => hn hc.1)] at hpp; omega
      have hlt2 : (edgeEquiv e₂).1.1.1 < (edgeEquiv e₂).1.2.1 := by
        have hpp : 0 < pairW (edgeEquiv e₂).1 := Nat.lt_of_le_of_lt (Nat.zero_le _) (edgeEquiv e₂).2.2
        by_contra hn; dsimp only [pairW] at hpp; rw [if_neg (fun hc => hn hc.1)] at hpp; omega
      rcases hv1_eq with h1 | h1 <;> rcases hv2_eq with h2 | h2
      · exact h1.trans h2.symm
      · rw [h1] at hlt1; rw [h2] at hlt2; dsimp at hlt1 hlt2; omega
      · rw [h1] at hlt1; rw [h2] at hlt2; dsimp at hlt1 hlt2; omega
      · exact h1.trans h2.symm
    · intro cs hcs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcs
      obtain ⟨v', hv'_spec, _⟩ := hnbr_vert v cs hcs
      have hne_vv' : v ≠ v' := by
        intro heq; subst heq
        have h0 := hno_self (outSlot v).1 (outSlot v).2 (houtSlot_occ v)
        have hcs_self : cs = (col (outSlot v).1, (outSlot v).2) :=
          Prod.ext hv'_spec.2.1.symm hv'_spec.2.2.1.symm
        rw [hcs_self] at hcs; omega
      have hadj_v : (outSlot v).1 = (outSlot v').1 ∨ adj (outSlot v).1 (outSlot v').1 = true := by
        rcases hv'_spec.1 with h | h; exact Or.inl h.symm; exact Or.inr h
      have hcs_eq : (col (outSlot v').1, (outSlot v').2) = cs :=
        Prod.ext hv'_spec.2.1 hv'_spec.2.2.1
      let e0 : Fin outNumIntEdges :=
        pairEdge v v' hadj_v hne_vv' 0 (by rw [hcs_eq]; exact hcs) (by rw [hv'_spec.2.2.2]; exact hcs)
      have hsub_cs : insert cs (Finset.univ.filter fun cs' : Fin numCols × Fin D_c =>
          cs'.1.1 * D_c + cs'.2.1 < cs.1.1 * D_c + cs.2.1) ⊆ Finset.univ := Finset.subset_univ _
      have hnot_cs : cs ∉ Finset.univ.filter (fun cs' : Fin numCols × Fin D_c =>
          cs'.1.1 * D_c + cs'.2.1 < cs.1.1 * D_c + cs.2.1) := by simp
      have hle_deg : extCnt (outSlot v).1 (outSlot v).2 +
          (∑ cs' ∈ Finset.univ.filter (fun cs' : Fin numCols × Fin D_c =>
            cs'.1.1 * D_c + cs'.2.1 < cs.1.1 * D_c + cs.2.1),
            nbrBW (outSlot v).1 (outSlot v).2 cs') + 0 < outDeg v := by
        have hle := Finset.sum_le_sum_of_subset (f := fun cs' => nbrBW (outSlot v).1 (outSlot v).2 cs') hsub_cs
        rw [Finset.sum_insert hnot_cs] at hle
        dsimp only [outDeg]; omega
      let p0 : Fin (outDeg v) := ⟨extCnt (outSlot v).1 (outSlot v).2 +
        (∑ cs' ∈ Finset.univ.filter (fun cs' : Fin numCols × Fin D_c =>
          cs'.1.1 * D_c + cs'.2.1 < cs.1.1 * D_c + cs.2.1),
          nbrBW (outSlot v).1 (outSlot v).2 cs') + 0, hle_deg⟩
      have hpe0 := hpairEdge_eq v v' hadj_v hne_vv' 0 (by rw [hcs_eq]; exact hcs) (by rw [hv'_spec.2.2.2]; exact hcs)
      have hp0_wire : outWire v p0 = Sum.inl e0 := by
        apply (hwire_inl_iff v p0 e0).mpr
        by_cases hlt : v.1 < v'.1
        · obtain ⟨h1, h2⟩ := hpe0.1 hlt
          have h11 : (edgeEquiv e0).1.1 = v := congrArg Prod.fst h1
          have h12 : (edgeEquiv e0).1.2 = v' := congrArg Prod.snd h1
          left; exact ⟨h11, by rw [h12, h2, hv'_spec.2.1, hv'_spec.2.2.1]⟩
        · obtain ⟨h1, h2⟩ := hpe0.2 hlt
          have h11 : (edgeEquiv e0).1.1 = v' := congrArg Prod.fst h1
          have h12 : (edgeEquiv e0).1.2 = v := congrArg Prod.snd h1
          right; exact ⟨h12, by rw [h11, h2, hv'_spec.2.1, hv'_spec.2.2.1]⟩
      refine ⟨outBundle e0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p0, e0, hp0_wire, rfl⟩⟩, ?_⟩
      simp only [otherCS, outBundle, Equiv.apply_symm_apply, e0]
      by_cases hlt : v.1 < v'.1
      · obtain ⟨h1, _⟩ := hpe0.1 hlt; rw [h1]; dsimp; rw [if_pos rfl]; exact hcs_eq
      · obtain ⟨h1, _⟩ := hpe0.2 hlt; rw [h1]; dsimp; rw [if_neg hne_vv'.symm]; exact hcs_eq
  · -- every bundle connects two distinct vertices `u ≠ v` with width `nbrBW u v > 0`
    intro b
    let u := (bundleEquiv b).1.1
    let v := (bundleEquiv b).1.2
    have hpos : 0 < pairW (u, v) := (bundleEquiv b).2
    have hcond : u.1 < v.1 ∧ ((outSlot u).1 = (outSlot v).1 ∨ adj (outSlot u).1 (outSlot v).1 = true) := by
      by_contra hn; dsimp only [pairW] at hpos; rw [if_neg hn] at hpos; omega
    have hbw_eq : pairW (u, v) = nbrBW (outSlot u).1 (outSlot u).2 (col (outSlot v).1, (outSlot v).2) := by
      dsimp only [pairW]; rw [if_pos hcond]
    refine ⟨u, v, Fin.ne_of_lt hcond.1, ?_, ?_, hbw_eq ▸ hpos⟩
    · intro e heb w p hwp
      have hpair_eq : (edgeEquiv e).1 = (u, v) := by
        have h1 := congrArg (fun x => (bundleEquiv x).1) heb
        simp only [outBundle, Equiv.apply_symm_apply] at h1
        exact h1
      rcases (hwire_inl_iff w p e).mp hwp with ⟨ha, _⟩ | ⟨ha, _⟩
      · left; rw [← ha, hpair_eq]
      · right; rw [← ha, hpair_eq]
    · let fE : Fin (pairW (u, v)) → Fin outNumIntEdges := fun j => edgeEquiv.symm ⟨(u, v), j⟩
      have hf_inj : Function.Injective fE := fun j₁ j₂ h => by
        have h1 := edgeEquiv.symm.injective h
        exact eq_of_heq (Sigma.mk.inj h1).2
      have hfilt : (Finset.univ.filter fun e : Fin outNumIntEdges => outBundle e = b) =
          Finset.univ.image fE := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro heb
          have hpair_eq : (edgeEquiv e).1 = (u, v) := by
            have h1 := congrArg (fun x => (bundleEquiv x).1) heb
            simp only [outBundle, Equiv.apply_symm_apply] at h1
            exact h1
          refine ⟨⟨(edgeEquiv e).2.1, hpair_eq ▸ (edgeEquiv e).2.2⟩, ?_⟩
          apply edgeEquiv.injective; dsimp only [fE]; rw [Equiv.apply_symm_apply]
          have hsig_ext : ∀ {a b : Fin outNumVerts × Fin outNumVerts} (h : a = b)
              (x : Fin (pairW a)) (y : Fin (pairW b)), x.1 = y.1 →
              (⟨a, x⟩ : EdgeT) = ⟨b, y⟩ := by
            rintro a _ rfl x y hxy; exact Sigma.ext rfl (heq_of_eq (Fin.ext hxy))
          exact hsig_ext hpair_eq.symm _ _ rfl
        · rintro ⟨j, rfl⟩
          apply bundleEquiv.injective; apply Subtype.ext
          simp only [outBundle, fE, Equiv.apply_symm_apply]; rfl
      rw [hfilt, Finset.card_image_of_injective _ hf_inj, Finset.card_fin, hbw_eq]

/-! ## Section 3: Midpoint-split balanced binary gather tree with `w_min` padding (4c) -/

private def packBits {m : ℕ} (wm : Fin m → ℕ) (f : ∀ i : Fin m, Fin (wm i) → Bool)
    (p : Fin (∑ i : Fin m, wm i)) : Bool :=
  let ij := (fin_prefix_sum_unique wm p.1 p.2).choose
  f ij.1 ij.2

private def unpackBits {m : ℕ} (wm : Fin m → ℕ) (g : Fin (∑ i : Fin m, wm i) → Bool)
    (i : Fin m) (j : Fin (wm i)) : Bool :=
  g ⟨(∑ i' ∈ Finset.univ.filter (fun i' : Fin m => i'.1 < i.1), wm i') + j.1, by
    have hsub : insert i (Finset.univ.filter fun i' : Fin m => i'.1 < i.1) ⊆ Finset.univ := Finset.subset_univ _
    have hnot : i ∉ Finset.univ.filter (fun i' : Fin m => i'.1 < i.1) := by simp
    have hle := Finset.sum_le_sum_of_subset (f := wm) hsub
    rw [Finset.sum_insert hnot] at hle; have := j.2; omega⟩

private lemma unpackBits_packBits {m : ℕ} (wm : Fin m → ℕ) (f : ∀ i : Fin m, Fin (wm i) → Bool) :
    unpackBits wm (packBits wm f) = f := by
  funext i j
  unfold unpackBits packBits
  dsimp only
  have hlt : (∑ i' ∈ Finset.univ.filter (fun i' : Fin m => i'.1 < i.1), wm i') + j.1 <
      ∑ i' : Fin m, wm i' := by
    have hsub : insert i (Finset.univ.filter fun i' : Fin m => i'.1 < i.1) ⊆ Finset.univ := Finset.subset_univ _
    have hnot : i ∉ Finset.univ.filter (fun i' : Fin m => i'.1 < i.1) := by simp
    have hle := Finset.sum_le_sum_of_subset (f := wm) hsub
    rw [Finset.sum_insert hnot] at hle; have := j.2; omega
  have huniq : (fin_prefix_sum_unique wm _ hlt).choose = (⟨i, j⟩ : Σ x : Fin m, Fin (wm x)) :=
    ((fin_prefix_sum_unique wm _ hlt).choose_spec.2 (⟨i, j⟩ : Σ x : Fin m, Fin (wm x)) rfl).symm
  rw [huniq]

private def part4c_hub {K : Type} [Field K] {m : ℕ} (wm : Fin m → ℕ) (w_min : ℕ)
    (b : Fin (max (∑ i : Fin m, wm i) w_min) → Bool)
    (f : ∀ i : Fin m, Fin (wm i) → Bool) : K :=
  if (∀ p : Fin (max (∑ i : Fin m, wm i) w_min), (∑ i : Fin m, wm i) ≤ p.1 → b p = false) ∧
     (∀ p : Fin (∑ i : Fin m, wm i),
        b ⟨p.1, lt_of_lt_of_le p.2 (le_max_left _ _)⟩ = packBits wm f p) then 1 else 0

private def part4c_mkAssign {eL eR nInt WL WR w_min : ℕ}
    {ewL : Fin eL → ℕ} {ewR : Fin eR → ℕ} {edgeW : Fin nInt → ℕ}
    (hnI : nInt = 2 + eL + eR)
    (e0Idx e1Idx : Fin nInt) (he0 : e0Idx.1 = 0) (he1 : e1Idx.1 = 1)
    (embEL : Fin eL → Fin nInt) (hembEL : ∀ e, (embEL e).1 = 2 + e.1)
    (embER : Fin eR → Fin nInt) (hembER : ∀ e, (embER e).1 = 2 + eL + e.1)
    (hw0 : edgeW e0Idx = max WL w_min) (hw1 : edgeW e1Idx = max WR w_min)
    (hwL : ∀ e, edgeW (embEL e) = ewL e) (hwR : ∀ e, edgeW (embER e) = ewR e)
    (bL : Fin (max WL w_min) → Bool) (bR : Fin (max WR w_min) → Bool)
    (aL : ∀ e : Fin eL, Fin (ewL e) → Bool) (aR : ∀ e : Fin eR, Fin (ewR e) → Bool)
    (e : Fin nInt) (p : Fin (edgeW e)) : Bool :=
  if h0 : e.1 = 0 then
    have he : e = e0Idx := Fin.ext (h0.trans he0.symm)
    bL ⟨p.1, Nat.lt_of_lt_of_eq p.2 (by rw [he, hw0])⟩
  else if h1 : e.1 = 1 then
    have he : e = e1Idx := Fin.ext (h1.trans he1.symm)
    bR ⟨p.1, Nat.lt_of_lt_of_eq p.2 (by rw [he, hw1])⟩
  else if h2 : e.1 < 2 + eL then
    let e' : Fin eL := ⟨e.1 - 2, by omega⟩
    have he : e = embEL e' := Fin.ext (by rw [hembEL]; dsimp [e']; omega)
    aL e' ⟨p.1, Nat.lt_of_lt_of_eq p.2 (by rw [he, hwL])⟩
  else
    let e' : Fin eR := ⟨e.1 - (2 + eL), by omega⟩
    have he : e = embER e' := Fin.ext (by rw [hembER]; dsimp [e']; omega)
    aR e' ⟨p.1, Nat.lt_of_lt_of_eq p.2 (by rw [he, hwR])⟩

private lemma part4c_mkAssign_e0 {eL eR nInt WL WR w_min : ℕ}
    {ewL : Fin eL → ℕ} {ewR : Fin eR → ℕ} {edgeW : Fin nInt → ℕ}
    (hnI : nInt = 2 + eL + eR)
    (e0Idx e1Idx : Fin nInt) (he0 : e0Idx.1 = 0) (he1 : e1Idx.1 = 1)
    (embEL : Fin eL → Fin nInt) (hembEL : ∀ e, (embEL e).1 = 2 + e.1)
    (embER : Fin eR → Fin nInt) (hembER : ∀ e, (embER e).1 = 2 + eL + e.1)
    (hw0 : edgeW e0Idx = max WL w_min) (hw1 : edgeW e1Idx = max WR w_min)
    (hwL : ∀ e, edgeW (embEL e) = ewL e) (hwR : ∀ e, edgeW (embER e) = ewR e)
    (bL bR aL aR) (p : Fin (max WL w_min)) :
    part4c_mkAssign hnI e0Idx e1Idx he0 he1 embEL hembEL embER hembER hw0 hw1 hwL hwR
      bL bR aL aR e0Idx ⟨p.1, by rw [hw0]; exact p.2⟩ = bL p := by
  unfold part4c_mkAssign; rw [dif_pos he0]

private lemma part4c_mkAssign_e1 {eL eR nInt WL WR w_min : ℕ}
    {ewL : Fin eL → ℕ} {ewR : Fin eR → ℕ} {edgeW : Fin nInt → ℕ}
    (hnI : nInt = 2 + eL + eR)
    (e0Idx e1Idx : Fin nInt) (he0 : e0Idx.1 = 0) (he1 : e1Idx.1 = 1)
    (embEL : Fin eL → Fin nInt) (hembEL : ∀ e, (embEL e).1 = 2 + e.1)
    (embER : Fin eR → Fin nInt) (hembER : ∀ e, (embER e).1 = 2 + eL + e.1)
    (hw0 : edgeW e0Idx = max WL w_min) (hw1 : edgeW e1Idx = max WR w_min)
    (hwL : ∀ e, edgeW (embEL e) = ewL e) (hwR : ∀ e, edgeW (embER e) = ewR e)
    (bL bR aL aR) (p : Fin (max WR w_min)) :
    part4c_mkAssign hnI e0Idx e1Idx he0 he1 embEL hembEL embER hembER hw0 hw1 hwL hwR
      bL bR aL aR e1Idx ⟨p.1, by rw [hw1]; exact p.2⟩ = bR p := by
  unfold part4c_mkAssign; rw [dif_neg (show e1Idx.1 ≠ 0 by omega), dif_pos he1]

private lemma part4c_mkAssign_eL {eL eR nInt WL WR w_min : ℕ}
    {ewL : Fin eL → ℕ} {ewR : Fin eR → ℕ} {edgeW : Fin nInt → ℕ}
    (hnI : nInt = 2 + eL + eR)
    (e0Idx e1Idx : Fin nInt) (he0 : e0Idx.1 = 0) (he1 : e1Idx.1 = 1)
    (embEL : Fin eL → Fin nInt) (hembEL : ∀ e, (embEL e).1 = 2 + e.1)
    (embER : Fin eR → Fin nInt) (hembER : ∀ e, (embER e).1 = 2 + eL + e.1)
    (hw0 : edgeW e0Idx = max WL w_min) (hw1 : edgeW e1Idx = max WR w_min)
    (hwL : ∀ e, edgeW (embEL e) = ewL e) (hwR : ∀ e, edgeW (embER e) = ewR e)
    (bL bR aL aR) (e : Fin eL) (p : Fin (ewL e)) :
    part4c_mkAssign hnI e0Idx e1Idx he0 he1 embEL hembEL embER hembER hw0 hw1 hwL hwR
      bL bR aL aR (embEL e) ⟨p.1, by rw [hwL]; exact p.2⟩ = aL e p := by
  unfold part4c_mkAssign
  have h1 : (embEL e).1 ≠ 0 := by rw [hembEL]; omega
  have h2 : (embEL e).1 ≠ 1 := by rw [hembEL]; omega
  have h3 : (embEL e).1 < 2 + eL := by rw [hembEL]; omega
  rw [dif_neg h1, dif_neg h2, dif_pos h3]
  have hcast : ∀ {x y : Fin eL} (h : x = y) (p : Fin (ewL x)) (q : Fin (ewL y)), p.1 = q.1 → aL x p = aL y q := by
    rintro x _ rfl p q h; exact congrArg (aL x) (Fin.ext h)
  exact hcast (Fin.ext (by dsimp; rw [hembEL]; omega)) _ _ rfl

private lemma part4c_mkAssign_eR {eL eR nInt WL WR w_min : ℕ}
    {ewL : Fin eL → ℕ} {ewR : Fin eR → ℕ} {edgeW : Fin nInt → ℕ}
    (hnI : nInt = 2 + eL + eR)
    (e0Idx e1Idx : Fin nInt) (he0 : e0Idx.1 = 0) (he1 : e1Idx.1 = 1)
    (embEL : Fin eL → Fin nInt) (hembEL : ∀ e, (embEL e).1 = 2 + e.1)
    (embER : Fin eR → Fin nInt) (hembER : ∀ e, (embER e).1 = 2 + eL + e.1)
    (hw0 : edgeW e0Idx = max WL w_min) (hw1 : edgeW e1Idx = max WR w_min)
    (hwL : ∀ e, edgeW (embEL e) = ewL e) (hwR : ∀ e, edgeW (embER e) = ewR e)
    (bL bR aL aR) (e : Fin eR) (p : Fin (ewR e)) :
    part4c_mkAssign hnI e0Idx e1Idx he0 he1 embEL hembEL embER hembER hw0 hw1 hwL hwR
      bL bR aL aR (embER e) ⟨p.1, by rw [hwR]; exact p.2⟩ = aR e p := by
  unfold part4c_mkAssign
  have h1 : (embER e).1 ≠ 0 := by rw [hembER]; omega
  have h2 : (embER e).1 ≠ 1 := by rw [hembER]; omega
  have h3 : ¬ (embER e).1 < 2 + eL := by rw [hembER]; omega
  rw [dif_neg h1, dif_neg h2, dif_neg h3]
  have hcast : ∀ {x y : Fin eR} (h : x = y) (p : Fin (ewR x)) (q : Fin (ewR y)), p.1 = q.1 → aR x p = aR y q := by
    rintro x _ rfl p q h; exact congrArg (aR x) (Fin.ext h)
  exact hcast (Fin.ext (by dsimp; rw [hembER]; omega)) _ _ rfl

private def part4c_eAssign {eL eR nInt WL WR w_min : ℕ}
    {ewL : Fin eL → ℕ} {ewR : Fin eR → ℕ} {edgeW : Fin nInt → ℕ}
    (hnI : nInt = 2 + eL + eR)
    (e0Idx e1Idx : Fin nInt) (he0 : e0Idx.1 = 0) (he1 : e1Idx.1 = 1)
    (embEL : Fin eL → Fin nInt) (hembEL : ∀ e, (embEL e).1 = 2 + e.1)
    (embER : Fin eR → Fin nInt) (hembER : ∀ e, (embER e).1 = 2 + eL + e.1)
    (hw0 : edgeW e0Idx = max WL w_min) (hw1 : edgeW e1Idx = max WR w_min)
    (hwL : ∀ e, edgeW (embEL e) = ewL e) (hwR : ∀ e, edgeW (embER e) = ewR e) :
    ((Fin (max WL w_min) → Bool) × (Fin (max WR w_min) → Bool) ×
      (∀ e : Fin eL, Fin (ewL e) → Bool) × (∀ e : Fin eR, Fin (ewR e) → Bool)) ≃
    (∀ e : Fin nInt, Fin (edgeW e) → Bool) where
  toFun x := part4c_mkAssign hnI e0Idx e1Idx he0 he1 embEL hembEL embER hembER hw0 hw1 hwL hwR
    x.1 x.2.1 x.2.2.1 x.2.2.2
  invFun a :=
    (fun p => a e0Idx ⟨p.1, by rw [hw0]; exact p.2⟩,
     fun p => a e1Idx ⟨p.1, by rw [hw1]; exact p.2⟩,
     fun e p => a (embEL e) ⟨p.1, by rw [hwL]; exact p.2⟩,
     fun e p => a (embER e) ⟨p.1, by rw [hwR]; exact p.2⟩)
  left_inv := fun ⟨bL, bR, aL, aR⟩ =>
    Prod.ext (funext fun p => part4c_mkAssign_e0 hnI e0Idx e1Idx he0 he1 embEL hembEL embER hembER hw0 hw1 hwL hwR bL bR aL aR p)
      (Prod.ext (funext fun p => part4c_mkAssign_e1 hnI e0Idx e1Idx he0 he1 embEL hembEL embER hembER hw0 hw1 hwL hwR bL bR aL aR p)
        (Prod.ext (funext fun e => funext fun p => part4c_mkAssign_eL hnI e0Idx e1Idx he0 he1 embEL hembEL embER hembER hw0 hw1 hwL hwR bL bR aL aR e p)
          (funext fun e => funext fun p => part4c_mkAssign_eR hnI e0Idx e1Idx he0 he1 embEL hembEL embER hembER hw0 hw1 hwL hwR bL bR aL aR e p)))
  right_inv a := by
    have hcastA : ∀ {x y : Fin nInt} (h : x = y) (p : Fin (edgeW x)) (q : Fin (edgeW y)), p.1 = q.1 → a x p = a y q := by
      rintro x _ rfl p q h; exact congrArg (a x) (Fin.ext h)
    funext e p; dsimp only; unfold part4c_mkAssign
    by_cases h0 : e.1 = 0
    · rw [dif_pos h0]; exact hcastA (Fin.ext (he0.trans h0.symm)) _ _ rfl
    · rw [dif_neg h0]
      by_cases h1 : e.1 = 1
      · rw [dif_pos h1]; exact hcastA (Fin.ext (he1.trans h1.symm)) _ _ rfl
      · rw [dif_neg h1]
        by_cases h2 : e.1 < 2 + eL
        · rw [dif_pos h2]; exact hcastA (Fin.ext (by rw [hembEL]; dsimp; omega)) _ _ rfl
        · rw [dif_neg h2]; exact hcastA (Fin.ext (by rw [hembER]; dsimp; omega)) _ _ rfl

private def part4c_eNodes {nL nR nNodes : ℕ} (hnN : nNodes = 1 + nL + nR)
    (rootIdx : Fin nNodes) (hroot0 : rootIdx.1 = 0)
    (inL : Fin nL → Fin nNodes) (hinL : ∀ u, (inL u).1 = 1 + u.1)
    (inR : Fin nR → Fin nNodes) (hinR : ∀ u, (inR u).1 = 1 + nL + u.1) :
    Unit ⊕ (Fin nL ⊕ Fin nR) ≃ Fin nNodes where
  toFun := Sum.elim (fun _ => rootIdx) (Sum.elim inL inR)
  invFun u :=
    if h0 : u.1 = 0 then Sum.inl ()
    else if hL : u.1 < 1 + nL then Sum.inr (Sum.inl ⟨u.1 - 1, by omega⟩)
    else Sum.inr (Sum.inr ⟨u.1 - (1 + nL), by omega⟩)
  left_inv x := by
    rcases x with ⟨⟩ | (u | u)
    · dsimp only [Sum.elim_inl]; rw [dif_pos hroot0]
    · dsimp only [Sum.elim_inr, Sum.elim_inl]
      have h0 : (inL u).1 ≠ 0 := by rw [hinL]; omega
      have hL : (inL u).1 < 1 + nL := by rw [hinL]; omega
      rw [dif_neg h0, dif_pos hL]
      congr 2; exact Fin.ext (by dsimp; rw [hinL]; omega)
    · dsimp only [Sum.elim_inr]
      have h0 : (inR u).1 ≠ 0 := by rw [hinR]; omega
      have hL : ¬ (inR u).1 < 1 + nL := by rw [hinR]; omega
      rw [dif_neg h0, dif_neg hL]
      congr 2; exact Fin.ext (by dsimp; rw [hinR]; omega)
  right_inv u := by
    by_cases h0 : u.1 = 0
    · dsimp only; rw [dif_pos h0]; exact Fin.ext (hroot0.trans h0.symm)
    · by_cases hL : u.1 < 1 + nL
      · dsimp only; rw [dif_neg h0, dif_pos hL]
        dsimp only [Sum.elim_inr, Sum.elim_inl]; exact Fin.ext (by rw [hinL]; dsimp; omega)
      · dsimp only; rw [dif_neg h0, dif_neg hL]
        dsimp only [Sum.elim_inr]; exact Fin.ext (by rw [hinR]; dsimp; omega)

private def part4c_rootTable {K : Type} [Field K]
    {k kL kR w_min nNodes nInt : ℕ} (hkk : k = kL + kR)
    {w : Fin k → ℕ} {rootIdx : Fin nNodes} {leafIdx : Fin k → Fin nNodes}
    {edgeEnd : Fin nInt → Fin nNodes × Fin nNodes} {edgeW : Fin nInt → ℕ}
    {inL_rL inR_rR : Fin nNodes}
    (e0Idx e1Idx : Fin nInt)
    (hend0 : edgeEnd e0Idx = (rootIdx, inL_rL))
    (hend1 : edgeEnd e1Idx = (rootIdx, inR_rR))
    (hw0 : edgeW e0Idx = max (∑ i : Fin kL, w (Fin.cast hkk.symm (Fin.castAdd kR i))) w_min)
    (hw1 : edgeW e1Idx = max (∑ i : Fin kR, w (Fin.cast hkk.symm (Fin.natAdd kL i))) w_min)
    (hubTable : (∀ i : Fin k, Fin (w i) → Bool) → K)
    (incE : ∀ e : Fin nInt, (edgeEnd e).1 = rootIdx ∨ (edgeEnd e).2 = rootIdx → Fin (edgeW e) → Bool)
    (_incL : ∀ i : Fin k, leafIdx i = rootIdx → Fin (max (w i) w_min) → Bool) : K :=
  let wL : Fin kL → ℕ := fun i => w (Fin.cast hkk.symm (Fin.castAdd kR i))
  let wR : Fin kR → ℕ := fun i => w (Fin.cast hkk.symm (Fin.natAdd kL i))
  let bL : Fin (max (∑ i : Fin kL, wL i) w_min) → Bool := fun p =>
    incE e0Idx (Or.inl (by rw [hend0])) ⟨p.1, by rw [hw0]; exact p.2⟩
  let bR : Fin (max (∑ i : Fin kR, wR i) w_min) → Bool := fun p =>
    incE e1Idx (Or.inl (by rw [hend1])) ⟨p.1, by rw [hw1]; exact p.2⟩
  hubTable (fun i p =>
    if hi : i.1 < kL then
      unpackBits wL (fun q => bL ⟨q.1, lt_of_lt_of_le q.2 (le_max_left _ _)⟩) ⟨i.1, hi⟩ p
    else
      unpackBits wR (fun q => bR ⟨q.1, lt_of_lt_of_le q.2 (le_max_left _ _)⟩)
        ⟨i.1 - kL, by have := i.2; omega⟩
        ⟨p.1, by dsimp only [wR]; have hidx : Fin.cast hkk.symm (Fin.natAdd kL ⟨i.1 - kL, by have := i.2; omega⟩) = i := Fin.ext (by simp; omega); rw [hidx]; exact p.2⟩)

private def part4c_nonRootTable {K : Type} [Field K]
    {k kL kR w_min nL eL nR eR nNodes nInt : ℕ}
    (hkk : k = kL + kR) (hnN : nNodes = 1 + nL + nR)
    {w : Fin k → ℕ}
    {rL : Fin nL} {lfL : Fin kL → Fin nL} {endL : Fin eL → Fin nL × Fin nL} {ewL : Fin eL → ℕ}
    {rR : Fin nR} {lfR : Fin kR → Fin nR} {endR : Fin eR → Fin nR × Fin nR} {ewR : Fin eR → ℕ}
    {rootIdx : Fin nNodes} (hroot0 : rootIdx.1 = 0)
    {inL : Fin nL → Fin nNodes} (hinL : ∀ u, (inL u).1 = 1 + u.1)
    {inR : Fin nR → Fin nNodes} (hinR : ∀ u, (inR u).1 = 1 + nL + u.1)
    (e0Idx e1Idx : Fin nInt)
    (embEL : Fin eL → Fin nInt) (embER : Fin eR → Fin nInt)
    {leafIdx : Fin k → Fin nNodes}
    {edgeEnd : Fin nInt → Fin nNodes × Fin nNodes}
    {edgeW : Fin nInt → ℕ}
    (hlfL : ∀ i : Fin kL, leafIdx (Fin.cast hkk.symm (Fin.castAdd kR i)) = inL (lfL i))
    (hlfR : ∀ i : Fin kR, leafIdx (Fin.cast hkk.symm (Fin.natAdd kL i)) = inR (lfR i))
    (hend0 : edgeEnd e0Idx = (rootIdx, inL rL))
    (hend1 : edgeEnd e1Idx = (rootIdx, inR rR))
    (hendL : ∀ e : Fin eL, edgeEnd (embEL e) = (inL (endL e).1, inL (endL e).2))
    (hendR : ∀ e : Fin eR, edgeEnd (embER e) = (inR (endR e).1, inR (endR e).2))
    (hw0 : edgeW e0Idx = max (∑ i : Fin kL, w (Fin.cast hkk.symm (Fin.castAdd kR i))) w_min)
    (hw1 : edgeW e1Idx = max (∑ i : Fin kR, w (Fin.cast hkk.symm (Fin.natAdd kL i))) w_min)
    (hwL : ∀ e : Fin eL, edgeW (embEL e) = ewL e)
    (hwR : ∀ e : Fin eR, edgeW (embER e) = ewR e)
    (nrL : ∀ (u : Fin nL), u ≠ rL →
      (∀ e : Fin eL, (endL e).1 = u ∨ (endL e).2 = u → Fin (ewL e) → Bool) →
      (∀ i : Fin kL, lfL i = u → Fin (max (w (Fin.cast hkk.symm (Fin.castAdd kR i))) w_min) → Bool) → K)
    (rtL : ((∀ i : Fin kL, Fin (w (Fin.cast hkk.symm (Fin.castAdd kR i))) → Bool) → K) →
      (∀ e : Fin eL, (endL e).1 = rL ∨ (endL e).2 = rL → Fin (ewL e) → Bool) →
      (∀ i : Fin kL, lfL i = rL → Fin (max (w (Fin.cast hkk.symm (Fin.castAdd kR i))) w_min) → Bool) → K)
    (nrR : ∀ (u : Fin nR), u ≠ rR →
      (∀ e : Fin eR, (endR e).1 = u ∨ (endR e).2 = u → Fin (ewR e) → Bool) →
      (∀ i : Fin kR, lfR i = u → Fin (max (w (Fin.cast hkk.symm (Fin.natAdd kL i))) w_min) → Bool) → K)
    (rtR : ((∀ i : Fin kR, Fin (w (Fin.cast hkk.symm (Fin.natAdd kL i))) → Bool) → K) →
      (∀ e : Fin eR, (endR e).1 = rR ∨ (endR e).2 = rR → Fin (ewR e) → Bool) →
      (∀ i : Fin kR, lfR i = rR → Fin (max (w (Fin.cast hkk.symm (Fin.natAdd kL i))) w_min) → Bool) → K)
    (u : Fin nNodes) (hu_ne : u ≠ rootIdx)
    (incE : ∀ e : Fin nInt, (edgeEnd e).1 = u ∨ (edgeEnd e).2 = u → Fin (edgeW e) → Bool)
    (incL : ∀ i : Fin k, leafIdx i = u → Fin (max (w i) w_min) → Bool) : K :=
  have hu0 : u.1 ≠ 0 := fun h => hu_ne (Fin.ext (h.trans hroot0.symm))
  let wL : Fin kL → ℕ := fun i => w (Fin.cast hkk.symm (Fin.castAdd kR i))
  let wR : Fin kR → ℕ := fun i => w (Fin.cast hkk.symm (Fin.natAdd kL i))
  if hL : u.1 < 1 + nL then
    let u' : Fin nL := ⟨u.1 - 1, by omega⟩
    have hu : u = inL u' := Fin.ext (by rw [hinL]; dsimp [u']; omega)
    let incEL : ∀ e : Fin eL, (endL e).1 = u' ∨ (endL e).2 = u' → Fin (ewL e) → Bool := fun e he p =>
      incE (embEL e) (by rw [hu, hendL]; rcases he with h | h <;> [left; right] <;> exact congrArg inL h)
        ⟨p.1, by rw [hwL]; exact p.2⟩
    let incLL : ∀ i : Fin kL, lfL i = u' → Fin (max (wL i) w_min) → Bool := fun i hi p =>
      incL (Fin.cast hkk.symm (Fin.castAdd kR i)) (((hlfL i).trans (congrArg inL hi)).trans hu.symm) p
    if hrl : u' = rL then
      let bL : Fin (max (∑ i : Fin kL, wL i) w_min) → Bool := fun p =>
        incE e0Idx (Or.inr (by rw [hend0, hu, hrl])) ⟨p.1, by rw [hw0]; exact p.2⟩
      rtL (part4c_hub wL w_min bL) (fun e he => incEL e (hrl ▸ he)) (fun i hi => incLL i (hrl ▸ hi))
    else nrL u' hrl incEL incLL
  else
    let u' : Fin nR := ⟨u.1 - (1 + nL), by have := u.2; omega⟩
    have hu : u = inR u' := Fin.ext (by rw [hinR]; dsimp [u']; omega)
    let incER : ∀ e : Fin eR, (endR e).1 = u' ∨ (endR e).2 = u' → Fin (ewR e) → Bool := fun e he p =>
      incE (embER e) (by rw [hu, hendR]; rcases he with h | h <;> [left; right] <;> exact congrArg inR h)
        ⟨p.1, by rw [hwR]; exact p.2⟩
    let incLR : ∀ i : Fin kR, lfR i = u' → Fin (max (wR i) w_min) → Bool := fun i hi p =>
      incL (Fin.cast hkk.symm (Fin.natAdd kL i)) (((hlfR i).trans (congrArg inR hi)).trans hu.symm) p
    if hrr : u' = rR then
      let bR : Fin (max (∑ i : Fin kR, wR i) w_min) → Bool := fun p =>
        incE e1Idx (Or.inr (by rw [hend1, hu, hrr])) ⟨p.1, by rw [hw1]; exact p.2⟩
      rtR (part4c_hub wR w_min bR) (fun e he => incER e (hrr ▸ he)) (fun i hi => incLR i (hrr ▸ hi))
    else nrR u' hrr incER incLR

/-- Standalone contraction merge step for `part4c_tree_aux` (zero `omega` in signature, top-level defs). -/
private lemma part4c_merge_eval
    {K : Type} [Field K]
    (k kL kR w_min : ℕ) (hkk : k = kL + kR)
    (w : Fin k → ℕ)
    (nL eL nR eR : ℕ)
    (rL : Fin nL) (lfL : Fin kL → Fin nL) (endL : Fin eL → Fin nL × Fin nL) (ewL : Fin eL → ℕ)
    (rR : Fin nR) (lfR : Fin kR → Fin nR) (endR : Fin eR → Fin nR × Fin nR) (ewR : Fin eR → ℕ)
    (nNodes nInt : ℕ) (hnN : nNodes = 1 + nL + nR) (hnI : nInt = 2 + eL + eR)
    (rootIdx : Fin nNodes) (hroot0 : rootIdx.1 = 0)
    (inL : Fin nL → Fin nNodes) (hinL : ∀ u, (inL u).1 = 1 + u.1)
    (inR : Fin nR → Fin nNodes) (hinR : ∀ u, (inR u).1 = 1 + nL + u.1)
    (e0Idx e1Idx : Fin nInt) (he0 : e0Idx.1 = 0) (he1 : e1Idx.1 = 1)
    (embEL : Fin eL → Fin nInt) (hembEL : ∀ e, (embEL e).1 = 2 + e.1)
    (embER : Fin eR → Fin nInt) (hembER : ∀ e, (embER e).1 = 2 + eL + e.1)
    (leafIdx : Fin k → Fin nNodes)
    (edgeEnd : Fin nInt → Fin nNodes × Fin nNodes)
    (edgeW : Fin nInt → ℕ)
    (hlfL : ∀ i : Fin kL, leafIdx (Fin.cast hkk.symm (Fin.castAdd kR i)) = inL (lfL i))
    (hlfR : ∀ i : Fin kR, leafIdx (Fin.cast hkk.symm (Fin.natAdd kL i)) = inR (lfR i))
    (hend0 : edgeEnd e0Idx = (rootIdx, inL rL))
    (hend1 : edgeEnd e1Idx = (rootIdx, inR rR))
    (hendL : ∀ e : Fin eL, edgeEnd (embEL e) = (inL (endL e).1, inL (endL e).2))
    (hendR : ∀ e : Fin eR, edgeEnd (embER e) = (inR (endR e).1, inR (endR e).2))
    (hw0 : edgeW e0Idx = max (∑ i : Fin kL, w (Fin.cast hkk.symm (Fin.castAdd kR i))) w_min)
    (hw1 : edgeW e1Idx = max (∑ i : Fin kR, w (Fin.cast hkk.symm (Fin.natAdd kL i))) w_min)
    (hwL : ∀ e : Fin eL, edgeW (embEL e) = ewL e)
    (hwR : ∀ e : Fin eR, edgeW (embER e) = ewR e)
    (nrL : ∀ (u : Fin nL), u ≠ rL →
      (∀ e : Fin eL, (endL e).1 = u ∨ (endL e).2 = u → Fin (ewL e) → Bool) →
      (∀ i : Fin kL, lfL i = u → Fin (max (w (Fin.cast hkk.symm (Fin.castAdd kR i))) w_min) → Bool) → K)
    (rtL : ((∀ i : Fin kL, Fin (w (Fin.cast hkk.symm (Fin.castAdd kR i))) → Bool) → K) →
      (∀ e : Fin eL, (endL e).1 = rL ∨ (endL e).2 = rL → Fin (ewL e) → Bool) →
      (∀ i : Fin kL, lfL i = rL → Fin (max (w (Fin.cast hkk.symm (Fin.castAdd kR i))) w_min) → Bool) → K)
    (hL_eval : ∀ (hubTable : (∀ i : Fin kL, Fin (w (Fin.cast hkk.symm (Fin.castAdd kR i))) → Bool) → K)
      (ext : ∀ i : Fin kL, Fin (max (w (Fin.cast hkk.symm (Fin.castAdd kR i))) w_min) → Bool),
      (∑ assign : ∀ e : Fin eL, Fin (ewL e) → Bool,
        ∏ u : Fin nL,
          if hu : u = rL then rtL hubTable (fun e _ => assign e) (fun i _ => ext i)
          else nrL u hu (fun e _ => assign e) (fun i _ => ext i)) =
      if ∀ (i : Fin kL) (p : Fin (max (w (Fin.cast hkk.symm (Fin.castAdd kR i))) w_min)),
          w (Fin.cast hkk.symm (Fin.castAdd kR i)) ≤ p.1 → ext i p = false then
        hubTable (fun i p => ext i ⟨p.1, lt_of_lt_of_le p.2 (le_max_left _ _)⟩)
      else 0)
    (nrR : ∀ (u : Fin nR), u ≠ rR →
      (∀ e : Fin eR, (endR e).1 = u ∨ (endR e).2 = u → Fin (ewR e) → Bool) →
      (∀ i : Fin kR, lfR i = u → Fin (max (w (Fin.cast hkk.symm (Fin.natAdd kL i))) w_min) → Bool) → K)
    (rtR : ((∀ i : Fin kR, Fin (w (Fin.cast hkk.symm (Fin.natAdd kL i))) → Bool) → K) →
      (∀ e : Fin eR, (endR e).1 = rR ∨ (endR e).2 = rR → Fin (ewR e) → Bool) →
      (∀ i : Fin kR, lfR i = rR → Fin (max (w (Fin.cast hkk.symm (Fin.natAdd kL i))) w_min) → Bool) → K)
    (hR_eval : ∀ (hubTable : (∀ i : Fin kR, Fin (w (Fin.cast hkk.symm (Fin.natAdd kL i))) → Bool) → K)
      (ext : ∀ i : Fin kR, Fin (max (w (Fin.cast hkk.symm (Fin.natAdd kL i))) w_min) → Bool),
      (∑ assign : ∀ e : Fin eR, Fin (ewR e) → Bool,
        ∏ u : Fin nR,
          if hu : u = rR then rtR hubTable (fun e _ => assign e) (fun i _ => ext i)
          else nrR u hu (fun e _ => assign e) (fun i _ => ext i)) =
      if ∀ (i : Fin kR) (p : Fin (max (w (Fin.cast hkk.symm (Fin.natAdd kL i))) w_min)),
          w (Fin.cast hkk.symm (Fin.natAdd kL i)) ≤ p.1 → ext i p = false then
        hubTable (fun i p => ext i ⟨p.1, lt_of_lt_of_le p.2 (le_max_left _ _)⟩)
      else 0) :
    ∃ (nonRootTable : ∀ (u : Fin nNodes), u ≠ rootIdx →
        (∀ e : Fin nInt, (edgeEnd e).1 = u ∨ (edgeEnd e).2 = u → Fin (edgeW e) → Bool) →
        (∀ i : Fin k, leafIdx i = u → Fin (max (w i) w_min) → Bool) → K)
      (rootTable : ((∀ i : Fin k, Fin (w i) → Bool) → K) →
        (∀ e : Fin nInt, (edgeEnd e).1 = rootIdx ∨ (edgeEnd e).2 = rootIdx → Fin (edgeW e) → Bool) →
        (∀ i : Fin k, leafIdx i = rootIdx → Fin (max (w i) w_min) → Bool) → K),
      ∀ (hubTable : (∀ i : Fin k, Fin (w i) → Bool) → K)
        (ext : ∀ i : Fin k, Fin (max (w i) w_min) → Bool),
        (∑ assign : ∀ e : Fin nInt, Fin (edgeW e) → Bool,
          ∏ u : Fin nNodes,
            if hu : u = rootIdx then rootTable hubTable (fun e _ => assign e) (fun i _ => ext i)
            else nonRootTable u hu (fun e _ => assign e) (fun i _ => ext i)) =
        if ∀ (i : Fin k) (p : Fin (max (w i) w_min)), w i ≤ p.1 → ext i p = false then
          hubTable (fun i p => ext i ⟨p.1, lt_of_lt_of_le p.2 (le_max_left _ _)⟩)
        else 0 := by
  let wL : Fin kL → ℕ := fun i => w (Fin.cast hkk.symm (Fin.castAdd kR i))
  let wR : Fin kR → ℕ := fun i => w (Fin.cast hkk.symm (Fin.natAdd kL i))
  let WL : ℕ := ∑ i : Fin kL, wL i
  let WR : ℕ := ∑ i : Fin kR, wR i
  refine ⟨part4c_nonRootTable hkk hnN hroot0 hinL hinR e0Idx e1Idx embEL embER hlfL hlfR
      hend0 hend1 hendL hendR hw0 hw1 hwL hwR nrL rtL nrR rtR,
    part4c_rootTable hkk e0Idx e1Idx hend0 hend1 hw0 hw1, fun hubTable ext => ?_⟩
  let eAssign := part4c_eAssign hnI e0Idx e1Idx he0 he1 embEL hembEL embER hembER hw0 hw1 hwL hwR
  let eNodes := part4c_eNodes hnN rootIdx hroot0 inL hinL inR hinR
  let mkA := part4c_mkAssign hnI e0Idx e1Idx he0 he1 embEL hembEL embER hembER hw0 hw1 hwL hwR
  let rt := part4c_rootTable (leafIdx := leafIdx) hkk e0Idx e1Idx hend0 hend1 hw0 hw1 hubTable
  let nrt := part4c_nonRootTable hkk hnN hroot0 hinL hinR e0Idx e1Idx embEL embER hlfL hlfR
    hend0 hend1 hendL hendR hw0 hw1 hwL hwR nrL rtL nrR rtR
  rw [← Equiv.sum_comp eAssign]
  have hsum4 : ∀ f : ((Fin (max WL w_min) → Bool) × (Fin (max WR w_min) → Bool) ×
        (∀ e : Fin eL, Fin (ewL e) → Bool) × (∀ e : Fin eR, Fin (ewR e) → Bool)) → K,
      (∑ x, f x) = ∑ bL, ∑ bR, ∑ aL, ∑ aR, f (bL, bR, aL, aR) := fun f => by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun _ _ => ?_
    exact Fintype.sum_prod_type _
  rw [hsum4]
  let extL : ∀ i : Fin kL, Fin (max (wL i) w_min) → Bool := fun i => ext (Fin.cast hkk.symm (Fin.castAdd kR i))
  let extR : ∀ i : Fin kR, Fin (max (wR i) w_min) → Bool := fun i => ext (Fin.cast hkk.symm (Fin.natAdd kL i))
  let evalRoot (bL : Fin (max WL w_min) → Bool) (bR : Fin (max WR w_min) → Bool) : K :=
    hubTable (fun i p =>
      if hi : i.1 < kL then
        unpackBits wL (fun q => bL ⟨q.1, lt_of_lt_of_le q.2 (le_max_left _ _)⟩) ⟨i.1, hi⟩ p
      else
        unpackBits wR (fun q => bR ⟨q.1, lt_of_lt_of_le q.2 (le_max_left _ _)⟩) ⟨i.1 - kL, by have := i.2; omega⟩
          ⟨p.1, by dsimp only [wR]; have hidx : Fin.cast hkk.symm (Fin.natAdd kL ⟨i.1 - kL, by have := i.2; omega⟩) = i := Fin.ext (by simp; omega); rw [hidx]; exact p.2⟩)
  have hprod_eval : ∀ bL bR aL aR,
      (∏ u : Fin nNodes,
        if hu : u = rootIdx then rt (fun e _ => mkA bL bR aL aR e) (fun i _ => ext i)
        else nrt u hu (fun e _ => mkA bL bR aL aR e) (fun i _ => ext i)) =
      evalRoot bL bR *
      ((∏ u' : Fin nL,
        if hu : u' = rL then rtL (part4c_hub wL w_min bL) (fun e _ => aL e) (fun i _ => extL i)
        else nrL u' hu (fun e _ => aL e) (fun i _ => extL i)) *
       (∏ u' : Fin nR,
        if hu : u' = rR then rtR (part4c_hub wR w_min bR) (fun e _ => aR e) (fun i _ => extR i)
        else nrR u' hu (fun e _ => aR e) (fun i _ => extR i))) := by
    intro bL bR aL aR
    rw [← Equiv.prod_comp eNodes,
        Fintype.prod_sum_type, Fintype.prod_unique, Fintype.prod_sum_type]
    congr 1
    · change (if hu : rootIdx = rootIdx then rt (fun e _ => mkA bL bR aL aR e) (fun i _ => ext i)
        else nrt rootIdx hu (fun e _ => mkA bL bR aL aR e) (fun i _ => ext i)) = evalRoot bL bR
      rw [dif_pos rfl]
      unfold rt part4c_rootTable evalRoot
      dsimp only
      congr 1; funext i p
      by_cases hi : i.1 < kL
      · rw [dif_pos hi, dif_pos hi]
        have h1 : (fun q : Fin WL => mkA bL bR aL aR e0Idx ⟨q.1, by rw [hw0]; exact lt_of_lt_of_le q.2 (le_max_left _ _)⟩) =
            (fun q : Fin WL => bL ⟨q.1, lt_of_lt_of_le q.2 (le_max_left _ _)⟩) :=
          funext fun q => part4c_mkAssign_e0 hnI e0Idx e1Idx he0 he1 embEL hembEL embER hembER hw0 hw1 hwL hwR bL bR aL aR
            ⟨q.1, lt_of_lt_of_le q.2 (le_max_left _ _)⟩
        rw [h1]
      · rw [dif_neg hi, dif_neg hi]
        have h1 : (fun q : Fin WR => mkA bL bR aL aR e1Idx ⟨q.1, by rw [hw1]; exact lt_of_lt_of_le q.2 (le_max_left _ _)⟩) =
            (fun q : Fin WR => bR ⟨q.1, lt_of_lt_of_le q.2 (le_max_left _ _)⟩) :=
          funext fun q => part4c_mkAssign_e1 hnI e0Idx e1Idx he0 he1 embEL hembEL embER hembER hw0 hw1 hwL hwR bL bR aL aR
            ⟨q.1, lt_of_lt_of_le q.2 (le_max_left _ _)⟩
        rw [h1]
    · congr 1
      · refine Finset.prod_congr rfl fun u' _ => ?_
        change (if hu : inL u' = rootIdx then _ else nrt (inL u') hu (fun e _ => mkA bL bR aL aR e) (fun i _ => ext i)) = _
        have hne0 : inL u' ≠ rootIdx := fun h => by have := congrArg Fin.val h; rw [hinL, hroot0] at this; omega
        rw [dif_neg hne0]
        unfold nrt part4c_nonRootTable
        have hltL : (inL u').1 < 1 + nL := by rw [hinL]; omega
        rw [dif_pos hltL]
        have hsub_u' : (⟨(inL u').1 - 1, by omega⟩ : Fin nL) = u' := Fin.ext (by dsimp; rw [hinL]; omega)
        have hnrL_congr : ∀ (v' : Fin nL) (hv : v' = u')
            (inc1 : ∀ e : Fin eL, (endL e).1 = v' ∨ (endL e).2 = v' → Fin (ewL e) → Bool)
            (inc2 : ∀ i : Fin kL, lfL i = v' → Fin (max (wL i) w_min) → Bool),
            (∀ e h1 p, inc1 e h1 p = aL e p) →
            (∀ i h1 p, inc2 i h1 p = extL i p) →
            (if hrl : v' = rL then
              rtL (part4c_hub wL w_min (fun p => mkA bL bR aL aR e0Idx ⟨p.1, by rw [hw0]; exact p.2⟩))
                (fun e he => inc1 e (hrl ▸ he)) (fun i hi => inc2 i (hrl ▸ hi))
             else nrL v' hrl inc1 inc2) =
            (if hu : u' = rL then rtL (part4c_hub wL w_min bL) (fun e _ => aL e) (fun i _ => extL i)
             else nrL u' hu (fun e _ => aL e) (fun i _ => extL i)) := by
          intro v' hv inc1 inc2 h1 h2; subst hv
          by_cases hrl : v' = rL
          · rw [dif_pos hrl, dif_pos hrl]; congr 1
            · funext fL; congr 1; funext p
              exact part4c_mkAssign_e0 hnI e0Idx e1Idx he0 he1 embEL hembEL embER hembER hw0 hw1 hwL hwR bL bR aL aR p
            · funext e he p; exact h1 e _ p
            · funext i hi p; exact h2 i _ p
          · rw [dif_neg hrl, dif_neg hrl]; congr 1
            · funext e he p; exact h1 e he p
            · funext i hi p; exact h2 i hi p
        exact hnrL_congr _ hsub_u' _ _
          (fun e _ p => part4c_mkAssign_eL hnI e0Idx e1Idx he0 he1 embEL hembEL embER hembER hw0 hw1 hwL hwR bL bR aL aR e p)
          (fun _ _ _ => rfl)
      · refine Finset.prod_congr rfl fun u' _ => ?_
        change (if hu : inR u' = rootIdx then _ else nrt (inR u') hu (fun e _ => mkA bL bR aL aR e) (fun i _ => ext i)) = _
        have hne0 : inR u' ≠ rootIdx := fun h => by have := congrArg Fin.val h; rw [hinR, hroot0] at this; omega
        rw [dif_neg hne0]
        unfold nrt part4c_nonRootTable
        have hgeL : ¬ (inR u').1 < 1 + nL := by rw [hinR]; omega
        rw [dif_neg hgeL]
        have hsub_u' : (⟨(inR u').1 - (1 + nL), by omega⟩ : Fin nR) = u' := Fin.ext (by dsimp; rw [hinR]; omega)
        have hnrR_congr : ∀ (v' : Fin nR) (hv : v' = u')
            (inc1 : ∀ e : Fin eR, (endR e).1 = v' ∨ (endR e).2 = v' → Fin (ewR e) → Bool)
            (inc2 : ∀ i : Fin kR, lfR i = v' → Fin (max (wR i) w_min) → Bool),
            (∀ e h1 p, inc1 e h1 p = aR e p) →
            (∀ i h1 p, inc2 i h1 p = extR i p) →
            (if hrr : v' = rR then
              rtR (part4c_hub wR w_min (fun p => mkA bL bR aL aR e1Idx ⟨p.1, by rw [hw1]; exact p.2⟩))
                (fun e he => inc1 e (hrr ▸ he)) (fun i hi => inc2 i (hrr ▸ hi))
             else nrR v' hrr inc1 inc2) =
            (if hu : u' = rR then rtR (part4c_hub wR w_min bR) (fun e _ => aR e) (fun i _ => extR i)
             else nrR u' hu (fun e _ => aR e) (fun i _ => extR i)) := by
          intro v' hv inc1 inc2 h1 h2; subst hv
          by_cases hrr : v' = rR
          · rw [dif_pos hrr, dif_pos hrr]; congr 1
            · funext fR; congr 1; funext p
              exact part4c_mkAssign_e1 hnI e0Idx e1Idx he0 he1 embEL hembEL embER hembER hw0 hw1 hwL hwR bL bR aL aR p
            · funext e he p; exact h1 e _ p
            · funext i hi p; exact h2 i _ p
          · rw [dif_neg hrr, dif_neg hrr]; congr 1
            · funext e he p; exact h1 e he p
            · funext i hi p; exact h2 i hi p
        exact hnrR_congr _ hsub_u' _ _
          (fun e _ p => part4c_mkAssign_eR hnI e0Idx e1Idx he0 he1 embEL hembEL embER hembER hw0 hw1 hwL hwR bL bR aL aR e p)
          (fun _ _ _ => rfl)
  have hstep : ∀ bL bR,
      (∑ aL : ∀ e : Fin eL, Fin (ewL e) → Bool, ∑ aR : ∀ e : Fin eR, Fin (ewR e) → Bool,
        ∏ u : Fin nNodes,
          if hu : u = rootIdx then rt (fun e _ => mkA bL bR aL aR e) (fun i _ => ext i)
          else nrt u hu (fun e _ => mkA bL bR aL aR e) (fun i _ => ext i)) =
      evalRoot bL bR *
      ((if ∀ (i : Fin kL) (p : Fin (max (wL i) w_min)), wL i ≤ p.1 → extL i p = false then
          part4c_hub wL w_min bL (fun i p => extL i ⟨p.1, lt_of_lt_of_le p.2 (le_max_left _ _)⟩)
        else 0) *
       (if ∀ (i : Fin kR) (p : Fin (max (wR i) w_min)), wR i ≤ p.1 → extR i p = false then
          part4c_hub wR w_min bR (fun i p => extR i ⟨p.1, lt_of_lt_of_le p.2 (le_max_left _ _)⟩)
        else 0)) := by
    intro bL bR
    rw [Finset.sum_congr rfl fun aL _ => Finset.sum_congr rfl fun aR _ => hprod_eval bL bR aL aR]
    have hfactor : ∀ aL : ∀ e : Fin eL, Fin (ewL e) → Bool,
        (∑ aR : ∀ e : Fin eR, Fin (ewR e) → Bool,
          evalRoot bL bR *
          ((∏ u' : Fin nL,
              if hu : u' = rL then rtL (part4c_hub wL w_min bL) (fun e _ => aL e) (fun i _ => extL i)
              else nrL u' hu (fun e _ => aL e) (fun i _ => extL i)) *
           (∏ u' : Fin nR,
              if hu : u' = rR then rtR (part4c_hub wR w_min bR) (fun e _ => aR e) (fun i _ => extR i)
              else nrR u' hu (fun e _ => aR e) (fun i _ => extR i)))) =
        evalRoot bL bR *
        ((∏ u' : Fin nL,
            if hu : u' = rL then rtL (part4c_hub wL w_min bL) (fun e _ => aL e) (fun i _ => extL i)
            else nrL u' hu (fun e _ => aL e) (fun i _ => extL i)) *
         (∑ aR : ∀ e : Fin eR, Fin (ewR e) → Bool,
            ∏ u' : Fin nR,
              if hu : u' = rR then rtR (part4c_hub wR w_min bR) (fun e _ => aR e) (fun i _ => extR i)
              else nrR u' hu (fun e _ => aR e) (fun i _ => extR i))) := fun aL => by
      rw [← Finset.mul_sum, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl fun aL _ => hfactor aL, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hL_eval (part4c_hub wL w_min bL) extL, hR_eval (part4c_hub wR w_min bR) extR]
  change (∑ bL : Fin (max WL w_min) → Bool, ∑ bR : Fin (max WR w_min) → Bool,
      ∑ aL : ∀ e : Fin eL, Fin (ewL e) → Bool, ∑ aR : ∀ e : Fin eR, Fin (ewR e) → Bool,
        ∏ u : Fin nNodes,
          if hu : u = rootIdx then rt (fun e _ => mkA bL bR aL aR e) (fun i _ => ext i)
          else nrt u hu (fun e _ => mkA bL bR aL aR e) (fun i _ => ext i)) = _
  rw [Finset.sum_congr rfl fun bL _ => Finset.sum_congr rfl fun bR _ => hstep bL bR]
  have hpad_iff :
      (∀ (i : Fin k) (p : Fin (max (w i) w_min)), w i ≤ p.1 → ext i p = false) ↔
      ((∀ (i : Fin kL) (p : Fin (max (wL i) w_min)), wL i ≤ p.1 → extL i p = false) ∧
       (∀ (i : Fin kR) (p : Fin (max (wR i) w_min)), wR i ≤ p.1 → extR i p = false)) := by
    constructor
    · intro h; exact ⟨fun i p hp => h (Fin.cast hkk.symm (Fin.castAdd kR i)) p hp,
        fun i p hp => h (Fin.cast hkk.symm (Fin.natAdd kL i)) p hp⟩
    · rintro ⟨hL, hR⟩ i p hp
      by_cases hi : i.1 < kL
      · exact hL ⟨i.1, hi⟩ p hp
      · have hcast_ext : ∀ (i₁ i₂ : Fin k) (h : i₁ = i₂) (p₁ : Fin (max (w i₁) w_min))
            (p₂ : Fin (max (w i₂) w_min)), p₁.1 = p₂.1 → ext i₁ p₁ = ext i₂ p₂ := by
          rintro i₁ _ rfl p₁ p₂ hp; exact congrArg (ext i₁) (Fin.ext hp)
        have hi_eq : Fin.cast hkk.symm (Fin.natAdd kL ⟨i.1 - kL, by have := i.2; omega⟩) = i :=
          Fin.ext (by simp; omega)
        have := hR ⟨i.1 - kL, by have := i.2; omega⟩
          ⟨p.1, by dsimp only [wR]; rw [hi_eq]; exact p.2⟩ (by dsimp only [wR]; rw [hi_eq]; exact hp)
        exact (hcast_ext _ _ hi_eq _ _ rfl).symm.trans this
  by_cases hc : ∀ (i : Fin k) (p : Fin (max (w i) w_min)), w i ≤ p.1 → ext i p = false
  · rw [if_pos hc]
    obtain ⟨hcL, hcR⟩ := hpad_iff.mp hc
    simp_rw [if_pos hcL, if_pos hcR]
    let bL0 : Fin (max WL w_min) → Bool := fun p =>
      if hp : p.1 < WL then packBits wL (fun i q => extL i ⟨q.1, lt_of_lt_of_le q.2 (le_max_left _ _)⟩) ⟨p.1, hp⟩
      else false
    let bR0 : Fin (max WR w_min) → Bool := fun p =>
      if hp : p.1 < WR then packBits wR (fun i q => extR i ⟨q.1, lt_of_lt_of_le q.2 (le_max_left _ _)⟩) ⟨p.1, hp⟩
      else false
    rw [Finset.sum_eq_single bL0]
    · rw [Finset.sum_eq_single bR0]
      · have hL1 : part4c_hub wL w_min bL0 (fun i p => extL i ⟨p.1, lt_of_lt_of_le p.2 (le_max_left _ _)⟩) = (1 : K) := by
          unfold part4c_hub; dsimp only [bL0]; rw [if_pos ⟨fun p hp => dif_neg (not_lt.mpr hp), fun p => dif_pos p.2⟩]
        have hR1 : part4c_hub wR w_min bR0 (fun i p => extR i ⟨p.1, lt_of_lt_of_le p.2 (le_max_left _ _)⟩) = (1 : K) := by
          unfold part4c_hub; dsimp only [bR0]; rw [if_pos ⟨fun p hp => dif_neg (not_lt.mpr hp), fun p => dif_pos p.2⟩]
        rw [hL1, hR1, mul_one, mul_one]
        dsimp only [evalRoot]
        congr 1; funext i p
        by_cases hi : i.1 < kL
        · rw [dif_pos hi]
          have h1 : (fun q : Fin WL => bL0 ⟨q.1, lt_of_lt_of_le q.2 (le_max_left _ _)⟩) =
              packBits wL (fun i q => extL i ⟨q.1, lt_of_lt_of_le q.2 (le_max_left _ _)⟩) :=
            funext fun q => dif_pos q.2
          rw [h1, unpackBits_packBits]; rfl
        · rw [dif_neg hi]
          have h1 : (fun q : Fin WR => bR0 ⟨q.1, lt_of_lt_of_le q.2 (le_max_left _ _)⟩) =
              packBits wR (fun i q => extR i ⟨q.1, lt_of_lt_of_le q.2 (le_max_left _ _)⟩) :=
            funext fun q => dif_pos q.2
          rw [h1, unpackBits_packBits]
          have hcast_ext : ∀ (i₁ i₂ : Fin k) (h : i₁ = i₂) (p₁ : Fin (max (w i₁) w_min))
              (p₂ : Fin (max (w i₂) w_min)), p₁.1 = p₂.1 → ext i₁ p₁ = ext i₂ p₂ := by
            rintro i₁ _ rfl p₁ p₂ hp; exact congrArg (ext i₁) (Fin.ext hp)
          exact hcast_ext _ _ (Fin.ext (by simp; omega)) _ _ rfl
      · intro bR _ hne
        have hR0 : part4c_hub wR w_min bR (fun i p => extR i ⟨p.1, lt_of_lt_of_le p.2 (le_max_left _ _)⟩) = (0 : K) := by
          unfold part4c_hub; rw [if_neg]; rintro ⟨h1, h2⟩; apply hne; funext p
          by_cases hp : p.1 < WR
          · dsimp only [bR0]; rw [dif_pos hp]; exact h2 ⟨p.1, hp⟩
          · dsimp only [bR0]; rw [dif_neg hp]; exact h1 p (not_lt.mp hp)
        rw [hR0, mul_zero, mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro bL _ hne
      refine Finset.sum_eq_zero fun bR _ => ?_
      have hL0 : part4c_hub wL w_min bL (fun i p => extL i ⟨p.1, lt_of_lt_of_le p.2 (le_max_left _ _)⟩) = (0 : K) := by
        unfold part4c_hub; rw [if_neg]; rintro ⟨h1, h2⟩; apply hne; funext p
        by_cases hp : p.1 < WL
        · dsimp only [bL0]; rw [dif_pos hp]; exact h2 ⟨p.1, hp⟩
        · dsimp only [bL0]; rw [dif_neg hp]; exact h1 p (not_lt.mp hp)
      rw [hL0, zero_mul, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [if_neg hc]
    have hnot : ¬ (∀ (i : Fin kL) (p : Fin (max (wL i) w_min)), wL i ≤ p.1 → extL i p = false) ∨
        ¬ (∀ (i : Fin kR) (p : Fin (max (wR i) w_min)), wR i ≤ p.1 → extR i p = false) := by
      by_contra h; push Not at h; exact hc (hpad_iff.mpr h)
    refine Finset.sum_eq_zero fun bL _ => Finset.sum_eq_zero fun bR _ => ?_
    rcases hnot with hnL | hnR
    · rw [if_neg hnL, zero_mul, mul_zero]
    · rw [if_neg hnR, mul_zero, mul_zero]

/-- Strengthened inductive version of (4c) tracking `rootDeg ≤ 2` and `Nat.clog 2 k`. -/
private lemma part4c_tree_aux :
    ∀ (k : ℕ), 1 ≤ k → ∀ (w : Fin k → ℕ) (w_min : ℕ), 1 ≤ w_min →
      ∃ (nNodes nInt : ℕ)
        (rootIdx : Fin nNodes)
        (leafIdx : Fin k → Fin nNodes)
        (edgeEnd : Fin nInt → Fin nNodes × Fin nNodes)
        (edgeW : Fin nInt → ℕ),
        nNodes = 2 * k - 1 ∧
        nInt = 2 * k - 2 ∧
        Function.Injective leafIdx ∧
        (∀ e, (edgeEnd e).1 ≠ (edgeEnd e).2) ∧
        (∀ e₁ e₂, edgeEnd e₁ = edgeEnd e₂ → e₁ = e₂) ∧
        (∀ e, w_min ≤ edgeW e) ∧
        ((Finset.univ.filter fun e : Fin nInt => (edgeEnd e).1 = rootIdx ∨ (edgeEnd e).2 = rootIdx).card +
          (Finset.univ.filter fun i : Fin k => leafIdx i = rootIdx).card ≤ 2) ∧
        (∀ u : Fin nNodes,
          (Finset.univ.filter fun e : Fin nInt => (edgeEnd e).1 = u ∨ (edgeEnd e).2 = u).card +
          (Finset.univ.filter fun i : Fin k => leafIdx i = u).card ≤ 3) ∧
        ((∑ e ∈ Finset.univ.filter (fun e : Fin nInt => (edgeEnd e).1 = rootIdx ∨ (edgeEnd e).2 = rootIdx),
            edgeW e) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin k => leafIdx i = rootIdx), max (w i) w_min) ≤
            (∑ i : Fin k, w i) + 2 * w_min) ∧
        (∀ u : Fin nNodes,
          (∑ e ∈ Finset.univ.filter (fun e : Fin nInt => (edgeEnd e).1 = u ∨ (edgeEnd e).2 = u),
            edgeW e) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin k => leafIdx i = u), max (w i) w_min) ≤
            2 * (∑ i : Fin k, w i) + 3 * w_min) ∧
        ((∑ u : Fin nNodes,
          ((∑ e ∈ Finset.univ.filter (fun e : Fin nInt => (edgeEnd e).1 = u ∨ (edgeEnd e).2 = u),
            edgeW e) +
           (∑ i ∈ Finset.univ.filter (fun i : Fin k => leafIdx i = u), max (w i) w_min))) ≤
          (2 * Nat.clog 2 k + 1) * (∑ i : Fin k, w i) + (5 * k - 4) * w_min) ∧
        ∀ (K : Type) [Field K],
          ∃ (nonRootTable : ∀ (u : Fin nNodes), u ≠ rootIdx →
              (∀ e : Fin nInt, (edgeEnd e).1 = u ∨ (edgeEnd e).2 = u → Fin (edgeW e) → Bool) →
              (∀ i : Fin k, leafIdx i = u → Fin (max (w i) w_min) → Bool) → K)
            (rootTable : ((∀ i : Fin k, Fin (w i) → Bool) → K) →
              (∀ e : Fin nInt, (edgeEnd e).1 = rootIdx ∨ (edgeEnd e).2 = rootIdx → Fin (edgeW e) → Bool) →
              (∀ i : Fin k, leafIdx i = rootIdx → Fin (max (w i) w_min) → Bool) → K),
            ∀ (hubTable : (∀ i : Fin k, Fin (w i) → Bool) → K)
              (ext : ∀ i : Fin k, Fin (max (w i) w_min) → Bool),
              (∑ assign : ∀ e : Fin nInt, Fin (edgeW e) → Bool,
                ∏ u : Fin nNodes,
                  if hu : u = rootIdx then
                    rootTable hubTable (fun e _ => assign e) (fun i _ => ext i)
                  else
                    nonRootTable u hu (fun e _ => assign e) (fun i _ => ext i)) =
              if ∀ (i : Fin k) (p : Fin (max (w i) w_min)), w i ≤ p.1 → ext i p = false then
                hubTable (fun i p => ext i ⟨p.1, lt_of_lt_of_le p.2 (le_max_left _ _)⟩)
              else 0 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk w w_min hwmin
    by_cases hk1 : k = 1
    · subst hk1
      refine ⟨1, 0, ⟨0, by omega⟩, fun _ => ⟨0, by omega⟩, fun e => e.elim0, fun e => e.elim0,
        rfl, rfl, fun i j _ => Subsingleton.elim i j, fun e => e.elim0, fun e => e.elim0,
        fun e => e.elim0, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp
      · intro u; rw [Fin.eq_zero u]; simp
      · simp; omega
      · intro u; rw [Fin.eq_zero u]; simp; omega
      · simp [Nat.clog_one_right]
      · intro K _
        refine ⟨fun u hu => (hu (Subsingleton.elim u _)).elim,
          fun hubTable _ extL =>
            if ∀ (p : Fin (max (w 0) w_min)), w 0 ≤ p.1 → extL 0 (Subsingleton.elim _ _) p = false then
              hubTable (fun i p =>
                extL 0 (Subsingleton.elim _ _)
                  ⟨p.1, lt_of_lt_of_le (show p.1 < w 0 by obtain rfl : i = 0 := Subsingleton.elim i 0; exact p.2) (le_max_left _ _)⟩)
            else 0, ?_⟩
        intro hubTable ext
        have huniq : Unique (∀ e : Fin 0, Fin (Fin.elim0 e) → Bool) :=
          { default := fun e => e.elim0, uniq := fun f => funext fun e => e.elim0 }
        rw [Fintype.sum_unique, Fin.prod_univ_one]
        have h0_eq : (0 : Fin 1) = ⟨0, by omega⟩ := rfl
        rw [dif_pos h0_eq]
        dsimp only
        have hcond : (∀ p : Fin (max (w 0) w_min), w 0 ≤ p.1 → ext 0 p = false) ↔
            (∀ (i : Fin 1) (p : Fin (max (w i) w_min)), w i ≤ p.1 → ext i p = false) :=
          ⟨fun h i p hp => by obtain rfl : i = 0 := Subsingleton.elim i 0; exact h p hp, fun h => h 0⟩
        by_cases hc : ∀ (i : Fin 1) (p : Fin (max (w i) w_min)), w i ≤ p.1 → ext i p = false
        · rw [if_pos (hcond.mpr hc), if_pos hc]
          congr 1; funext i p; obtain rfl : i = 0 := Subsingleton.elim i 0; rfl
        · rw [if_neg (mt hcond.mp hc), if_neg hc]
    · have hk2 : 2 ≤ k := by omega
      let kL : ℕ := k / 2
      let kR : ℕ := k - kL
      have hkL_pos : 1 ≤ kL := by omega
      have hkR_pos : 1 ≤ kR := by omega
      have hkL_lt : kL < k := by omega
      have hkR_lt : kR < k := by omega
      have hk_sum : kL + kR = k := by omega
      -- Recursive trees on left (`0 .. kL - 1`) and right (`kL .. k - 1`)
      let wL : Fin kL → ℕ := fun i => w ⟨i.1, by omega⟩
      let wR : Fin kR → ℕ := fun i => w ⟨kL + i.1, by omega⟩
      obtain ⟨nL, eL, rL, lfL, endL, ewL, hnL, heL, hlfL_inj, hneL, hendL_inj, hewL_min,
        hrdegL, hdegL, hrarL, harL, htotL, htabL⟩ := ih kL hkL_lt hkL_pos wL w_min hwmin
      obtain ⟨nR, eR, rR, lfR, endR, ewR, hnR, heR, hlfR_inj, hneR, hendR_inj, hewR_min,
        hrdegR, hdegR, hrarR, harR, htotR, htabR⟩ := ih kR hkR_lt hkR_pos wR w_min hwmin
      let WL : ℕ := ∑ i : Fin kL, wL i
      let WR : ℕ := ∑ i : Fin kR, wR i
      have hW_sum : WL + WR = ∑ i : Fin k, w i := by
        let eSplit : Fin kL ⊕ Fin kR ≃ Fin k :=
          { toFun := Sum.elim (fun i => ⟨i.1, by omega⟩) (fun i => ⟨kL + i.1, by omega⟩)
            invFun := fun i => if h : i.1 < kL then Sum.inl ⟨i.1, h⟩ else Sum.inr ⟨i.1 - kL, by omega⟩
            left_inv := fun x => by cases x with
              | inl i => simp [i.2]
              | inr i => simp [show ¬ kL + i.1 < kL by omega]
            right_inv := fun i => by
              by_cases h : i.1 < kL
              · simp [h]
              · simp [h]; exact Fin.ext (by dsimp; omega) }
        rw [← Fintype.sum_equiv eSplit (fun x => w (eSplit x)) w (fun _ => rfl), Fintype.sum_sum_type]
        rfl
      -- Node indexing: `0` = new root, `1 .. nL` = left subtree, `1 + nL .. nL + nR` = right subtree
      let nNodes : ℕ := 1 + nL + nR
      let nInt : ℕ := 2 + eL + eR
      have hnNodes : nNodes = 2 * k - 1 := by omega
      have hnInt : nInt = 2 * k - 2 := by omega
      let rootIdx : Fin nNodes := ⟨0, by omega⟩
      let inL : Fin nL → Fin nNodes := fun u => ⟨1 + u.1, by omega⟩
      let inR : Fin nR → Fin nNodes := fun u => ⟨1 + nL + u.1, by omega⟩
      let leafIdx : Fin k → Fin nNodes := fun i =>
        if h : i.1 < kL then inL (lfL ⟨i.1, h⟩) else inR (lfR ⟨i.1 - kL, by omega⟩)
      -- Edge indexing: `0` = `(root, rL)`, `1` = `(root, rR)`, `2 .. 1+eL` = left, `2+eL ..` = right
      let edgeEnd : Fin nInt → Fin nNodes × Fin nNodes := fun e =>
        if h0 : e.1 = 0 then (rootIdx, inL rL)
        else if h1 : e.1 = 1 then (rootIdx, inR rR)
        else if h2 : e.1 < 2 + eL then
          let p := endL ⟨e.1 - 2, by omega⟩; (inL p.1, inL p.2)
        else
          let p := endR ⟨e.1 - (2 + eL), by omega⟩; (inR p.1, inR p.2)
      let edgeW : Fin nInt → ℕ := fun e =>
        if h0 : e.1 = 0 then max WL w_min
        else if h1 : e.1 = 1 then max WR w_min
        else if h2 : e.1 < 2 + eL then ewL ⟨e.1 - 2, by omega⟩
        else ewR ⟨e.1 - (2 + eL), by omega⟩
      have hinL_inj : Function.Injective inL := fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp [inL] at this; omega)
      have hinR_inj : Function.Injective inR := fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp [inR] at this; omega)
      have hdisj_LR : ∀ a b, inL a ≠ inR b := fun a b h => by have := congrArg Fin.val h; dsimp [inL, inR] at this; omega
      have hdisj_0L : ∀ a, rootIdx ≠ inL a := fun a h => by have := congrArg Fin.val h; dsimp [rootIdx, inL] at this; omega
      have hdisj_0R : ∀ a, rootIdx ≠ inR a := fun a h => by have := congrArg Fin.val h; dsimp [rootIdx, inR] at this; omega
      have hlf_inj : Function.Injective leafIdx := fun i j h => by
        dsimp only [leafIdx] at h
        split_ifs at h with hi hj hj
        · have hv := congrArg Fin.val (hlfL_inj (hinL_inj h)); exact Fin.ext hv
        · exact (hdisj_LR _ _ h).elim
        · exact (hdisj_LR _ _ h.symm).elim
        · have hv := congrArg Fin.val (hlfR_inj (hinR_inj h)); dsimp at hv; exact Fin.ext (by omega)
      have hne_end : ∀ e, (edgeEnd e).1 ≠ (edgeEnd e).2 := fun e => by
        dsimp only [edgeEnd]; split_ifs with h0 h1 h2
        · exact hdisj_0L _
        · exact hdisj_0R _
        · intro h; exact hneL _ (hinL_inj h)
        · intro h; exact hneR _ (hinR_inj h)
      have hend_inj : ∀ e₁ e₂, edgeEnd e₁ = edgeEnd e₂ → e₁ = e₂ := fun e₁ e₂ h => by
        dsimp only [edgeEnd] at h
        split_ifs at h with a0 a1 a2 b0 b1 b2 b0 b1 b2 b0 b1 b2
        · exact Fin.ext (by omega)
        · exact (hdisj_LR _ _ (congrArg Prod.snd h)).elim
        · exact (hdisj_0L _ (congrArg Prod.fst h)).elim
        · exact (hdisj_0R _ (congrArg Prod.fst h)).elim
        · exact (hdisj_LR _ _ (congrArg Prod.snd h).symm).elim
        · exact Fin.ext (by omega)
        · exact (hdisj_0L _ (congrArg Prod.fst h)).elim
        · exact (hdisj_0R _ (congrArg Prod.fst h)).elim
        · exact (hdisj_0L _ (congrArg Prod.fst h).symm).elim
        · exact (hdisj_0L _ (congrArg Prod.fst h).symm).elim
        · have hp : endL ⟨e₁.1 - 2, by omega⟩ = endL ⟨e₂.1 - 2, by omega⟩ :=
            Prod.ext (hinL_inj (congrArg Prod.fst h)) (hinL_inj (congrArg Prod.snd h))
          have hv := congrArg Fin.val (hendL_inj _ _ hp); dsimp at hv; exact Fin.ext (by omega)
        · exact (hdisj_LR _ _ (congrArg Prod.fst h)).elim
        · exact (hdisj_0R _ (congrArg Prod.fst h).symm).elim
        · exact (hdisj_0R _ (congrArg Prod.fst h).symm).elim
        · exact (hdisj_LR _ _ (congrArg Prod.fst h).symm).elim
        · have hp : endR ⟨e₁.1 - (2 + eL), by omega⟩ = endR ⟨e₂.1 - (2 + eL), by omega⟩ :=
            Prod.ext (hinR_inj (congrArg Prod.fst h)) (hinR_inj (congrArg Prod.snd h))
          have hv := congrArg Fin.val (hendR_inj _ _ hp); dsimp at hv; exact Fin.ext (by omega)
      have hew_min : ∀ e, w_min ≤ edgeW e := fun e => by
        dsimp only [edgeW]; split_ifs
        · exact le_max_right _ _
        · exact le_max_right _ _
        · exact hewL_min _
        · exact hewR_min _
      -- Incident edge/leaf filter characterizations for `rootIdx`, `inL u`, `inR u`
      let e0Idx : Fin nInt := ⟨0, by omega⟩
      let e1Idx : Fin nInt := ⟨1, by omega⟩
      let embEL : Fin eL → Fin nInt := fun e => ⟨2 + e.1, by omega⟩
      let embER : Fin eR → Fin nInt := fun e => ⟨2 + eL + e.1, by omega⟩
      have hembEL_inj : Function.Injective embEL := fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp [embEL] at this; omega)
      have hembER_inj : Function.Injective embER := fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp [embER] at this; omega)
      have hroot_edges : (Finset.univ.filter fun e : Fin nInt => (edgeEnd e).1 = rootIdx ∨ (edgeEnd e).2 = rootIdx) =
          {e0Idx, e1Idx} := by
        ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro h; dsimp only [edgeEnd] at h; split_ifs at h with h0 h1 h2
          · left; exact Fin.ext h0
          · right; exact Fin.ext h1
          · rcases h with h | h <;> exact (hdisj_0L _ h.symm).elim
          · rcases h with h | h <;> exact (hdisj_0R _ h.symm).elim
        · rintro (rfl | rfl) <;> [left; left] <;> simp [edgeEnd, e0Idx, e1Idx]
      have hroot_leaves : (Finset.univ.filter fun i : Fin k => leafIdx i = rootIdx) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        dsimp only [leafIdx]; split_ifs
        · exact (hdisj_0L _).symm
        · exact (hdisj_0R _).symm
      have hinL_edges : ∀ u : Fin nL,
          (Finset.univ.filter fun e : Fin nInt => (edgeEnd e).1 = inL u ∨ (edgeEnd e).2 = inL u) =
          (if u = rL then {e0Idx} else ∅) ∪
          (Finset.univ.filter fun e : Fin eL => (endL e).1 = u ∨ (endL e).2 = u).image embEL := by
        intro u; ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
        constructor
        · intro h; dsimp only [edgeEnd] at h; split_ifs at h with h0 h1 h2
          · left; rcases h with h | h
            · exact (hdisj_0L _ h).elim
            · have hu := hinL_inj h; subst hu; have he : e = e0Idx := Fin.ext h0; simp [he]
          · rcases h with h | h
            · exact (hdisj_0L _ h).elim
            · exact (hdisj_LR _ _ h.symm).elim
          · right; refine ⟨⟨e.1 - 2, by omega⟩, ?_, Fin.ext (by dsimp [embEL]; omega)⟩
            rcases h with h | h
            · exact Or.inl (hinL_inj h)
            · exact Or.inr (hinL_inj h)
          · rcases h with h | h <;> exact (hdisj_LR _ _ h.symm).elim
        · rintro (h | ⟨e', he', rfl⟩)
          · split_ifs at h with hu
            · subst hu; rw [Finset.mem_singleton] at h; subst h; right; simp [edgeEnd, e0Idx]
            · simp at h
          · dsimp only [edgeEnd, embEL]; rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
            have hsub : 2 + e'.1 - 2 = e'.1 := by omega
            rcases he' with h | h
            · left; exact congrArg inL (by simpa [hsub] using h)
            · right; exact congrArg inL (by simpa [hsub] using h)
      have hinR_edges : ∀ u : Fin nR,
          (Finset.univ.filter fun e : Fin nInt => (edgeEnd e).1 = inR u ∨ (edgeEnd e).2 = inR u) =
          (if u = rR then {e1Idx} else ∅) ∪
          (Finset.univ.filter fun e : Fin eR => (endR e).1 = u ∨ (endR e).2 = u).image embER := by
        intro u; ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
        constructor
        · intro h; dsimp only [edgeEnd] at h; split_ifs at h with h0 h1 h2
          · rcases h with h | h
            · exact (hdisj_0R _ h).elim
            · exact (hdisj_LR _ _ h).elim
          · left; rcases h with h | h
            · exact (hdisj_0R _ h).elim
            · have hu := hinR_inj h; subst hu; have he : e = e1Idx := Fin.ext h1; simp [he]
          · rcases h with h | h <;> exact (hdisj_LR _ _ h).elim
          · right; refine ⟨⟨e.1 - (2 + eL), by omega⟩, ?_, Fin.ext (by dsimp [embER]; omega)⟩
            rcases h with h | h
            · exact Or.inl (hinR_inj h)
            · exact Or.inr (hinR_inj h)
        · rintro (h | ⟨e', he', rfl⟩)
          · split_ifs at h with hu
            · subst hu; rw [Finset.mem_singleton] at h; subst h; right; simp [edgeEnd, e1Idx]
            · simp at h
          · dsimp only [edgeEnd, embER]; rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
            have hsub : 2 + eL + e'.1 - (2 + eL) = e'.1 := by omega
            rcases he' with h | h
            · left; exact congrArg inR (by simpa [hsub] using h)
            · right; exact congrArg inR (by simpa [hsub] using h)
      let embIL : Fin kL → Fin k := fun i => ⟨i.1, by omega⟩
      let embIR : Fin kR → Fin k := fun i => ⟨kL + i.1, by omega⟩
      have hembIL_inj : Function.Injective embIL := fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp [embIL] at this; omega)
      have hembIR_inj : Function.Injective embIR := fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp [embIR] at this; omega)
      have hinL_leaves : ∀ u : Fin nL,
          (Finset.univ.filter fun i : Fin k => leafIdx i = inL u) =
          (Finset.univ.filter fun i : Fin kL => lfL i = u).image embIL := by
        intro u; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro h; dsimp only [leafIdx] at h; split_ifs at h with hi
          · exact ⟨⟨i.1, hi⟩, hinL_inj h, Fin.ext rfl⟩
          · exact (hdisj_LR _ _ h.symm).elim
        · rintro ⟨j, hj, rfl⟩; dsimp only [leafIdx, embIL]; rw [dif_pos j.2]; exact congrArg inL hj
      have hinR_leaves : ∀ u : Fin nR,
          (Finset.univ.filter fun i : Fin k => leafIdx i = inR u) =
          (Finset.univ.filter fun i : Fin kR => lfR i = u).image embIR := by
        intro u; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro h; dsimp only [leafIdx] at h; split_ifs at h with hi
          · exact (hdisj_LR _ _ h).elim
          · exact ⟨⟨i.1 - kL, by omega⟩, hinR_inj h, Fin.ext (by dsimp [embIR]; omega)⟩
        · rintro ⟨j, hj, rfl⟩; dsimp only [leafIdx, embIR]; rw [dif_neg (by omega)]
          have hsub : kL + j.1 - kL = j.1 := by omega
          exact congrArg inR (by simpa [hsub] using hj)
      have hdisj_e0L : ∀ S : Finset (Fin eL), Disjoint ({e0Idx} : Finset (Fin nInt)) (S.image embEL) := fun S => by
        rw [Finset.disjoint_singleton_left, Finset.mem_image]; rintro ⟨e, _, h⟩
        have := congrArg Fin.val h; dsimp [e0Idx, embEL] at this; omega
      have hdisj_e1R : ∀ S : Finset (Fin eR), Disjoint ({e1Idx} : Finset (Fin nInt)) (S.image embER) := fun S => by
        rw [Finset.disjoint_singleton_left, Finset.mem_image]; rintro ⟨e, _, h⟩
        have := congrArg Fin.val h; dsimp [e1Idx, embER] at this; omega
      have hroot_ar :
          (∑ e ∈ Finset.univ.filter (fun e : Fin nInt => (edgeEnd e).1 = rootIdx ∨ (edgeEnd e).2 = rootIdx),
            edgeW e) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin k => leafIdx i = rootIdx), max (w i) w_min) =
          max WL w_min + max WR w_min := by
        rw [hroot_edges, hroot_leaves, Finset.sum_empty, add_zero,
            Finset.sum_pair (by intro h; have := congrArg Fin.val h; dsimp [e0Idx, e1Idx] at this; omega)]
        simp [edgeW, e0Idx, e1Idx]
      have hinL_ar : ∀ u : Fin nL,
          (∑ e ∈ Finset.univ.filter (fun e : Fin nInt => (edgeEnd e).1 = inL u ∨ (edgeEnd e).2 = inL u),
            edgeW e) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin k => leafIdx i = inL u), max (w i) w_min) =
          (if u = rL then max WL w_min else 0) +
          ((∑ e ∈ Finset.univ.filter (fun e : Fin eL => (endL e).1 = u ∨ (endL e).2 = u), ewL e) +
           (∑ i ∈ Finset.univ.filter (fun i : Fin kL => lfL i = u), max (wL i) w_min)) := by
        intro u
        rw [hinL_edges u, hinL_leaves u, Finset.sum_image (fun _ _ _ _ h => hembIL_inj h)]
        have heq_w : ∀ e ∈ Finset.univ.filter (fun e : Fin eL => (endL e).1 = u ∨ (endL e).2 = u),
            edgeW (embEL e) = ewL e := fun e _ => by
          dsimp only [edgeW, embEL]; rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
          congr 1; exact Fin.ext (by dsimp; omega)
        by_cases hu : u = rL
        · rw [if_pos hu, if_pos hu, Finset.sum_union (hdisj_e0L _), Finset.sum_singleton,
              Finset.sum_image (fun _ _ _ _ h => hembEL_inj h), Finset.sum_congr rfl heq_w]
          simp only [edgeW, e0Idx, dite_true]; ring
        · rw [if_neg hu, if_neg hu, Finset.empty_union, zero_add,
              Finset.sum_image (fun _ _ _ _ h => hembEL_inj h), Finset.sum_congr rfl heq_w]
      have hinR_ar : ∀ u : Fin nR,
          (∑ e ∈ Finset.univ.filter (fun e : Fin nInt => (edgeEnd e).1 = inR u ∨ (edgeEnd e).2 = inR u),
            edgeW e) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin k => leafIdx i = inR u), max (w i) w_min) =
          (if u = rR then max WR w_min else 0) +
          ((∑ e ∈ Finset.univ.filter (fun e : Fin eR => (endR e).1 = u ∨ (endR e).2 = u), ewR e) +
           (∑ i ∈ Finset.univ.filter (fun i : Fin kR => lfR i = u), max (wR i) w_min)) := by
        intro u
        rw [hinR_edges u, hinR_leaves u, Finset.sum_image (fun _ _ _ _ h => hembIR_inj h)]
        have heq_w : ∀ e ∈ Finset.univ.filter (fun e : Fin eR => (endR e).1 = u ∨ (endR e).2 = u),
            edgeW (embER e) = ewR e := fun e _ => by
          dsimp only [edgeW, embER]; rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
          congr 1; exact Fin.ext (by dsimp; omega)
        by_cases hu : u = rR
        · rw [if_pos hu, if_pos hu, Finset.sum_union (hdisj_e1R _), Finset.sum_singleton,
              Finset.sum_image (fun _ _ _ _ h => hembER_inj h), Finset.sum_congr rfl heq_w]
          simp only [edgeW, e1Idx, show (1 : ℕ) ≠ 0 by omega, dite_false, dite_true]; ring
        · rw [if_neg hu, if_neg hu, Finset.empty_union, zero_add,
              Finset.sum_image (fun _ _ _ _ h => hembER_inj h), Finset.sum_congr rfl heq_w]
      refine ⟨nNodes, nInt, rootIdx, leafIdx, edgeEnd, edgeW, hnNodes, hnInt, hlf_inj,
        hne_end, hend_inj, hew_min, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- root degree ≤ 2
        rw [hroot_edges, hroot_leaves, Finset.card_empty, add_zero]
        exact Finset.card_le_two
      · -- every node degree ≤ 3
        intro u
        by_cases hu0 : u.1 = 0
        · have hu : u = rootIdx := Fin.ext hu0; subst hu
          rw [hroot_edges, hroot_leaves, Finset.card_empty, add_zero]
          exact le_trans Finset.card_le_two (by omega)
        · by_cases huL : u.1 < 1 + nL
          · let u' : Fin nL := ⟨u.1 - 1, by omega⟩
            have hu : u = inL u' := Fin.ext (by dsimp [inL, u']; omega)
            rw [hu, hinL_edges u', hinL_leaves u', Finset.card_image_of_injective _ hembIL_inj]
            by_cases hrl : u' = rL
            · rw [if_pos hrl, Finset.card_union_of_disjoint (hdisj_e0L _), Finset.card_singleton,
                  Finset.card_image_of_injective _ hembEL_inj, hrl]
              omega
            · rw [if_neg hrl, Finset.empty_union, Finset.card_image_of_injective _ hembEL_inj]
              exact hdegL u'
          · let u' : Fin nR := ⟨u.1 - (1 + nL), by omega⟩
            have hu : u = inR u' := Fin.ext (by dsimp [inR, u']; omega)
            rw [hu, hinR_edges u', hinR_leaves u', Finset.card_image_of_injective _ hembIR_inj]
            by_cases hrr : u' = rR
            · rw [if_pos hrr, Finset.card_union_of_disjoint (hdisj_e1R _), Finset.card_singleton,
                  Finset.card_image_of_injective _ hembER_inj, hrr]
              omega
            · rw [if_neg hrr, Finset.empty_union, Finset.card_image_of_injective _ hembER_inj]
              exact hdegR u'
      · -- root arity ≤ ∑ w + 2 * w_min
        rw [hroot_ar, ← hW_sum]; omega
      · -- every node arity ≤ 2 * ∑ w + 3 * w_min
        intro u
        by_cases hu0 : u.1 = 0
        · have hu : u = rootIdx := Fin.ext hu0; subst hu; rw [hroot_ar, ← hW_sum]; omega
        · by_cases huL : u.1 < 1 + nL
          · let u' : Fin nL := ⟨u.1 - 1, by omega⟩
            have hu : u = inL u' := Fin.ext (by dsimp [inL, u']; omega)
            rw [hu, hinL_ar u', ← hW_sum]
            by_cases hrl : u' = rL
            · rw [if_pos hrl, hrl]; omega
            · rw [if_neg hrl, zero_add]; have := harL u'; omega
          · let u' : Fin nR := ⟨u.1 - (1 + nL), by omega⟩
            have hu : u = inR u' := Fin.ext (by dsimp [inR, u']; omega)
            rw [hu, hinR_ar u', ← hW_sum]
            by_cases hrr : u' = rR
            · rw [if_pos hrr, hrr]; omega
            · rw [if_neg hrr, zero_add]; have := harR u'; omega
      · -- total arity ≤ (2 * clog 2 k + 1) * ∑ w + (5 * k - 4) * w_min
        let eNodes : Unit ⊕ (Fin nL ⊕ Fin nR) ≃ Fin nNodes :=
          { toFun := Sum.elim (fun _ => rootIdx) (Sum.elim inL inR)
            invFun := fun u =>
              if h0 : u.1 = 0 then Sum.inl ()
              else if hL : u.1 < 1 + nL then Sum.inr (Sum.inl ⟨u.1 - 1, by omega⟩)
              else Sum.inr (Sum.inr ⟨u.1 - (1 + nL), by omega⟩)
            left_inv := fun x => by
              rcases x with ⟨⟩ | (u | u)
              · dsimp only [Sum.elim_inl]; rw [dif_pos rfl]
              · dsimp only [Sum.elim_inr, Sum.elim_inl]
                have h0 : (inL u).1 ≠ 0 := by dsimp [inL]; omega
                have hL : (inL u).1 < 1 + nL := by dsimp [inL]; omega
                rw [dif_neg h0, dif_pos hL]
                congr 2; exact Fin.ext (by dsimp [inL]; omega)
              · dsimp only [Sum.elim_inr]
                have h0 : (inR u).1 ≠ 0 := by dsimp [inR]; omega
                have hL : ¬ (inR u).1 < 1 + nL := by dsimp [inR]; omega
                rw [dif_neg h0, dif_neg hL]
                congr 2; exact Fin.ext (by dsimp [inR]; omega)
            right_inv := fun u => by
              by_cases h0 : u.1 = 0
              · simp [h0, rootIdx]; exact Fin.ext h0.symm
              · by_cases hL : u.1 < 1 + nL
                · simp [h0, hL, inL]; exact Fin.ext (by dsimp; omega)
                · simp [h0, hL, inR]; exact Fin.ext (by dsimp; omega) }
        rw [← Equiv.sum_comp eNodes,
            Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sum_type]
        change ((∑ e ∈ Finset.univ.filter (fun e : Fin nInt => (edgeEnd e).1 = rootIdx ∨ (edgeEnd e).2 = rootIdx), edgeW e) +
            (∑ i ∈ Finset.univ.filter (fun i : Fin k => leafIdx i = rootIdx), max (w i) w_min)) +
          ((∑ u : Fin nL, ((∑ e ∈ Finset.univ.filter (fun e : Fin nInt => (edgeEnd e).1 = inL u ∨ (edgeEnd e).2 = inL u), edgeW e) +
            (∑ i ∈ Finset.univ.filter (fun i : Fin k => leafIdx i = inL u), max (w i) w_min))) +
           (∑ u : Fin nR, ((∑ e ∈ Finset.univ.filter (fun e : Fin nInt => (edgeEnd e).1 = inR u ∨ (edgeEnd e).2 = inR u), edgeW e) +
            (∑ i ∈ Finset.univ.filter (fun i : Fin k => leafIdx i = inR u), max (w i) w_min)))) ≤ _
        rw [hroot_ar]
        simp_rw [hinL_ar, hinR_ar]
        have hsumL : (∑ u : Fin nL, ((if u = rL then max WL w_min else 0) +
            ((∑ e ∈ Finset.univ.filter (fun e : Fin eL => (endL e).1 = u ∨ (endL e).2 = u), ewL e) +
             (∑ i ∈ Finset.univ.filter (fun i : Fin kL => lfL i = u), max (wL i) w_min)))) =
            max WL w_min + ∑ u : Fin nL,
              ((∑ e ∈ Finset.univ.filter (fun e : Fin eL => (endL e).1 = u ∨ (endL e).2 = u), ewL e) +
               (∑ i ∈ Finset.univ.filter (fun i : Fin kL => lfL i = u), max (wL i) w_min)) := by
          rw [Finset.sum_add_distrib]; simp
        have hsumR : (∑ u : Fin nR, ((if u = rR then max WR w_min else 0) +
            ((∑ e ∈ Finset.univ.filter (fun e : Fin eR => (endR e).1 = u ∨ (endR e).2 = u), ewR e) +
             (∑ i ∈ Finset.univ.filter (fun i : Fin kR => lfR i = u), max (wR i) w_min)))) =
            max WR w_min + ∑ u : Fin nR,
              ((∑ e ∈ Finset.univ.filter (fun e : Fin eR => (endR e).1 = u ∨ (endR e).2 = u), ewR e) +
               (∑ i ∈ Finset.univ.filter (fun i : Fin kR => lfR i = u), max (wR i) w_min)) := by
          rw [Finset.sum_add_distrib]; simp
        rw [hsumL, hsumR]
        have hclog_L : Nat.clog 2 kL + 1 ≤ Nat.clog 2 k := by
          have hle : kL ≤ (k + 1) / 2 := by omega
          calc Nat.clog 2 kL + 1 ≤ Nat.clog 2 ((k + 1) / 2) + 1 :=
                Nat.add_le_add_right (Nat.clog_mono_right 2 hle) 1
            _ = Nat.clog 2 ((k + 2 - 1) / 2) + 1 := by congr 2
            _ = Nat.clog 2 k := (Nat.clog_of_one_lt (b := 2) (n := k) (by omega) (by omega)).symm
        have hclog_R : Nat.clog 2 kR + 1 ≤ Nat.clog 2 k := by
          have hle : kR = (k + 2 - 1) / 2 := by omega
          rw [hle, ← Nat.clog_of_one_lt (b := 2) (n := k) (by omega) (by omega)]
        have h1L : (2 * Nat.clog 2 kL + 1) * WL + 2 * WL ≤ (2 * Nat.clog 2 k + 1) * WL := by
          have : (2 * Nat.clog 2 kL + 1) + 2 ≤ 2 * Nat.clog 2 k + 1 := by omega
          calc (2 * Nat.clog 2 kL + 1) * WL + 2 * WL
              = ((2 * Nat.clog 2 kL + 1) + 2) * WL := by ring
            _ ≤ (2 * Nat.clog 2 k + 1) * WL := Nat.mul_le_mul_right WL this
        have h1R : (2 * Nat.clog 2 kR + 1) * WR + 2 * WR ≤ (2 * Nat.clog 2 k + 1) * WR := by
          have : (2 * Nat.clog 2 kR + 1) + 2 ≤ 2 * Nat.clog 2 k + 1 := by omega
          calc (2 * Nat.clog 2 kR + 1) * WR + 2 * WR
              = ((2 * Nat.clog 2 kR + 1) + 2) * WR := by ring
            _ ≤ (2 * Nat.clog 2 k + 1) * WR := Nat.mul_le_mul_right WR this
        have hpad : (5 * kL - 4) * w_min + (5 * kR - 4) * w_min + 4 * w_min = (5 * k - 4) * w_min := by
          have : (5 * kL - 4) + (5 * kR - 4) + 4 = 5 * k - 4 := by omega
          calc _ = ((5 * kL - 4) + (5 * kR - 4) + 4) * w_min := by ring
            _ = (5 * k - 4) * w_min := by rw [this]
        have hmaxL : max WL w_min ≤ WL + w_min := by omega
        have hmaxR : max WR w_min ≤ WR + w_min := by omega
        have htotL' : (∑ u : Fin nL, ((∑ e ∈ Finset.univ.filter (fun e : Fin eL => (endL e).1 = u ∨ (endL e).2 = u), ewL e) +
            (∑ i ∈ Finset.univ.filter (fun i : Fin kL => lfL i = u), max (wL i) w_min))) ≤
            (2 * Nat.clog 2 kL + 1) * WL + (5 * kL - 4) * w_min := htotL
        have htotR' : (∑ u : Fin nR, ((∑ e ∈ Finset.univ.filter (fun e : Fin eR => (endR e).1 = u ∨ (endR e).2 = u), ewR e) +
            (∑ i ∈ Finset.univ.filter (fun i : Fin kR => lfR i = u), max (wR i) w_min))) ≤
            (2 * Nat.clog 2 kR + 1) * WR + (5 * kR - 4) * w_min := htotR
        rw [← hW_sum, mul_add]
        linarith
      · -- node tables & exact contraction identity!
        intro K _
        obtain ⟨nrL, rtL, hL_eval⟩ := htabL K
        obtain ⟨nrR, rtR, hR_eval⟩ := htabR K
        exact part4c_merge_eval k kL kR w_min (by omega) w
          nL eL nR eR rL lfL endL ewL rR lfR endR ewR
          nNodes nInt rfl rfl rootIdx rfl inL (fun _ => rfl) inR (fun _ => rfl)
          e0Idx e1Idx rfl rfl embEL (fun _ => rfl) embER (fun _ => rfl)
          leafIdx edgeEnd edgeW
          (fun i => by dsimp only [leafIdx]; simp only [Fin.val_cast, Fin.val_castAdd, dif_pos i.2])
          (fun i => by
            dsimp only [leafIdx]; rw [dif_neg (show ¬ (Fin.cast _ (Fin.natAdd kL i)).1 < kL by simp)]
            congr 1; exact congrArg lfR (Fin.ext (by simp)))
          (by dsimp only [edgeEnd, e0Idx]; rw [dif_pos rfl])
          (by dsimp only [edgeEnd, e1Idx]; rw [dif_neg (by omega), dif_pos rfl])
          (fun e => by
            dsimp only [edgeEnd, embEL]; rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
            have he : (⟨2 + e.1 - 2, by omega⟩ : Fin eL) = e := Fin.ext (by dsimp; omega)
            rw [he])
          (fun e => by
            dsimp only [edgeEnd, embER]; rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
            have he : (⟨2 + eL + e.1 - (2 + eL), by omega⟩ : Fin eR) = e := Fin.ext (by dsimp; omega)
            rw [he])
          (by dsimp only [edgeW, e0Idx]; rw [dif_pos rfl]; rfl)
          (by dsimp only [edgeW, e1Idx]; rw [dif_neg (by omega), dif_pos rfl]; rfl)
          (fun e => by
            dsimp only [edgeW, embEL]; rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
            have he : (⟨2 + e.1 - 2, by omega⟩ : Fin eL) = e := Fin.ext (by dsimp; omega)
            rw [he])
          (fun e => by
            dsimp only [edgeW, embER]; rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
            have he : (⟨2 + eL + e.1 - (2 + eL), by omega⟩ : Fin eR) = e := Fin.ext (by dsimp; omega)
            rw [he])
          nrL rtL hL_eval nrR rtR hR_eval

private lemma part4c_binary_gather_tree (k : ℕ) (hk : 1 ≤ k) (w : Fin k → ℕ)
    (w_min : ℕ) (hwmin : 1 ≤ w_min) :
    ∃ (nNodes nInt : ℕ)
      (_rootIdx : Fin nNodes)
      (leafIdx : Fin k → Fin nNodes)
      (edgeEnd : Fin nInt → Fin nNodes × Fin nNodes)
      (edgeW : Fin nInt → ℕ),
      nNodes ≤ 2 * k ∧
      nInt ≤ 2 * k ∧
      Function.Injective leafIdx ∧
      (∀ e, (edgeEnd e).1 ≠ (edgeEnd e).2) ∧
      (∀ e₁ e₂, edgeEnd e₁ = edgeEnd e₂ → e₁ = e₂) ∧
      (∀ e, w_min ≤ edgeW e) ∧
      (∀ u : Fin nNodes,
        (Finset.univ.filter fun e : Fin nInt => (edgeEnd e).1 = u ∨ (edgeEnd e).2 = u).card +
        (Finset.univ.filter fun i : Fin k => leafIdx i = u).card ≤ 3) ∧
      (∀ u : Fin nNodes,
        (∑ e ∈ Finset.univ.filter (fun e : Fin nInt => (edgeEnd e).1 = u ∨ (edgeEnd e).2 = u),
          edgeW e) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin k => leafIdx i = u), max (w i) w_min) ≤
          2 * (∑ i : Fin k, w i) + 3 * w_min) ∧
      ((∑ u : Fin nNodes,
        ((∑ e ∈ Finset.univ.filter (fun e : Fin nInt => (edgeEnd e).1 = u ∨ (edgeEnd e).2 = u),
          edgeW e) +
         (∑ i ∈ Finset.univ.filter (fun i : Fin k => leafIdx i = u), max (w i) w_min))) ≤
        (2 * Nat.log 2 k + 3) * (∑ i : Fin k, w i) + 6 * k * w_min) ∧
      ∀ (K : Type) [Field K]
        (hubTable : (∀ i : Fin k, Fin (w i) → Bool) → K),
        ∃ (nodeTable : ∀ (u : Fin nNodes),
            (∀ e : Fin nInt, (edgeEnd e).1 = u ∨ (edgeEnd e).2 = u → Fin (edgeW e) → Bool) →
            (∀ i : Fin k, leafIdx i = u → Fin (max (w i) w_min) → Bool) → K),
          (∀ (ext : ∀ i : Fin k, Fin (max (w i) w_min) → Bool),
            (∑ assign : ∀ e : Fin nInt, Fin (edgeW e) → Bool,
              ∏ u : Fin nNodes,
                nodeTable u (fun e _ => assign e) (fun i _ => ext i)) =
            if ∀ (i : Fin k) (p : Fin (max (w i) w_min)), w i ≤ p.1 → ext i p = false then
              hubTable (fun i p => ext i ⟨p.1, lt_of_lt_of_le p.2 (le_max_left _ _)⟩)
            else 0) := by
  obtain ⟨nNodes, nInt, rootIdx, leafIdx, edgeEnd, edgeW, hnN, hnI, hlf, hne, hend, hew,
    _, hdeg, _, har, htot, htab⟩ := part4c_tree_aux k hk w w_min hwmin
  have hclog_le : Nat.clog 2 k ≤ Nat.log 2 k + 1 := by
    rw [Nat.clog_le_iff_le_pow (by omega)]
    exact le_of_lt (Nat.lt_pow_succ_log_self (by omega) k)
  refine ⟨nNodes, nInt, rootIdx, leafIdx, edgeEnd, edgeW, by omega, by omega, hlf, hne, hend, hew,
    hdeg, har, ?_, ?_⟩
  · have h1 : (2 * Nat.clog 2 k + 1) * (∑ i : Fin k, w i) ≤
        (2 * Nat.log 2 k + 3) * (∑ i : Fin k, w i) :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : (5 * k - 4) * w_min ≤ 6 * k * w_min := Nat.mul_le_mul_right _ (by omega)
    omega
  · intro K _ hubTable
    obtain ⟨nr, rt, hev⟩ := htab K
    refine ⟨fun u incE incL =>
      if hu : u = rootIdx then rt hubTable (hu ▸ incE) (hu ▸ incL)
      else nr u hu incE incL, fun ext => ?_⟩
    rw [← hev hubTable ext]
    refine Finset.sum_congr rfl fun assign _ => Finset.prod_congr rfl fun u _ => ?_
    by_cases hu : u = rootIdx
    · subst hu; simp
    · simp [hu]

/-! ## Section 4: Twin-paired `M_ch`-chunked cell planting identity (4d) -/

private lemma cauchyKernel_skew {K : Type} [Field K] (z w : K) (m n : ℕ) :
    cauchyKernel w z n m = - cauchyKernel z w m n := by
  unfold cauchyKernel
  by_cases h : z = w
  · simp [h]
  · have h' : w ≠ z := Ne.symm h
    rw [if_neg h', if_neg h]
    have hch : Nat.choose (n + m) n = Nat.choose (m + n) m := by
      rw [Nat.add_comm n m, Nat.choose_symm_add]
    have hsub : (w - z)⁻¹ = - (z - w)⁻¹ := by
      rw [show w - z = -(z - w) by ring, inv_neg]
    rw [hch, hsub, neg_pow (z - w)⁻¹ (n + m + 1), Nat.add_comm n m]
    have hpow : (-1 : K) ^ n * (-1 : K) ^ (m + n + 1) = - ((-1 : K) ^ m) := by
      rw [← pow_add, show n + (m + n + 1) = m + 1 + 2 * n by omega, pow_add, pow_mul]
      simp [pow_add]
    calc (-1 : K) ^ n * (Nat.choose (m + n) m : K) * ((-1 : K) ^ (m + n + 1) * (z - w)⁻¹ ^ (m + n + 1))
        = ((-1 : K) ^ n * (-1 : K) ^ (m + n + 1)) * (Nat.choose (m + n) m : K) * (z - w)⁻¹ ^ (m + n + 1) := by ring
      _ = (- ((-1 : K) ^ m)) * (Nat.choose (m + n) m : K) * (z - w)⁻¹ ^ (m + n + 1) := by rw [hpow]
      _ = -((-1 : K) ^ m * (Nat.choose (m + n) m : K) * (z - w)⁻¹ ^ (m + n + 1)) := by ring

private lemma cauchyPairEntry_skew {K : Type} [Field K] {k : ℕ} (z : Fin k → K)
    (a b : Fin k × ℕ) : cauchyPairEntry z b a = - cauchyPairEntry z a b := by
  unfold cauchyPairEntry
  by_cases h : a.1 = b.1
  · simp [h]
  · rw [if_neg (Ne.symm h), if_neg h, cauchyKernel_skew]

private lemma pfaffianList_map_pullback {α β R : Type} [CommRing R]
    (M₁ : α → α → R) (M₂ : β → β → R) (f : α → β)
    (hM : ∀ x y, M₂ (f x) (f y) = M₁ x y) :
    ∀ l : List α, pfaffianList M₂ (l.map f) = pfaffianList M₁ l := by
  intro l
  induction hlen : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    match l with
    | [] => simp [pfaffianList]
    | [_] => simp [pfaffianList]
    | a :: b :: rest =>
      simp only [List.map_cons, pfaffianList]
      let tail := b :: rest
      have hlen_map : (tail.map f).length = tail.length := List.length_map _
      refine Finset.sum_equiv (Fin.castOrderIso hlen_map).toEquiv (by simp) fun j _ => ?_
      have hget : (tail.map f).get j = f (tail.get (Fin.cast hlen_map j)) := by
        simp [List.get_eq_getElem]
      have herase : (tail.map f).eraseIdx j.1 = (tail.eraseIdx j.1).map f :=
        List.eraseIdx_map f tail j.1
      change (-1 : R) ^ j.1 * M₂ (f a) ((tail.map f).get j) * pfaffianList M₂ ((tail.map f).eraseIdx j.1) = _
      rw [hget, hM, herase]
      have hj : j.1 < tail.length := hlen_map ▸ j.2
      have hlen' : tail.length + 1 = n := by simpa [tail] using hlen
      have hlt : (tail.eraseIdx j.1).length < n := by
        rw [List.length_eraseIdx, if_pos hj]; omega
      rw [ih _ hlt _ rfl]
      rfl

private lemma finset_sort_fin_eq_filter {n : ℕ} (T : Finset (Fin n)) :
    T.sort (· ≤ ·) = (List.finRange n).filter (fun x => decide (x ∈ T)) := by
  have hperm : (T.sort (· ≤ ·)).Perm ((List.finRange n).filter (fun x => decide (x ∈ T))) := by
    refine (List.perm_ext_iff_of_nodup (T.sort_nodup (· ≤ ·))
      ((List.nodup_finRange n).filter _)).mpr fun x => ?_
    simp [Finset.mem_sort]
  have hp1 : (T.sort (· ≤ ·)).Pairwise (· ≤ ·) := T.pairwise_sort (· ≤ ·)
  have hp2 : ((List.finRange n).filter (fun x => decide (x ∈ T))).Pairwise (· ≤ ·) :=
    ((List.pairwise_lt_finRange n).imp (fun h => le_of_lt h)).filter _
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hp1 hp2

private lemma finRange_add_eq (s ν : ℕ) :
    List.finRange (s + ν) =
      (List.finRange s).map (Fin.castAdd ν) ++ (List.finRange ν).map (Fin.natAdd s) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_finRange]
  by_cases hi : i < s
  · rw [List.getElem_append_left (by simp [hi])]; simp
  · rw [List.getElem_append_right (by simp; omega)]
    apply Fin.ext; simp; omega

private lemma cauchyVerts_append_eq {s ν : ℕ} {mL : Fin s → ℕ} {mR : Fin ν → ℕ}
    (IL : ∀ i : Fin s, StrictPart (mL i)) (IR : ∀ κ : Fin ν, StrictPart (mR κ)) :
    cauchyVerts (m := Fin.append mL mR)
      (Fin.addCases (motive := fun x => StrictPart (Fin.append mL mR x))
        (fun i => ⟨(IL i).1, by simp [(IL i).2]⟩)
        (fun κ => ⟨(IR κ).1, by simp [(IR κ).2]⟩)) =
    ((List.finRange s).flatMap fun i => ((IL i).1.sort (· ≤ ·)).map fun g => (Fin.castAdd ν i, g)) ++
    ((List.finRange ν).flatMap fun κ => ((IR κ).1.sort (· ≤ ·)).map fun g => (Fin.natAdd s κ, g)) := by
  unfold cauchyVerts
  rw [finRange_add_eq, List.flatMap_append, List.flatMap_map, List.flatMap_map]
  congr 1
  · refine List.flatMap_congr fun i _ => ?_
    simp only [Fin.addCases_left]
  · refine List.flatMap_congr fun κ _ => ?_
    simp only [Fin.addCases_right]

private lemma flatMap_finRange_singleton_T {s ν : ℕ} (T : Finset (Fin ν)) :
    ((List.finRange ν).flatMap fun κ =>
      ((if κ ∈ T then ({0} : Finset ℕ) else ∅).sort (· ≤ ·)).map fun g => (Fin.natAdd s κ, g)) =
    (T.sort (· ≤ ·)).map fun κ => (Fin.natAdd s κ, 0) := by
  rw [finset_sort_fin_eq_filter]
  have hgen : ∀ l : List (Fin ν),
      (l.flatMap fun κ =>
        ((if κ ∈ T then ({0} : Finset ℕ) else ∅).sort (· ≤ ·)).map fun g => (Fin.natAdd s κ, g)) =
      (l.filter (fun x => decide (x ∈ T))).map fun κ => (Fin.natAdd s κ, 0) := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.flatMap_cons, List.filter_cons, ih]
      by_cases ha : a ∈ T
      · simp [ha]
      · simp [ha]
  exact hgen (List.finRange ν)

/-- Step 4d-1: Twin-paired 1-species Pfaffian planting from `hSpan` + nonvanishing `ξ_P` Pfaffians. -/
private lemma part4d_twin_1species {K : Type} [Field K] {s_cell ν : ℕ}
    (z_P : Fin s_cell → K) (ξ_P : Fin ν → K)
    (hpf_nz : ∀ T : Finset (Fin ν), T.card % 2 = 0 →
      pfaffianList (cauchyPairEntry ξ_P) ((T.sort (· ≤ ·)).map fun κ => (κ, 0)) ≠ 0)
    (h_sp : Fin s_cell → ℕ)
    (L : (∀ i : Fin s_cell, StrictPart (h_sp i)) → K)
    (α : Finset (Fin ν) → K)
    (hα_supp : ∀ T : Finset (Fin ν), α T ≠ 0 →
      T.card ≤ (∑ i : Fin s_cell, Nat.sqrt (h_sp i)) ∧ T.card % 2 = 0)
    (hα_eval : ∀ I : ∀ i : Fin s_cell, StrictPart (h_sp i),
      L I = ∑ T : Finset (Fin ν), α T *
        pfaffianList (cauchyPairEntry (Fin.append z_P ξ_P))
          (((T.sort (· ≤ ·)).map fun κ => (Fin.natAdd s_cell κ, 0)) ++
            (List.finRange s_cell).flatMap fun i =>
              ((I i).1.sort (· ≤ ·)).map fun m => (Fin.castAdd ν i, m))) :
    let α' : Finset (Fin ν) → K := fun T =>
      if T.card % 2 = 0 then
        α T / pfaffianList (cauchyPairEntry ξ_P) ((T.sort (· ≤ ·)).map fun κ => (κ, 0))
      else 0
    (∀ T : Finset (Fin ν), α' T ≠ 0 →
      T.card ≤ (∑ i : Fin s_cell, Nat.sqrt (h_sp i)) ∧ T.card % 2 = 0) ∧
    ∀ I : ∀ i : Fin s_cell, StrictPart (h_sp i),
      L I = ∑ T : Finset (Fin ν), α' T *
        (pfaffianList (cauchyPairEntry (Fin.append z_P ξ_P))
          (cauchyVerts
            (m := Fin.append h_sp (fun κ => if κ ∈ T then 1 else 0))
            (Fin.addCases (motive := fun x => StrictPart (Fin.append h_sp (fun κ => if κ ∈ T then 1 else 0) x))
              (fun i => ⟨(I i).1, by simp [(I i).2]⟩)
              (fun κ => ⟨if κ ∈ T then {0} else ∅, by simp only [Fin.append_right]; split_ifs <;> simp⟩))) *
         pfaffianList (cauchyPairEntry (Fin.append z_P ξ_P))
          (cauchyVerts
            (m := Fin.append (fun _ => 0) (fun κ => if κ ∈ T then 1 else 0))
            (Fin.addCases (motive := fun x => StrictPart (Fin.append (fun _ => 0) (fun κ => if κ ∈ T then 1 else 0) x))
              (fun _ => ⟨∅, by simp⟩)
              (fun κ => ⟨if κ ∈ T then {0} else ∅, by simp only [Fin.append_right]; split_ifs <;> simp⟩)))) := by
  intro α'
  refine ⟨fun T hne => ?_, fun I => ?_⟩
  · by_cases hpar : T.card % 2 = 0
    · dsimp only [α'] at hne; rw [if_pos hpar] at hne
      have hαne : α T ≠ 0 := fun h0 => hne (by simp [h0])
      exact hα_supp T hαne
    · dsimp only [α'] at hne; rw [if_neg hpar] at hne; exact (hne rfl).elim
  · rw [hα_eval I]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases hpar : T.card % 2 = 0
    · dsimp only [α']; rw [if_pos hpar]
      have heven :
          cauchyVerts
            (m := Fin.append h_sp (fun κ => if κ ∈ T then 1 else 0))
            (Fin.addCases (motive := fun x => StrictPart (Fin.append h_sp (fun κ => if κ ∈ T then 1 else 0) x))
              (fun i => ⟨(I i).1, by simp [(I i).2]⟩)
              (fun κ => ⟨if κ ∈ T then {0} else ∅, by simp only [Fin.append_right]; split_ifs <;> simp⟩)) =
          ((List.finRange s_cell).flatMap fun i =>
              ((I i).1.sort (· ≤ ·)).map fun m => (Fin.castAdd ν i, m)) ++
          ((T.sort (· ≤ ·)).map fun κ => (Fin.natAdd s_cell κ, 0)) := by
        have h1 := cauchyVerts_append_eq I (fun κ => (⟨if κ ∈ T then {0} else ∅, by split_ifs <;> simp⟩ : StrictPart (if κ ∈ T then 1 else 0)))
        have hnil : (List.finRange s_cell).flatMap (fun _ => ([] : List (Fin (s_cell + ν) × ℕ))) = [] := by simp
        simpa [flatMap_finRange_singleton_T, hnil] using h1
      have hodd :
          cauchyVerts
            (m := Fin.append (fun _ => 0) (fun κ => if κ ∈ T then 1 else 0))
            (Fin.addCases (motive := fun x => StrictPart (Fin.append (fun _ => 0) (fun κ => if κ ∈ T then 1 else 0) x))
              (fun _ => ⟨∅, by simp⟩)
              (fun κ => ⟨if κ ∈ T then {0} else ∅, by simp only [Fin.append_right]; split_ifs <;> simp⟩)) =
          (T.sort (· ≤ ·)).map fun κ => (Fin.natAdd s_cell κ, 0) := by
        have h1 := cauchyVerts_append_eq (fun _ : Fin s_cell => (⟨∅, by simp⟩ : StrictPart 0))
          (fun κ => (⟨if κ ∈ T then {0} else ∅, by split_ifs <;> simp⟩ : StrictPart (if κ ∈ T then 1 else 0)))
        have hnil : (List.finRange s_cell).flatMap (fun _ => ([] : List (Fin (s_cell + ν) × ℕ))) = [] := by simp
        simpa [flatMap_finRange_singleton_T, hnil] using h1
      rw [heven, hodd]
      have hpf_odd :
          pfaffianList (cauchyPairEntry (Fin.append z_P ξ_P))
            ((T.sort (· ≤ ·)).map fun κ => (Fin.natAdd s_cell κ, 0)) =
          pfaffianList (cauchyPairEntry ξ_P) ((T.sort (· ≤ ·)).map fun κ => (κ, 0)) := by
        have hmap : ((T.sort (· ≤ ·)).map fun κ => (Fin.natAdd s_cell κ, 0)) =
            ((T.sort (· ≤ ·)).map fun κ => (κ, 0)).map (fun p => (Fin.natAdd s_cell p.1, p.2)) := by
          simp [List.map_map]
        rw [hmap]
        refine pfaffianList_map_pullback (cauchyPairEntry ξ_P) (cauchyPairEntry (Fin.append z_P ξ_P))
          (fun p => (Fin.natAdd s_cell p.1, p.2)) (fun x y => ?_) _
        unfold cauchyPairEntry
        simp [Fin.natAdd_inj, Fin.append_right]
      have hpf_swap :
          pfaffianList (cauchyPairEntry (Fin.append z_P ξ_P))
            (((T.sort (· ≤ ·)).map fun κ => (Fin.natAdd s_cell κ, 0)) ++
              (List.finRange s_cell).flatMap fun i =>
                ((I i).1.sort (· ≤ ·)).map fun m => (Fin.castAdd ν i, m)) =
          pfaffianList (cauchyPairEntry (Fin.append z_P ξ_P))
            (((List.finRange s_cell).flatMap fun i =>
                ((I i).1.sort (· ≤ ·)).map fun m => (Fin.castAdd ν i, m)) ++
              (T.sort (· ≤ ·)).map fun κ => (Fin.natAdd s_cell κ, 0)) := by
        rw [local_conc_step1.2.2.2.2.1 (cauchyPairEntry (Fin.append z_P ξ_P)) (cauchyPairEntry_skew _)]
        have hev_len : Even (((T.sort (· ≤ ·)).map fun κ => (Fin.natAdd s_cell κ, 0)).length *
            ((List.finRange s_cell).flatMap fun i =>
              ((I i).1.sort (· ≤ ·)).map fun m => (Fin.castAdd ν i, m)).length) := by
          rw [List.length_map, Finset.length_sort]
          exact Even.mul_right (Nat.even_iff.mpr hpar) _
        rw [hev_len.neg_one_pow, one_mul]
      rw [hpf_odd, hpf_swap]
      have hnz := hpf_nz T hpar
      field_simp [hnz]
    · have hα0 : α T = 0 := by
        by_contra hne; exact hpar (hα_supp T hne).2
      dsimp only [α']; rw [if_neg hpar, hα0, zero_mul, zero_mul]

/-- Little-endian binary encoding of `n` in `w` bits. -/
private def natToBits (w n : ℕ) : Fin w → Bool :=
  fun i => Nat.testBit n i.1

/-- Little-endian binary decoding of `w` bits. -/
private def bitsToNat (w : ℕ) (b : Fin w → Bool) : ℕ :=
  ∑ i : Fin w, if b i then 2 ^ i.1 else 0

private lemma bitsToNat_natToBits (w : ℕ) : ∀ n < 2 ^ w, bitsToNat w (natToBits w n) = n := by
  induction w with
  | zero => intro n hn; simp [bitsToNat]; omega
  | succ w ih =>
    intro n hn
    unfold bitsToNat natToBits
    rw [Fin.sum_univ_succ]
    have h0 : (if Nat.testBit n (0 : Fin (w + 1)).1 then 2 ^ (0 : Fin (w + 1)).1 else 0) = n % 2 := by
      simp [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
    have hrest : (∑ i : Fin w, if Nat.testBit n (i.succ : ℕ) then 2 ^ (i.succ : ℕ) else 0) =
        2 * bitsToNat w (natToBits w (n / 2)) := by
      unfold bitsToNat natToBits
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fin.val_succ, Nat.testBit_succ, pow_succ']
      split_ifs <;> ring
    have hdiv : n / 2 < 2 ^ w := by rw [pow_succ'] at hn; omega
    rw [h0, hrest, ih (n / 2) hdiv]
    omega

private lemma natToBits_bitsToNat (w : ℕ) : ∀ b : Fin w → Bool, natToBits w (bitsToNat w b) = b := by
  induction w with
  | zero => intro b; funext i; exact Fin.elim0 i
  | succ w ih =>
    intro b
    have hsplit : bitsToNat (w + 1) b =
        (if b 0 then 1 else 0) + 2 * bitsToNat w (fun i => b i.succ) := by
      unfold bitsToNat
      rw [Fin.sum_univ_succ, Finset.mul_sum]
      have h0 : (if b 0 then 2 ^ (0 : Fin (w + 1)).1 else 0) = if b 0 then 1 else 0 := by
        simp only [Fin.val_zero, pow_zero]
      rw [h0]; congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fin.val_succ, pow_succ']
      split_ifs <;> ring
    funext i
    cases i using Fin.cases with
    | zero =>
      unfold natToBits
      simp only [Fin.val_zero, Nat.testBit_zero, hsplit]
      cases hb : b 0 <;> simp [Nat.mul_mod_right]
    | succ j =>
      unfold natToBits
      simp only [Fin.val_succ, Nat.testBit_succ, hsplit]
      have hdiv : ((if b 0 then 1 else 0) + 2 * bitsToNat w (fun i => b i.succ)) / 2 =
          bitsToNat w (fun i => b i.succ) := by
        cases b 0 <;> (simp; try omega)
      rw [hdiv]
      exact congrFun (ih (fun i => b i.succ)) j

/-- Selector encoding for `(vec_τ, h_B)` inside a single chunk of `R_blk` blocks. -/
private def part4d_selW (R_blk ν b M_B_max : ℕ) : ℕ :=
  R_blk * (ν * (Nat.log 2 (b + 1) + 1) + ν * (Nat.log 2 (M_B_max + 1) + 1))

private lemma part4d_idx_tau_lt (R_blk ν b M_B_max : ℕ) (r : Fin R_blk) (κ : Fin ν)
    (t : Fin (Nat.log 2 (b + 1) + 1)) :
    r.1 * (ν * (Nat.log 2 (b + 1) + 1) + ν * (Nat.log 2 (M_B_max + 1) + 1)) +
      κ.1 * (Nat.log 2 (b + 1) + 1) + t.1 < part4d_selW R_blk ν b M_B_max := by
  let w_τ := Nat.log 2 (b + 1) + 1
  let w_B := Nat.log 2 (M_B_max + 1) + 1
  let stride := ν * w_τ + ν * w_B
  have h1 : κ.1 * w_τ + t.1 < ν * w_τ := by
    calc κ.1 * w_τ + t.1 < κ.1 * w_τ + w_τ := Nat.add_lt_add_left t.2 _
      _ = (κ.1 + 1) * w_τ := by ring
      _ ≤ ν * w_τ := Nat.mul_le_mul_right _ κ.2
  have h2 : r.1 * stride + (κ.1 * w_τ + t.1) < R_blk * stride := by
    calc r.1 * stride + (κ.1 * w_τ + t.1) < r.1 * stride + stride := by omega
      _ = (r.1 + 1) * stride := by ring
      _ ≤ R_blk * stride := Nat.mul_le_mul_right _ r.2
  rw [Nat.add_assoc]; exact h2

private lemma part4d_idx_B_lt (R_blk ν b M_B_max : ℕ) (r : Fin R_blk) (κ : Fin ν)
    (t : Fin (Nat.log 2 (M_B_max + 1) + 1)) :
    r.1 * (ν * (Nat.log 2 (b + 1) + 1) + ν * (Nat.log 2 (M_B_max + 1) + 1)) +
      ν * (Nat.log 2 (b + 1) + 1) + κ.1 * (Nat.log 2 (M_B_max + 1) + 1) + t.1 <
      part4d_selW R_blk ν b M_B_max := by
  let w_τ := Nat.log 2 (b + 1) + 1
  let w_B := Nat.log 2 (M_B_max + 1) + 1
  let stride := ν * w_τ + ν * w_B
  have h1 : κ.1 * w_B + t.1 < ν * w_B := by
    calc κ.1 * w_B + t.1 < κ.1 * w_B + w_B := Nat.add_lt_add_left t.2 _
      _ = (κ.1 + 1) * w_B := by ring
      _ ≤ ν * w_B := Nat.mul_le_mul_right _ κ.2
  have h2 : r.1 * stride + (ν * w_τ + (κ.1 * w_B + t.1)) < R_blk * stride := by
    calc r.1 * stride + (ν * w_τ + (κ.1 * w_B + t.1)) < r.1 * stride + stride := by omega
      _ = (r.1 + 1) * stride := by ring
      _ ≤ R_blk * stride := Nat.mul_le_mul_right _ r.2
  rw [show r.1 * stride + ν * w_τ + κ.1 * w_B + t.1 = r.1 * stride + (ν * w_τ + (κ.1 * w_B + t.1)) by ring]
  exact h2

private def part4d_encodeSel (R_blk ν b M_B_max : ℕ)
    (vec_τ : Fin R_blk → Fin ν → Fin (b + 1))
    (h_B : Fin R_blk → Fin ν → Fin (M_B_max + 1)) :
    Fin (part4d_selW R_blk ν b M_B_max) → Bool := fun p =>
  let w_τ := Nat.log 2 (b + 1) + 1
  let w_B := Nat.log 2 (M_B_max + 1) + 1
  let stride := ν * w_τ + ν * w_B
  have hst : 0 < stride := by
    by_contra h0
    have hs0 : stride = 0 := by omega
    have hlt : p.1 < R_blk * stride := p.2
    rw [hs0, mul_zero] at hlt; omega
  let r : Fin R_blk := ⟨p.1 / stride, (Nat.div_lt_iff_lt_mul hst).mpr p.2⟩
  let off := p.1 % stride
  if hoff : off < ν * w_τ then
    have hwτ : 0 < w_τ := Nat.succ_pos _
    let κ : Fin ν := ⟨off / w_τ, (Nat.div_lt_iff_lt_mul hwτ).mpr hoff⟩
    let t : Fin w_τ := ⟨off % w_τ, Nat.mod_lt _ hwτ⟩
    natToBits w_τ (vec_τ r κ).1 t
  else
    have hwB : 0 < w_B := Nat.succ_pos _
    have hoff2 : off - ν * w_τ < ν * w_B := by
      have : off < stride := Nat.mod_lt _ hst; omega
    let κ : Fin ν := ⟨(off - ν * w_τ) / w_B, (Nat.div_lt_iff_lt_mul hwB).mpr hoff2⟩
    let t : Fin w_B := ⟨(off - ν * w_τ) % w_B, Nat.mod_lt _ hwB⟩
    natToBits w_B (h_B r κ).1 t

private def part4d_decodeSel (R_blk ν b M_B_max : ℕ)
    (sel : Fin (part4d_selW R_blk ν b M_B_max) → Bool) :
    Option ((Fin R_blk → Fin ν → Fin (b + 1)) × (Fin R_blk → Fin ν → Fin (M_B_max + 1))) :=
  let w_τ := Nat.log 2 (b + 1) + 1
  let w_B := Nat.log 2 (M_B_max + 1) + 1
  let stride := ν * w_τ + ν * w_B
  let decτ (r : Fin R_blk) (κ : Fin ν) : ℕ :=
    bitsToNat w_τ fun t : Fin w_τ =>
      sel ⟨r.1 * stride + κ.1 * w_τ + t.1, part4d_idx_tau_lt R_blk ν b M_B_max r κ t⟩
  let decB (r : Fin R_blk) (κ : Fin ν) : ℕ :=
    bitsToNat w_B fun t : Fin w_B =>
      sel ⟨r.1 * stride + ν * w_τ + κ.1 * w_B + t.1, part4d_idx_B_lt R_blk ν b M_B_max r κ t⟩
  if hok : (∀ r κ, decτ r κ < b + 1) ∧ (∀ r κ, decB r κ < M_B_max + 1) then
    some (fun r κ => ⟨decτ r κ, hok.1 r κ⟩, fun r κ => ⟨decB r κ, hok.2 r κ⟩)
  else none

private lemma part4d_decodeSel_encodeSel (R_blk ν b M_B_max : ℕ)
    (vec_τ : Fin R_blk → Fin ν → Fin (b + 1))
    (h_B : Fin R_blk → Fin ν → Fin (M_B_max + 1)) :
    part4d_decodeSel R_blk ν b M_B_max (part4d_encodeSel R_blk ν b M_B_max vec_τ h_B) =
      some (vec_τ, h_B) := by
  unfold part4d_decodeSel
  let w_τ := Nat.log 2 (b + 1) + 1
  let w_B := Nat.log 2 (M_B_max + 1) + 1
  let stride := ν * w_τ + ν * w_B
  have hτ_eq : ∀ r κ,
      bitsToNat w_τ (fun t : Fin w_τ =>
        part4d_encodeSel R_blk ν b M_B_max vec_τ h_B
          ⟨r.1 * stride + κ.1 * w_τ + t.1, part4d_idx_tau_lt R_blk ν b M_B_max r κ t⟩) =
      (vec_τ r κ).1 := by
    intro r κ
    have hfun : (fun t : Fin w_τ =>
        part4d_encodeSel R_blk ν b M_B_max vec_τ h_B
          ⟨r.1 * stride + κ.1 * w_τ + t.1, part4d_idx_tau_lt R_blk ν b M_B_max r κ t⟩) =
        natToBits w_τ (vec_τ r κ).1 := by
      funext t
      unfold part4d_encodeSel; dsimp only
      have hwτ : 0 < w_τ := Nat.succ_pos _
      have hoff_lt : κ.1 * w_τ + t.1 < ν * w_τ := by
        calc κ.1 * w_τ + t.1 < κ.1 * w_τ + w_τ := Nat.add_lt_add_left t.2 _
          _ = (κ.1 + 1) * w_τ := by ring
          _ ≤ ν * w_τ := Nat.mul_le_mul_right _ κ.2
      have hoff_st : κ.1 * w_τ + t.1 < stride := by omega
      have hst : 0 < stride := by omega
      have hdiv : (r.1 * stride + κ.1 * w_τ + t.1) / stride = r.1 := by
        rw [Nat.add_assoc, Nat.mul_comm r.1 stride, Nat.mul_add_div hst, Nat.div_eq_of_lt hoff_st, add_zero]
      have hmod : (r.1 * stride + κ.1 * w_τ + t.1) % stride = κ.1 * w_τ + t.1 := by
        rw [Nat.add_assoc, Nat.mul_comm r.1 stride, Nat.mul_add_mod, Nat.mod_eq_of_lt hoff_st]
      have hcond : (r.1 * stride + κ.1 * w_τ + t.1) % stride < ν * w_τ := by rw [hmod]; exact hoff_lt
      rw [dif_pos hcond]
      have hr : (⟨(r.1 * stride + κ.1 * w_τ + t.1) / stride,
          (Nat.div_lt_iff_lt_mul hst).mpr (part4d_idx_tau_lt R_blk ν b M_B_max r κ t)⟩ : Fin R_blk) = r := Fin.ext hdiv
      have hκ : (⟨(r.1 * stride + κ.1 * w_τ + t.1) % stride / w_τ,
          (Nat.div_lt_iff_lt_mul hwτ).mpr hcond⟩ : Fin ν) = κ := by
        apply Fin.ext; dsimp; rw [hmod, Nat.mul_comm κ.1 w_τ, Nat.mul_add_div hwτ, Nat.div_eq_of_lt t.2, add_zero]
      have ht : (⟨(r.1 * stride + κ.1 * w_τ + t.1) % stride % w_τ, Nat.mod_lt _ hwτ⟩ : Fin w_τ) = t := by
        apply Fin.ext; dsimp; rw [hmod, Nat.mul_comm κ.1 w_τ, Nat.mul_add_mod, Nat.mod_eq_of_lt t.2]
      rw [hr, hκ, ht]
    rw [hfun, bitsToNat_natToBits]
    exact lt_trans (vec_τ r κ).2 (Nat.lt_pow_succ_log_self (by omega) (b + 1))
  have hB_eq : ∀ r κ,
      bitsToNat w_B (fun t : Fin w_B =>
        part4d_encodeSel R_blk ν b M_B_max vec_τ h_B
          ⟨r.1 * stride + ν * w_τ + κ.1 * w_B + t.1, part4d_idx_B_lt R_blk ν b M_B_max r κ t⟩) =
      (h_B r κ).1 := by
    intro r κ
    have hfun : (fun t : Fin w_B =>
        part4d_encodeSel R_blk ν b M_B_max vec_τ h_B
          ⟨r.1 * stride + ν * w_τ + κ.1 * w_B + t.1, part4d_idx_B_lt R_blk ν b M_B_max r κ t⟩) =
        natToBits w_B (h_B r κ).1 := by
      funext t
      unfold part4d_encodeSel; dsimp only
      have hwB : 0 < w_B := Nat.succ_pos _
      have hoff_lt : κ.1 * w_B + t.1 < ν * w_B := by
        calc κ.1 * w_B + t.1 < κ.1 * w_B + w_B := Nat.add_lt_add_left t.2 _
          _ = (κ.1 + 1) * w_B := by ring
          _ ≤ ν * w_B := Nat.mul_le_mul_right _ κ.2
      have hoff_st : ν * w_τ + (κ.1 * w_B + t.1) < stride := by omega
      have hst : 0 < stride := by omega
      have hrew : r.1 * stride + ν * w_τ + κ.1 * w_B + t.1 = stride * r.1 + (ν * w_τ + (κ.1 * w_B + t.1)) := by ring
      have hdiv : (r.1 * stride + ν * w_τ + κ.1 * w_B + t.1) / stride = r.1 := by
        rw [hrew, Nat.mul_add_div hst, Nat.div_eq_of_lt hoff_st, add_zero]
      have hmod : (r.1 * stride + ν * w_τ + κ.1 * w_B + t.1) % stride = ν * w_τ + (κ.1 * w_B + t.1) := by
        rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt hoff_st]
      have hcond : ¬ (r.1 * stride + ν * w_τ + κ.1 * w_B + t.1) % stride < ν * w_τ := by rw [hmod]; omega
      rw [dif_neg hcond]
      have hsub : (r.1 * stride + ν * w_τ + κ.1 * w_B + t.1) % stride - ν * w_τ = κ.1 * w_B + t.1 := by rw [hmod]; omega
      have hr : (⟨(r.1 * stride + ν * w_τ + κ.1 * w_B + t.1) / stride,
          (Nat.div_lt_iff_lt_mul hst).mpr (part4d_idx_B_lt R_blk ν b M_B_max r κ t)⟩ : Fin R_blk) = r := Fin.ext hdiv
      have hκ : (⟨((r.1 * stride + ν * w_τ + κ.1 * w_B + t.1) % stride - ν * w_τ) / w_B,
          (Nat.div_lt_iff_lt_mul hwB).mpr (by rw [hsub]; exact hoff_lt)⟩ : Fin ν) = κ := by
        apply Fin.ext; dsimp; rw [hsub, Nat.mul_comm κ.1 w_B, Nat.mul_add_div hwB, Nat.div_eq_of_lt t.2, add_zero]
      have ht : (⟨((r.1 * stride + ν * w_τ + κ.1 * w_B + t.1) % stride - ν * w_τ) % w_B, Nat.mod_lt _ hwB⟩ : Fin w_B) = t := by
        apply Fin.ext; dsimp; rw [hsub, Nat.mul_comm κ.1 w_B, Nat.mul_add_mod, Nat.mod_eq_of_lt t.2]
      rw [hr, hκ, ht]
    rw [hfun, bitsToNat_natToBits]
    exact lt_trans (h_B r κ).2 (Nat.lt_pow_succ_log_self (by omega) (M_B_max + 1))
  have hok : (∀ r κ, bitsToNat w_τ (fun t : Fin w_τ =>
        part4d_encodeSel R_blk ν b M_B_max vec_τ h_B
          ⟨r.1 * stride + κ.1 * w_τ + t.1, part4d_idx_tau_lt R_blk ν b M_B_max r κ t⟩) < b + 1) ∧
      (∀ r κ, bitsToNat w_B (fun t : Fin w_B =>
        part4d_encodeSel R_blk ν b M_B_max vec_τ h_B
          ⟨r.1 * stride + ν * w_τ + κ.1 * w_B + t.1, part4d_idx_B_lt R_blk ν b M_B_max r κ t⟩) < M_B_max + 1) :=
    ⟨fun r κ => by rw [hτ_eq]; exact (vec_τ r κ).2, fun r κ => by rw [hB_eq]; exact (h_B r κ).2⟩
  dsimp only
  rw [dif_pos hok]
  congr 1
  exact Prod.ext (funext fun r => funext fun κ => Fin.ext (hτ_eq r κ))
    (funext fun r => funext fun κ => Fin.ext (hB_eq r κ))

private lemma part4d_encodeSel_eq_of_decodeSel (R_blk ν b M_B_max : ℕ)
    (sel : Fin (part4d_selW R_blk ν b M_B_max) → Bool)
    (vec_τ : Fin R_blk → Fin ν → Fin (b + 1))
    (h_B : Fin R_blk → Fin ν → Fin (M_B_max + 1))
    (hdec : part4d_decodeSel R_blk ν b M_B_max sel = some (vec_τ, h_B)) :
    sel = part4d_encodeSel R_blk ν b M_B_max vec_τ h_B := by
  unfold part4d_decodeSel at hdec
  dsimp only at hdec
  let w_τ := Nat.log 2 (b + 1) + 1
  let w_B := Nat.log 2 (M_B_max + 1) + 1
  let stride := ν * w_τ + ν * w_B
  split_ifs at hdec with hok
  injection hdec with hpair
  have hτ_eq : ∀ r κ, (vec_τ r κ).1 = bitsToNat w_τ fun t : Fin w_τ =>
      sel ⟨r.1 * stride + κ.1 * w_τ + t.1, part4d_idx_tau_lt R_blk ν b M_B_max r κ t⟩ := fun r κ => by
    exact congrArg (fun x => (x.1 r κ).1) hpair.symm
  have hB_eq : ∀ r κ, (h_B r κ).1 = bitsToNat w_B fun t : Fin w_B =>
      sel ⟨r.1 * stride + ν * w_τ + κ.1 * w_B + t.1, part4d_idx_B_lt R_blk ν b M_B_max r κ t⟩ := fun r κ => by
    exact congrArg (fun x => (x.2 r κ).1) hpair.symm
  funext p
  unfold part4d_encodeSel; dsimp only
  have hst : 0 < stride := by
    by_contra h0; have hs0 : stride = 0 := by omega
    have hlt : p.1 < R_blk * stride := p.2
    rw [hs0, mul_zero] at hlt; omega
  by_cases hoff : p.1 % stride < ν * w_τ
  · rw [dif_pos hoff, hτ_eq, natToBits_bitsToNat]
    congr 1; apply Fin.ext; dsimp only
    have h1 := Nat.div_add_mod p.1 stride
    have h2 := Nat.div_add_mod (p.1 % stride) w_τ
    dsimp only [stride, w_τ, w_B] at h1 h2 ⊢
    rw [Nat.mul_comm (p.1 / _) _, Nat.mul_comm (p.1 % _ / _) _]; omega
  · rw [dif_neg hoff, hB_eq, natToBits_bitsToNat]
    congr 1; apply Fin.ext; dsimp only
    have h1 := Nat.div_add_mod p.1 stride
    have h2 := Nat.div_add_mod (p.1 % stride - ν * w_τ) w_B
    have h3 : ν * w_τ ≤ p.1 % stride := not_lt.mp hoff
    dsimp only [stride, w_τ, w_B] at h1 h2 h3 ⊢
    rw [Nat.mul_comm (p.1 / _) _, Nat.mul_comm ((p.1 % _ - _) / _) _]; omega

/-- Bijection between `d`-element subsets of `Fin b` and `Fin (Nat.choose b d)`. -/
private def subsetEquiv (b : ℕ) (d : Fin (b + 1)) :
    { S : Finset (Fin b) // S.card = d.1 } ≃ Fin (Nat.choose b d.1) :=
  Fintype.equivFinOfCardEq (by
    have hcard : Fintype.card { S : Finset (Fin b) // S.card = d.1 } =
        (Finset.powersetCard d.1 (Finset.univ : Finset (Fin b))).card := by
      rw [Fintype.card_subtype]
      congr 1; ext S; simp [Finset.mem_powersetCard]
    rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin])

/-- Top-level equivalences and predicates for Step 4d (keeps all proofs compact and fast). -/
private def part4d_eBlock (R_blk b : ℕ) (hb : 1 ≤ b) : Fin R_blk × Fin b ≃ Fin (R_blk * b) where
  toFun rm := ⟨rm.1.1 * b + rm.2.1, by
    calc rm.1.1 * b + rm.2.1 < rm.1.1 * b + b := Nat.add_lt_add_left rm.2.2 _
      _ = (rm.1.1 + 1) * b := by ring
      _ ≤ R_blk * b := Nat.mul_le_mul_right _ rm.1.2⟩
  invFun sp := (⟨sp.1 / b, (Nat.div_lt_iff_lt_mul hb).mpr sp.2⟩, ⟨sp.1 % b, Nat.mod_lt _ hb⟩)
  left_inv rm := Prod.ext
    (Fin.ext (by dsimp; rw [Nat.mul_comm rm.1.1 b, Nat.mul_add_div hb, Nat.div_eq_of_lt rm.2.2, add_zero]))
    (Fin.ext (by dsimp; rw [Nat.mul_comm rm.1.1 b, Nat.mul_add_mod, Nat.mod_eq_of_lt rm.2.2]))
  right_inv sp := Fin.ext (by dsimp; rw [Nat.mul_comm (sp.1 / b) b, Nat.div_add_mod])

private def part4d_histOf {R_blk ν b : ℕ} (vec_τ : Fin R_blk → Fin ν → Fin (b + 1))
    (τ : Fin ν → Fin (b + 1)) : Fin (R_blk + 1) :=
  ⟨(Finset.univ.filter fun r : Fin R_blk => vec_τ r = τ).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩

private lemma part4d_histOf_sum {R_blk ν b : ℕ} (vec_τ : Fin R_blk → Fin ν → Fin (b + 1)) :
    (∑ τ : Fin ν → Fin (b + 1), (part4d_histOf vec_τ τ).1) = R_blk := by
  dsimp only [part4d_histOf]
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  simp

private def part4d_fiberOf {R_blk ν b : ℕ} (vec_τ : Fin R_blk → Fin ν → Fin (b + 1))
    (τ : Fin ν → Fin (b + 1)) (i : Fin (part4d_histOf vec_τ τ).1) : Fin R_blk :=
  ((Finset.univ.filter fun r : Fin R_blk => vec_τ r = τ).orderIsoOfFin rfl i).1

private lemma part4d_fiberOf_mem {R_blk ν b : ℕ} (vec_τ : Fin R_blk → Fin ν → Fin (b + 1))
    (τ : Fin ν → Fin (b + 1)) (i : Fin (part4d_histOf vec_τ τ).1) :
    vec_τ (part4d_fiberOf vec_τ τ i) = τ := by
  have hmem := ((Finset.univ.filter fun r : Fin R_blk => vec_τ r = τ).orderIsoOfFin rfl i).2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  exact hmem

private def part4d_eFib {R_blk ν b : ℕ} (vec_τ : Fin R_blk → Fin ν → Fin (b + 1)) :
    (Σ τ : Fin ν → Fin (b + 1), Fin (part4d_histOf vec_τ τ).1) ≃ Fin R_blk where
  toFun p := part4d_fiberOf vec_τ p.1 p.2
  invFun r :=
    ⟨vec_τ r, ((Finset.univ.filter fun r' : Fin R_blk => vec_τ r' = vec_τ r).orderIsoOfFin rfl).symm ⟨r, by simp⟩⟩
  left_inv p := by
    have hmem : vec_τ (part4d_fiberOf vec_τ p.1 p.2) = p.1 := part4d_fiberOf_mem vec_τ p.1 p.2
    refine Sigma.ext hmem ?_
    have htrans : ∀ (τ₁ τ₂ : Fin ν → Fin (b + 1)) (h : τ₁ = τ₂) (j : Fin (part4d_histOf vec_τ τ₂).1),
        HEq (((Finset.univ.filter fun r' => vec_τ r' = τ₁).orderIsoOfFin rfl).symm
          ⟨part4d_fiberOf vec_τ τ₂ j, by simp [h, part4d_fiberOf_mem]⟩) j := by
      rintro τ₁ _ rfl j
      apply heq_of_eq
      exact ((Finset.univ.filter fun r' => vec_τ r' = τ₁).orderIsoOfFin rfl).symm_apply_apply j
    exact htrans _ _ hmem p.2
  right_inv r := congrArg Subtype.val
    (((Finset.univ.filter fun r' : Fin R_blk => vec_τ r' = vec_τ r).orderIsoOfFin rfl).apply_symm_apply ⟨r, by simp⟩)

private def part4d_TofIdx {ν b : ℕ} (τ : Fin ν → Fin (b + 1))
    (idx : ∀ κ : Fin ν, Fin (Nat.choose b (τ κ).1)) (m : Fin b) : Finset (Fin ν) :=
  Finset.univ.filter fun κ : Fin ν => m ∈ ((subsetEquiv b (τ κ)).symm (idx κ)).1

private abbrev part4d_okFA {R_blk ν b : ℕ} (vec_τ : Fin R_blk → Fin ν → Fin (b + 1))
    (κ : Fin ν) {eA : ℕ} (F_A_κ : StrictPartPow (2 * (R_blk * b)) eA) : Prop :=
  (∀ (r : Fin R_blk) (m : Fin b),
    have hlt : r.1 * b + m.1 < R_blk * b := by
      calc r.1 * b + m.1 < r.1 * b + b := Nat.add_lt_add_left m.2 _
        _ = (r.1 + 1) * b := by ring
        _ ≤ R_blk * b := Nat.mul_le_mul_right _ r.2
    (F_A_κ.1 ⟨2 * (r.1 * b + m.1), by omega⟩ = {0} ∨ F_A_κ.1 ⟨2 * (r.1 * b + m.1), by omega⟩ = ∅) ∧
    F_A_κ.1 ⟨2 * (r.1 * b + m.1) + 1, by omega⟩ = F_A_κ.1 ⟨2 * (r.1 * b + m.1), by omega⟩) ∧
  (∀ r : Fin R_blk,
    (Finset.univ.filter fun m : Fin b =>
      0 ∈ F_A_κ.1 ⟨2 * (r.1 * b + m.1), by
        have hlt : r.1 * b + m.1 < R_blk * b := by
          calc r.1 * b + m.1 < r.1 * b + b := Nat.add_lt_add_left m.2 _
            _ = (r.1 + 1) * b := by ring
            _ ≤ R_blk * b := Nat.mul_le_mul_right _ r.2
        omega⟩).card = (vec_τ r κ).1)

private abbrev part4d_okFB {R_blk ν M_B_max : ℕ} (h_B : Fin R_blk → Fin ν → Fin (M_B_max + 1))
    (κ : Fin ν) {eB : ℕ} (F_B_κ : StrictPartPow (2 * R_blk) eB) : Prop :=
  ∀ r : Fin R_blk,
    (∑ x ∈ F_B_κ.1 ⟨2 * r.1, by omega⟩, (2 * x + 1)) = (h_B r κ).1 ∧
    (∑ x ∈ F_B_κ.1 ⟨2 * r.1 + 1, by omega⟩, (2 * x + 1)) = (h_B r κ).1

private def part4d_pfA_term {K : Type} [Field K] {s_cell ν R_blk b : ℕ} (hb : 1 ≤ b)
    (z_P : Fin s_cell → K) (ξ_P : Fin ν → K) (h_sp : Fin s_cell → ℕ)
    (I_ch : Fin (R_blk * b) → ∀ i : Fin s_cell, StrictPart (h_sp i))
    (vec_τ : Fin R_blk → Fin ν → Fin (b + 1))
    (idx : ∀ (r : Fin R_blk) (κ : Fin ν), Fin (Nat.choose b (vec_τ r κ).1)) : K :=
  ∏ sp : Fin (2 * (R_blk * b)),
    let rm := (part4d_eBlock R_blk b hb).symm ⟨sp.1 / 2, by omega⟩
    let F_set : Fin ν → Finset ℕ := fun κ =>
      if rm.2 ∈ ((subsetEquiv b (vec_τ rm.1 κ)).symm (idx rm.1 κ)).1 then {0} else ∅
    pfaffianList (cauchyPairEntry (Fin.append z_P ξ_P))
      (cauchyVerts
        (m := Fin.append (fun i => if sp.1 % 2 = 0 then h_sp i else 0)
          (fun κ => ∑ x ∈ F_set κ, (2 * x + 1)))
        (Fin.addCases
          (motive := fun x => StrictPart (Fin.append
            (fun i => if sp.1 % 2 = 0 then h_sp i else 0)
            (fun κ => ∑ x ∈ F_set κ, (2 * x + 1)) x))
          (fun i => if hpar : sp.1 % 2 = 0 then ⟨(I_ch ⟨sp.1 / 2, by omega⟩ i).1, by simp [hpar, (I_ch _ i).2]⟩
            else ⟨∅, by simp [hpar]⟩)
          (fun κ => ⟨F_set κ, by simp⟩)))

/-- Helper 4d-A: Expand `∏ sp, L (I_ch sp)` into `(vec_τ, idx)` sums with `c_J`. -/
private lemma part4d_lhs_expand {K : Type} [Field K] {s_cell ν R_blk b : ℕ} (hb : 1 ≤ b)
    (z_P : Fin s_cell → K) (ξ_P : Fin ν → K) (h_sp : Fin s_cell → ℕ)
    (L : (∀ i : Fin s_cell, StrictPart (h_sp i)) → K)
    (α' : Finset (Fin ν) → K) (N_gen : ℕ)
    (hα'_supp : ∀ T : Finset (Fin ν), α' T ≠ 0 → T.card ≤ N_gen ∧ T.card % 2 = 0)
    (htwin : ∀ I : ∀ i : Fin s_cell, StrictPart (h_sp i),
      L I = ∑ T : Finset (Fin ν), α' T *
        (pfaffianList (cauchyPairEntry (Fin.append z_P ξ_P))
          (cauchyVerts
            (m := Fin.append h_sp (fun κ => if κ ∈ T then 1 else 0))
            (Fin.addCases (motive := fun x => StrictPart (Fin.append h_sp (fun κ => if κ ∈ T then 1 else 0) x))
              (fun i => ⟨(I i).1, by simp [(I i).2]⟩)
              (fun κ => ⟨if κ ∈ T then {0} else ∅, by simp only [Fin.append_right]; split_ifs <;> simp⟩))) *
         pfaffianList (cauchyPairEntry (Fin.append z_P ξ_P))
          (cauchyVerts
            (m := Fin.append (fun _ => 0) (fun κ => if κ ∈ T then 1 else 0))
            (Fin.addCases (motive := fun x => StrictPart (Fin.append (fun _ => 0) (fun κ => if κ ∈ T then 1 else 0) x))
              (fun _ => ⟨∅, by simp⟩)
              (fun κ => ⟨if κ ∈ T then {0} else ∅, by simp only [Fin.append_right]; split_ifs <;> simp⟩)))))
    (I_ch : Fin (R_blk * b) → ∀ i : Fin s_cell, StrictPart (h_sp i)) :
    (∏ sp : Fin (R_blk * b), L (I_ch sp)) =
      ∑ vec_τ : Fin R_blk → Fin ν → Fin (b + 1),
        if ∀ r : Fin R_blk, (∑ κ : Fin ν, (vec_τ r κ).1) ≤ b * N_gen then
          ∑ idx : ∀ (r : Fin R_blk) (κ : Fin ν), Fin (Nat.choose b (vec_τ r κ).1),
            (∏ r : Fin R_blk, ∏ m : Fin b, α' (part4d_TofIdx (vec_τ r) (idx r) m)) *
            part4d_pfA_term hb z_P ξ_P h_sp I_ch vec_τ idx
        else 0 := by
  let eBlock := part4d_eBlock R_blk b hb
  rw [← Equiv.prod_comp eBlock]
  have htwin_blk : ∀ rm : Fin R_blk × Fin b, L (I_ch (eBlock rm)) =
      ∑ T : Finset (Fin ν), α' T *
        (pfaffianList (cauchyPairEntry (Fin.append z_P ξ_P))
          (cauchyVerts
            (m := Fin.append h_sp (fun κ => if κ ∈ T then 1 else 0))
            (Fin.addCases (motive := fun x => StrictPart (Fin.append h_sp (fun κ => if κ ∈ T then 1 else 0) x))
              (fun i => ⟨(I_ch (eBlock rm) i).1, by simp [(I_ch (eBlock rm) i).2]⟩)
              (fun κ => ⟨if κ ∈ T then {0} else ∅, by simp only [Fin.append_right]; split_ifs <;> simp⟩))) *
         pfaffianList (cauchyPairEntry (Fin.append z_P ξ_P))
          (cauchyVerts
            (m := Fin.append (fun _ => 0) (fun κ => if κ ∈ T then 1 else 0))
            (Fin.addCases (motive := fun x => StrictPart (Fin.append (fun _ => 0) (fun κ => if κ ∈ T then 1 else 0) x))
              (fun _ => ⟨∅, by simp⟩)
              (fun κ => ⟨if κ ∈ T then {0} else ∅, by simp only [Fin.append_right]; split_ifs <;> simp⟩)))) :=
    fun rm => htwin (I_ch (eBlock rm))
  simp_rw [htwin_blk]
  rw [Fintype.prod_sum]
  let eT : (Σ vec_τ : Fin R_blk → Fin ν → Fin (b + 1),
      ∀ (r : Fin R_blk) (κ : Fin ν), Fin (Nat.choose b (vec_τ r κ).1)) ≃
      (Fin R_blk × Fin b → Finset (Fin ν)) :=
    { toFun := fun ⟨vec_τ, idx⟩ rm => part4d_TofIdx (vec_τ rm.1) (idx rm.1) rm.2
      invFun := fun T_mat =>
        ⟨fun r κ => ⟨(Finset.univ.filter fun m : Fin b => κ ∈ T_mat (r, m)).card,
            Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩,
         fun r κ => subsetEquiv b _ ⟨Finset.univ.filter fun m : Fin b => κ ∈ T_mat (r, m), rfl⟩⟩
      left_inv := fun ⟨vec_τ, idx⟩ => by
        have hv : (fun r κ => (⟨(Finset.univ.filter fun m : Fin b => κ ∈ part4d_TofIdx (vec_τ r) (idx r) m).card,
            Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩ : Fin (b + 1))) = vec_τ := by
          funext r κ; apply Fin.ext; dsimp only
          have hset : (Finset.univ.filter fun m : Fin b => κ ∈ part4d_TofIdx (vec_τ r) (idx r) m) =
              ((subsetEquiv b (vec_τ r κ)).symm (idx r κ)).1 := by ext m; simp [part4d_TofIdx]
          rw [hset]; exact ((subsetEquiv b (vec_τ r κ)).symm (idx r κ)).2
        have hidx_eq : ∀ (v₁ v₂ : Fin R_blk → Fin ν → Fin (b + 1)) (_heq : v₁ = v₂)
            (f₁ : ∀ r κ, Fin (Nat.choose b (v₁ r κ).1)) (f₂ : ∀ r κ, Fin (Nat.choose b (v₂ r κ).1)),
            (∀ r κ, ((subsetEquiv b (v₁ r κ)).symm (f₁ r κ)).1 = ((subsetEquiv b (v₂ r κ)).symm (f₂ r κ)).1) →
            HEq f₁ f₂ := by
          rintro v₁ _ rfl f₁ f₂ h; rw [heq_eq_eq]; funext r κ
          exact (subsetEquiv b (v₁ r κ)).symm.injective (Subtype.ext (h r κ))
        exact Sigma.ext hv (hidx_eq _ _ hv _ _ fun r κ => by
          rw [Equiv.symm_apply_apply]; ext m; simp [part4d_TofIdx])
      right_inv := fun T_mat => by
        funext ⟨r, m⟩; ext κ
        simp only [part4d_TofIdx, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply] }
  rw [← Equiv.sum_comp eT, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun vec_τ _ => ?_
  by_cases hτ_ok : ∀ r : Fin R_blk, (∑ κ : Fin ν, (vec_τ r κ).1) ≤ b * N_gen
  · rw [if_pos hτ_ok]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    · rw [Fintype.prod_prod_type]; rfl
    · unfold part4d_pfA_term
      let e2 : Fin (R_blk * b) × Fin 2 ≃ Fin (2 * (R_blk * b)) :=
        { toFun := fun ⟨k, p⟩ => ⟨2 * k.1 + p.1, by omega⟩
          invFun := fun sp => (⟨sp.1 / 2, by omega⟩, ⟨sp.1 % 2, by omega⟩)
          left_inv := fun ⟨k, p⟩ => Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
          right_inv := fun sp => Fin.ext (by dsimp; omega) }
      symm
      rw [← Equiv.prod_comp e2, Fintype.prod_prod_type, ← Equiv.prod_comp eBlock]
      symm
      refine Finset.prod_congr rfl fun rm _ => ?_
      rw [Fin.prod_univ_two]
      have hpf_congr : ∀ (m₁ m₂ : Fin (s_cell + ν) → ℕ)
          (I₁ : ∀ x, StrictPart (m₁ x)) (I₂ : ∀ x, StrictPart (m₂ x)),
          (∀ x, (I₁ x).1 = (I₂ x).1) →
          pfaffianList (cauchyPairEntry (Fin.append z_P ξ_P)) (cauchyVerts I₁) =
          pfaffianList (cauchyPairEntry (Fin.append z_P ξ_P)) (cauchyVerts I₂) := by
        intro m₁ m₂ I₁ I₂ hI; congr 1
        unfold cauchyVerts; refine List.flatMap_congr fun x _ => ?_; rw [hI x]
      congr 1
      · refine hpf_congr _ _ _ _ fun x => ?_
        cases x using Fin.addCases with
        | left i =>
          simp only [Fin.addCases_left, e2, Equiv.coe_fn_mk, Fin.val_zero, add_zero]
          have hmod : 2 * (eBlock rm).1 % 2 = 0 := by omega
          have hdiv : (⟨2 * (eBlock rm).1 / 2, by omega⟩ : Fin (R_blk * b)) = eBlock rm := Fin.ext (by dsimp; omega)
          rw [dif_pos hmod]; dsimp only; rw [hdiv]
        | right κ =>
          simp only [Fin.addCases_right, e2, Equiv.coe_fn_mk, Fin.val_zero, add_zero]
          have hdiv : (⟨2 * (eBlock rm).1 / 2, by omega⟩ : Fin (R_blk * b)) = eBlock rm := Fin.ext (by dsimp; omega)
          have haux : ∀ p : Fin (R_blk * b), p = eBlock rm →
              (if κ ∈ eT ⟨vec_τ, idx⟩ rm then ({0} : Finset ℕ) else ∅) =
              (if (eBlock.symm p).2 ∈ ((subsetEquiv b (vec_τ (eBlock.symm p).1 κ)).symm (idx (eBlock.symm p).1 κ)).1
               then ({0} : Finset ℕ) else ∅) := by
            rintro _ rfl
            rw [Equiv.symm_apply_apply]
            dsimp only [eT, Equiv.coe_fn_mk]
            simp only [part4d_TofIdx, Finset.mem_filter, Finset.mem_univ, true_and]
          exact haux _ hdiv
      · refine hpf_congr _ _ _ _ fun x => ?_
        cases x using Fin.addCases with
        | left i =>
          simp only [Fin.addCases_left, e2, Equiv.coe_fn_mk, Fin.val_one]
          have hmod : (2 * (eBlock rm).1 + 1) % 2 ≠ 0 := by omega
          rw [dif_neg hmod]
        | right κ =>
          simp only [Fin.addCases_right, e2, Equiv.coe_fn_mk, Fin.val_one]
          have hdiv : (⟨(2 * (eBlock rm).1 + 1) / 2, by omega⟩ : Fin (R_blk * b)) = eBlock rm := Fin.ext (by dsimp; omega)
          have haux : ∀ p : Fin (R_blk * b), p = eBlock rm →
              (if κ ∈ eT ⟨vec_τ, idx⟩ rm then ({0} : Finset ℕ) else ∅) =
              (if (eBlock.symm p).2 ∈ ((subsetEquiv b (vec_τ (eBlock.symm p).1 κ)).symm (idx (eBlock.symm p).1 κ)).1
               then ({0} : Finset ℕ) else ∅) := by
            rintro _ rfl
            rw [Equiv.symm_apply_apply]
            dsimp only [eT, Equiv.coe_fn_mk]
            simp only [part4d_TofIdx, Finset.mem_filter, Finset.mem_univ, true_and]
          exact haux _ hdiv
  · rw [if_neg hτ_ok]
    refine Finset.sum_eq_zero fun idx _ => ?_
    push Not at hτ_ok
    obtain ⟨r0, hr0⟩ := hτ_ok
    have h0 : ∃ m0 : Fin b, α' (part4d_TofIdx (vec_τ r0) (idx r0) m0) = 0 := by
      by_contra hall; push Not at hall
      have hsum_le : (∑ m : Fin b, (part4d_TofIdx (vec_τ r0) (idx r0) m).card) ≤ b * N_gen := by
        calc ∑ m : Fin b, (part4d_TofIdx (vec_τ r0) (idx r0) m).card
            ≤ ∑ _m : Fin b, N_gen := Finset.sum_le_sum fun m _ => (hα'_supp _ (hall m)).1
          _ = b * N_gen := by simp
      have hsum_eq : (∑ m : Fin b, (part4d_TofIdx (vec_τ r0) (idx r0) m).card) =
          ∑ κ : Fin ν, (vec_τ r0 κ).1 := by
        simp_rw [part4d_TofIdx, Finset.card_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun κ _ => ?_
        rw [← Finset.card_filter]
        have hset : (Finset.univ.filter fun m : Fin b => m ∈ ((subsetEquiv b (vec_τ r0 κ)).symm (idx r0 κ)).1) =
            ((subsetEquiv b (vec_τ r0 κ)).symm (idx r0 κ)).1 := by ext m; simp
        rw [hset]; exact ((subsetEquiv b (vec_τ r0 κ)).symm (idx r0 κ)).2
      omega
    obtain ⟨m0, hm0⟩ := h0
    exact Finset.prod_eq_zero (Finset.mem_univ (r0, m0)) (by dsimp only [eT, Equiv.coe_fn_mk]; rw [hm0, zero_mul])

/-- Top-level `plantTable` definition shared between `part4d_collapse_hB` and `part4d_single_chunk`. -/
private def part4d_plantTable {K : Type} [Field K] {ν R_blk b N_max N_gen M_B_max : ℕ}
    (M_κ : (Fin ν → Fin (b + 1)) → Fin ν → ℕ)
    (L_plant : ∀ (τ : Fin ν → Fin (b + 1)), (∑ κ : Fin ν, (τ κ).1) ≤ b * N_gen →
      ∀ (d : ℕ), 1 ≤ d → ∀ κ : Fin ν, Fin N_max →
        ∀ h : Fin d → ∀ κ' : Fin ν, Fin (M_κ τ κ' + 1),
          (∀ r : Fin d, StrictPart (h r κ).1) →
          (∀ r : Fin d, StrictPart (h r κ).1) →
          (Fin d → Fin (Nat.choose b (τ κ).1)) → K)
    (hist : (Fin ν → Fin (b + 1)) → Fin (R_blk + 1))
    (s_br : (Fin ν → Fin (b + 1)) → Fin N_max)
    (E_A_ch : Fin ν → Fin (2 * R_blk * b + 1))
    (E_B_ch : Fin ν → Fin (2 * R_blk * M_B_max + 1))
    (κ : Fin ν) (sel : Fin (part4d_selW R_blk ν b M_B_max) → Bool)
    (F_A_κ : StrictPartPow (2 * (R_blk * b)) (E_A_ch κ).1)
    (F_B_κ : StrictPartPow (2 * R_blk) (E_B_ch κ).1) : K :=
  match part4d_decodeSel R_blk ν b M_B_max sel with
  | none => 0
  | some (vτ, hB) =>
    if hglob : part4d_histOf vτ = hist ∧
        (∀ r, (∑ κ', (vτ r κ').1) ≤ b * N_gen) ∧
        (∀ r κ', (hB r κ').1 ≤ M_κ (vτ r) κ') ∧
        (∀ τ, (hist τ).1 = 0 → (s_br τ).1 = 0) ∧
        part4d_okFA vτ κ F_A_κ ∧ part4d_okFB hB κ F_B_κ then
      ∏ τ : Fin ν → Fin (b + 1),
        if hpos : 1 ≤ (part4d_histOf vτ τ).1 then
          have hτ_le : (∑ κ', (τ κ').1) ≤ b * N_gen := by
            rw [← part4d_fiberOf_mem vτ τ ⟨0, hpos⟩]; exact hglob.2.1 _
          let h_fib : Fin (part4d_histOf vτ τ).1 → ∀ κ', Fin (M_κ τ κ' + 1) := fun i κ' =>
            ⟨(hB (part4d_fiberOf vτ τ i) κ').1, Nat.lt_succ_of_le
              (le_of_le_of_eq (hglob.2.2.1 (part4d_fiberOf vτ τ i) κ')
                (congrArg (fun x => M_κ x κ') (part4d_fiberOf_mem vτ τ i)))⟩
          let w₀_fib : ∀ i : Fin (part4d_histOf vτ τ).1, StrictPart (h_fib i κ).1 := fun i =>
            ⟨F_B_κ.1 ⟨2 * (part4d_fiberOf vτ τ i).1, by omega⟩, (hglob.2.2.2.2.2 (part4d_fiberOf vτ τ i)).1⟩
          let w₁_fib : ∀ i : Fin (part4d_histOf vτ τ).1, StrictPart (h_fib i κ).1 := fun i =>
            ⟨F_B_κ.1 ⟨2 * (part4d_fiberOf vτ τ i).1 + 1, by omega⟩, (hglob.2.2.2.2.2 (part4d_fiberOf vτ τ i)).2⟩
          let idx_fib : Fin (part4d_histOf vτ τ).1 → Fin (Nat.choose b (τ κ).1) := fun i =>
            subsetEquiv b (τ κ) ⟨Finset.univ.filter fun m : Fin b =>
              0 ∈ F_A_κ.1 ⟨2 * ((part4d_fiberOf vτ τ i).1 * b + m.1), by
                have : (part4d_fiberOf vτ τ i).1 * b + m.1 < R_blk * b := by
                  calc (part4d_fiberOf vτ τ i).1 * b + m.1 < (part4d_fiberOf vτ τ i).1 * b + b := Nat.add_lt_add_left m.2 _
                    _ = ((part4d_fiberOf vτ τ i).1 + 1) * b := by ring
                    _ ≤ R_blk * b := Nat.mul_le_mul_right _ (part4d_fiberOf vτ τ i).2
                omega⟩,
              (hglob.2.2.2.2.1.2 (part4d_fiberOf vτ τ i)).trans
                (congrArg (fun x => (x κ).1) (part4d_fiberOf_mem vτ τ i))⟩
          L_plant τ hτ_le (part4d_histOf vτ τ).1 hpos κ (s_br τ) h_fib w₀_fib w₁_fib idx_fib
        else 1
    else 0

/-- Top-level `(w₀, w₁)` sum shared between `part4d_collapse_hB`, `part4d_fiber_plant`, and `part4d_single_chunk`. -/
private def part4d_hB_core {K : Type} [Field K] {ν R_blk b N_max N_gen M_B_max : ℕ}
    (ξ : Fin ν → K) (M_κ : (Fin ν → Fin (b + 1)) → Fin ν → ℕ)
    (L_plant : ∀ (τ : Fin ν → Fin (b + 1)), (∑ κ : Fin ν, (τ κ).1) ≤ b * N_gen →
      ∀ (d : ℕ), 1 ≤ d → ∀ κ : Fin ν, Fin N_max →
        ∀ h : Fin d → ∀ κ' : Fin ν, Fin (M_κ τ κ' + 1),
          (∀ r : Fin d, StrictPart (h r κ).1) →
          (∀ r : Fin d, StrictPart (h r κ).1) →
          (Fin d → Fin (Nat.choose b (τ κ).1)) → K)
    (vec_τ : Fin R_blk → Fin ν → Fin (b + 1))
    (hτ_ok : ∀ r : Fin R_blk, (∑ κ : Fin ν, (vec_τ r κ).1) ≤ b * N_gen)
    (h_B : Fin R_blk → Fin ν → Fin (M_B_max + 1))
    (hhB : ∀ r κ, (h_B r κ).1 ≤ M_κ (vec_τ r) κ)
    (s_br : (Fin ν → Fin (b + 1)) → Fin N_max)
    (idx : ∀ r κ, Fin (Nat.choose b (vec_τ r κ).1)) : K :=
  ∑ w₀ : ∀ κ r, StrictPart (h_B r κ).1, ∑ w₁ : ∀ κ r, StrictPart (h_B r κ).1,
    (∏ κ : Fin ν, ∏ τ : Fin ν → Fin (b + 1),
      if hpos : 1 ≤ (part4d_histOf vec_τ τ).1 then
        have hτ_le : (∑ κ', (τ κ').1) ≤ b * N_gen := by
          rw [← part4d_fiberOf_mem vec_τ τ ⟨0, hpos⟩]; exact hτ_ok _
        let h_fib : Fin (part4d_histOf vec_τ τ).1 → ∀ κ', Fin (M_κ τ κ' + 1) := fun i κ' =>
          ⟨(h_B (part4d_fiberOf vec_τ τ i) κ').1, Nat.lt_succ_of_le
            (le_of_le_of_eq (hhB (part4d_fiberOf vec_τ τ i) κ')
              (congrArg (fun x => M_κ x κ') (part4d_fiberOf_mem vec_τ τ i)))⟩
        L_plant τ hτ_le (part4d_histOf vec_τ τ).1 hpos κ (s_br τ) h_fib
          (fun i => w₀ κ (part4d_fiberOf vec_τ τ i))
          (fun i => w₁ κ (part4d_fiberOf vec_τ τ i))
          (fun i => ⟨(idx (part4d_fiberOf vec_τ τ i) κ).1,
            Nat.lt_of_lt_of_eq (idx (part4d_fiberOf vec_τ τ i) κ).2
              (congrArg (fun x => Nat.choose b (x κ).1) (part4d_fiberOf_mem vec_τ τ i))⟩)
      else 1) *
    (∏ r : Fin R_blk,
      pfaffianList (cauchyPairEntry ξ) (cauchyVerts (m := fun κ => (h_B r κ).1) (fun κ => w₀ κ r)) *
      pfaffianList (cauchyPairEntry ξ) (cauchyVerts (m := fun κ => (h_B r κ).1) (fun κ => w₁ κ r)))

/-- Helper 4d-B: Collapse the single-chunk RHS for fixed `(vec_τ, h_B)` to `(idx, w₀, w₁)`. -/
private lemma part4d_collapse_hB {K : Type} [Field K] {s_cell ν R_blk b N_max N_gen M_B_max E_B_tot_cap : ℕ}
    (hν : 1 < ν) (hb : 1 ≤ b)
    (z_P : Fin s_cell → K) (ξ_P : Fin ν → K) (ξ : Fin ν → K) (h_sp : Fin s_cell → ℕ)
    (M_κ : (Fin ν → Fin (b + 1)) → Fin ν → ℕ)
    (L_plant : ∀ (τ : Fin ν → Fin (b + 1)), (∑ κ : Fin ν, (τ κ).1) ≤ b * N_gen →
      ∀ (d : ℕ), 1 ≤ d → ∀ κ : Fin ν, Fin N_max →
        ∀ h : Fin d → ∀ κ' : Fin ν, Fin (M_κ τ κ' + 1),
          (∀ r : Fin d, StrictPart (h r κ).1) →
          (∀ r : Fin d, StrictPart (h r κ).1) →
          (Fin d → Fin (Nat.choose b (τ κ).1)) → K)
    (hEB_cap : ∀ (vec_τ : Fin R_blk → Fin ν → Fin (b + 1)),
      (∀ r, (∑ κ, (vec_τ r κ).1) ≤ b * N_gen) →
      ∀ (h_B : Fin R_blk → Fin ν → Fin (M_B_max + 1)),
      (∀ r κ, (h_B r κ).1 ≤ M_κ (vec_τ r) κ) →
      (∑ κ : Fin ν, 2 * ∑ r : Fin R_blk, (h_B r κ).1) ≤ E_B_tot_cap)
    (I_ch : Fin (R_blk * b) → ∀ i : Fin s_cell, StrictPart (h_sp i))
    (vec_τ : Fin R_blk → Fin ν → Fin (b + 1))
    (hτ_ok : ∀ r : Fin R_blk, (∑ κ : Fin ν, (vec_τ r κ).1) ≤ b * N_gen)
    (h_B : Fin R_blk → Fin ν → Fin (M_B_max + 1)) :
    let BType := Fin ν → Fin (b + 1)
    let plantTable := part4d_plantTable (R_blk := R_blk) (N_max := N_max) (N_gen := N_gen) (M_B_max := M_B_max) M_κ L_plant
    (∑ hist : BType → Fin (R_blk + 1), ∑ s_br : BType → Fin N_max,
      ∑ E_A_ch : Fin ν → Fin (2 * R_blk * b + 1), ∑ E_B_ch : Fin ν → Fin (2 * R_blk * M_B_max + 1),
        if (∑ τ : BType, (hist τ).1) = R_blk ∧
           (∑ κ : Fin ν, (E_A_ch κ).1) ≤ 2 * R_blk * b * N_gen ∧
           (∑ κ : Fin ν, (E_B_ch κ).1) ≤ E_B_tot_cap ∧
           (∀ κ : Fin ν, (E_A_ch κ).1 % 2 = 0 ∧ (E_B_ch κ).1 % 2 = 0) then
          ∑ F_A : ∀ κ : Fin ν, StrictPartPow (2 * (R_blk * b)) (E_A_ch κ).1,
            ∑ F_B : ∀ κ : Fin ν, StrictPartPow (2 * R_blk) (E_B_ch κ).1,
              if (∀ (κ : Fin ν) (r : Fin (R_blk * b)),
                    (∑ x ∈ (F_A κ).1 ⟨2 * r.1, by omega⟩, (2 * x + 1)) % 2 =
                    (∑ x ∈ (F_A κ).1 ⟨2 * r.1 + 1, by omega⟩, (2 * x + 1)) % 2) ∧
                 (∀ (κ : Fin ν) (r : Fin R_blk),
                    (∑ x ∈ (F_B κ).1 ⟨2 * r.1, by omega⟩, (2 * x + 1)) % 2 =
                    (∑ x ∈ (F_B κ).1 ⟨2 * r.1 + 1, by omega⟩, (2 * x + 1)) % 2) then
                (∏ κ : Fin ν, plantTable hist s_br E_A_ch E_B_ch κ
                  (part4d_encodeSel R_blk ν b M_B_max vec_τ h_B) (F_A κ) (F_B κ)) *
                (∏ sp : Fin (2 * (R_blk * b)),
                  pfaffianList (cauchyPairEntry (Fin.append z_P ξ_P))
                    (cauchyVerts
                      (m := Fin.append
                        (fun i => if sp.1 % 2 = 0 then h_sp i else 0)
                        (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)))
                      (Fin.addCases
                        (motive := fun x => StrictPart (Fin.append
                          (fun i => if sp.1 % 2 = 0 then h_sp i else 0)
                          (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)) x))
                        (fun i => if hpar : sp.1 % 2 = 0 then ⟨(I_ch ⟨sp.1 / 2, by omega⟩ i).1, by simp [hpar, (I_ch _ i).2]⟩
                          else ⟨∅, by simp [hpar]⟩)
                        (fun κ => ⟨(F_A κ).1 sp, by simp⟩)))) *
                (∏ sp' : Fin (2 * R_blk),
                  pfaffianList (cauchyPairEntry ξ)
                    (cauchyVerts (m := fun κ => ∑ x ∈ (F_B κ).1 sp', (2 * x + 1))
                      (fun κ => ⟨(F_B κ).1 sp', rfl⟩)))
              else 0
        else 0) =
    if hhB : ∀ r κ, (h_B r κ).1 ≤ M_κ (vec_τ r) κ then
      ∑ s_br : BType → Fin N_max,
        if ∀ τ : BType, (part4d_histOf vec_τ τ).1 = 0 → (s_br τ).1 = 0 then
          ∑ idx : ∀ r κ, Fin (Nat.choose b (vec_τ r κ).1),
            part4d_hB_core ξ M_κ L_plant vec_τ hτ_ok h_B hhB s_br idx *
            part4d_pfA_term hb z_P ξ_P h_sp I_ch vec_τ idx
        else 0
    else 0 := by
  intro BType plantTable
  dsimp only [part4d_hB_core]
  let κ0 : Fin ν := ⟨0, by omega⟩
  let eBlock := part4d_eBlock R_blk b hb
  let EA0 : Fin ν → Fin (2 * R_blk * b + 1) := fun κ =>
    ⟨2 * ∑ r : Fin R_blk, (vec_τ r κ).1, Nat.lt_succ_of_le (by
      have hle : (∑ r : Fin R_blk, (vec_τ r κ).1) ≤ R_blk * b :=
        (Finset.sum_le_sum fun r _ => Nat.le_of_lt_succ (vec_τ r κ).2).trans (by simp)
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 hle)⟩
  let EB0 : Fin ν → Fin (2 * R_blk * M_B_max + 1) := fun κ =>
    ⟨2 * ∑ r : Fin R_blk, (h_B r κ).1, Nat.lt_succ_of_le (by
      have hle : (∑ r : Fin R_blk, (h_B r κ).1) ≤ R_blk * M_B_max :=
        (Finset.sum_le_sum fun r _ => Nat.le_of_lt_succ (h_B r κ).2).trans (by simp)
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 hle)⟩
  let e2b : Fin R_blk × Fin b × Fin 2 ≃ Fin (2 * (R_blk * b)) :=
    { toFun := fun ⟨r, m, p⟩ => ⟨2 * (r.1 * b + m.1) + p.1, by
        have : r.1 * b + m.1 < R_blk * b := by
          calc r.1 * b + m.1 < r.1 * b + b := Nat.add_lt_add_left m.2 _
            _ = (r.1 + 1) * b := by ring
            _ ≤ R_blk * b := Nat.mul_le_mul_right _ r.2
        omega⟩
      invFun := fun sp => (⟨(sp.1 / 2) / b, (Nat.div_lt_iff_lt_mul hb).mpr (by omega)⟩,
        ⟨(sp.1 / 2) % b, Nat.mod_lt _ hb⟩, ⟨sp.1 % 2, by omega⟩)
      left_inv := fun ⟨r, m, p⟩ => by
        have hd : (2 * (r.1 * b + m.1) + p.1) / 2 = r.1 * b + m.1 := by omega
        have hm : (2 * (r.1 * b + m.1) + p.1) % 2 = p.1 := by omega
        refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext hm))
        · dsimp; rw [hd, Nat.mul_comm r.1 b, Nat.mul_add_div hb, Nat.div_eq_of_lt m.2, add_zero]
        · dsimp; rw [hd, Nat.mul_comm r.1 b, Nat.mul_add_mod, Nat.mod_eq_of_lt m.2]
      right_inv := fun sp => Fin.ext (by
        dsimp; have h1 := Nat.div_add_mod (sp.1 / 2) b; rw [Nat.mul_comm b] at h1; omega) }
  let e2r : Fin R_blk × Fin 2 ≃ Fin (2 * R_blk) :=
    { toFun := fun ⟨r, p⟩ => ⟨2 * r.1 + p.1, by omega⟩
      invFun := fun sp => (⟨sp.1 / 2, by omega⟩, ⟨sp.1 % 2, by omega⟩)
      left_inv := fun ⟨r, p⟩ => Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
      right_inv := fun sp => Fin.ext (by dsimp; omega) }
  rw [Finset.sum_eq_single (part4d_histOf vec_τ)]
  · by_cases hhB : ∀ r κ, (h_B r κ).1 ≤ M_κ (vec_τ r) κ
    · rw [dif_pos hhB]
      refine Finset.sum_congr rfl fun s_br _ => ?_
      by_cases hsbr : ∀ τ : BType, (part4d_histOf vec_τ τ).1 = 0 → (s_br τ).1 = 0
      · rw [if_pos hsbr]
        have hEA_uniq : ∀ (E_A : Fin ν → Fin (2 * R_blk * b + 1)) (F_A : ∀ κ, StrictPartPow (2 * (R_blk * b)) (E_A κ).1),
            (∀ κ, part4d_okFA vec_τ κ (F_A κ)) → E_A = EA0 := by
          intro E_A F_A hok
          funext κ; apply Fin.ext; dsimp only [EA0]
          rw [← (F_A κ).2, ← Equiv.sum_comp e2b, Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Fintype.sum_prod_type, ← (hok κ).2 r, Finset.card_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Fin.sum_univ_two]
          have hrm := (hok κ).1 r m
          have hsp0 : e2b (r, m, 0) = ⟨2 * (r.1 * b + m.1), by
            have : r.1 * b + m.1 < R_blk * b := by
              calc r.1 * b + m.1 < r.1 * b + b := Nat.add_lt_add_left m.2 _
                _ = (r.1 + 1) * b := by ring
                _ ≤ R_blk * b := Nat.mul_le_mul_right _ r.2
            omega⟩ := Fin.ext (by simp [e2b])
          have hsp1 : e2b (r, m, 1) = ⟨2 * (r.1 * b + m.1) + 1, by
            have : r.1 * b + m.1 < R_blk * b := by
              calc r.1 * b + m.1 < r.1 * b + b := Nat.add_lt_add_left m.2 _
                _ = (r.1 + 1) * b := by ring
                _ ≤ R_blk * b := Nat.mul_le_mul_right _ r.2
            omega⟩ := Fin.ext (by simp [e2b])
          rw [hsp0, hsp1, hrm.2]; rcases hrm.1 with h0 | h0 <;> simp [h0]
        have hEB_uniq : ∀ (E_B : Fin ν → Fin (2 * R_blk * M_B_max + 1)) (F_B : ∀ κ, StrictPartPow (2 * R_blk) (E_B κ).1),
            (∀ κ, part4d_okFB h_B κ (F_B κ)) → E_B = EB0 := by
          intro E_B F_B hok
          funext κ; apply Fin.ext; dsimp only [EB0]
          rw [← (F_B κ).2, ← Equiv.sum_comp e2r, Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Fin.sum_univ_two]
          have h1 := (hok κ r).1; have h2 := (hok κ r).2
          have hs0 : e2r (r, 0) = ⟨2 * r.1, by omega⟩ := Fin.ext (by simp [e2r])
          have hs1 : e2r (r, 1) = ⟨2 * r.1 + 1, by omega⟩ := Fin.ext (by simp [e2r])
          rw [hs0, hs1, h1, h2]; omega
        rw [Finset.sum_eq_single EA0]
        · rw [Finset.sum_eq_single EB0]
          · have hcond_ok : (∑ τ : BType, (part4d_histOf vec_τ τ).1) = R_blk ∧
                (∑ κ : Fin ν, (EA0 κ).1) ≤ 2 * R_blk * b * N_gen ∧
                (∑ κ : Fin ν, (EB0 κ).1) ≤ E_B_tot_cap ∧
                (∀ κ : Fin ν, (EA0 κ).1 % 2 = 0 ∧ (EB0 κ).1 % 2 = 0) := by
              refine ⟨part4d_histOf_sum vec_τ, ?_, hEB_cap vec_τ hτ_ok h_B hhB,
                fun κ => ⟨by dsimp [EA0]; omega, by dsimp [EB0]; omega⟩⟩
              dsimp only [EA0]; rw [← Finset.mul_sum, Finset.sum_comm]
              have hsum_r : (∑ r : Fin R_blk, ∑ κ : Fin ν, (vec_τ r κ).1) ≤ R_blk * (b * N_gen) :=
                (Finset.sum_le_sum fun r _ => hτ_ok r).trans (by simp)
              nlinarith
            rw [if_pos hcond_ok]
            -- Biject valid `F_A ↔ idx` and valid `F_B ↔ (w₀, w₁)`!
            let mkFA (idx : ∀ r κ, Fin (Nat.choose b (vec_τ r κ).1)) (κ : Fin ν) :
                StrictPartPow (2 * (R_blk * b)) (EA0 κ).1 :=
              ⟨fun sp =>
                let rm := eBlock.symm ⟨sp.1 / 2, by omega⟩
                if rm.2 ∈ ((subsetEquiv b (vec_τ rm.1 κ)).symm (idx rm.1 κ)).1 then {0} else ∅, by
                rw [← Equiv.sum_comp e2b, Fintype.sum_prod_type]
                dsimp only [EA0]; rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun r _ => ?_
                rw [Fintype.sum_prod_type]
                have hcard := ((subsetEquiv b (vec_τ r κ)).symm (idx r κ)).2
                rw [← hcard, Finset.card_eq_sum_ones, Finset.mul_sum]
                have hsum_m : (∑ m : Fin b, ∑ p : Fin 2,
                    ∑ x ∈ (if (eBlock.symm ⟨(e2b (r, m, p)).1 / 2, by omega⟩).2 ∈
                        ((subsetEquiv b (vec_τ (eBlock.symm ⟨(e2b (r, m, p)).1 / 2, by omega⟩).1 κ)).symm
                          (idx (eBlock.symm ⟨(e2b (r, m, p)).1 / 2, by omega⟩).1 κ)).1
                        then ({0} : Finset ℕ) else ∅), (2 * x + 1)) =
                    ∑ m : Fin b, if m ∈ ((subsetEquiv b (vec_τ r κ)).symm (idx r κ)).1 then 2 else 0 := by
                  refine Finset.sum_congr rfl fun m _ => ?_
                  have hrm_eq : ∀ p : Fin 2, eBlock.symm ⟨(e2b (r, m, p)).1 / 2, by omega⟩ = (r, m) := fun p => by
                    have hfin : (⟨(e2b (r, m, p)).1 / 2, by omega⟩ : Fin (R_blk * b)) = eBlock (r, m) :=
                      Fin.ext (by dsimp [e2b, eBlock, part4d_eBlock]; omega)
                    rw [hfin, Equiv.symm_apply_apply]
                  rw [Fin.sum_univ_two, hrm_eq 0, hrm_eq 1]; split_ifs <;> simp
                rw [hsum_m, ← Finset.sum_filter]
                have hfilt : (Finset.univ.filter fun m : Fin b => m ∈ ((subsetEquiv b (vec_τ r κ)).symm (idx r κ)).1) =
                    ((subsetEquiv b (vec_τ r κ)).symm (idx r κ)).1 := by ext m; simp
                rw [hfilt]; simp [mul_one]⟩
            let mkFB (w₀ w₁ : ∀ κ r, StrictPart (h_B r κ).1) (κ : Fin ν) :
                StrictPartPow (2 * R_blk) (EB0 κ).1 :=
              ⟨fun sp' => if sp'.1 % 2 = 0 then (w₀ κ ⟨sp'.1 / 2, by omega⟩).1 else (w₁ κ ⟨sp'.1 / 2, by omega⟩).1, by
                rw [← Equiv.sum_comp e2r, Fintype.sum_prod_type]
                dsimp only [EB0]; rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun r _ => ?_
                rw [Fin.sum_univ_two]
                have h0 : (e2r (r, 0)).1 % 2 = 0 := by dsimp [e2r]; omega
                have h1 : (e2r (r, 1)).1 % 2 ≠ 0 := by dsimp [e2r]; omega
                have hd0 : (⟨(e2r (r, 0)).1 / 2, by omega⟩ : Fin R_blk) = r := Fin.ext (by dsimp [e2r]; omega)
                have hd1 : (⟨(e2r (r, 1)).1 / 2, by omega⟩ : Fin R_blk) = r := Fin.ext (by dsimp [e2r]; omega)
                rw [if_pos h0, if_neg h1, hd0, hd1, (w₀ κ r).2, (w₁ κ r).2]; omega⟩
            have hmkFA_inj : Function.Injective mkFA := fun idx₁ idx₂ h => by
              funext r κ; apply (subsetEquiv b (vec_τ r κ)).symm.injective; apply Subtype.ext; ext m
              have hrb : r.1 * b + m.1 < R_blk * b := (eBlock (r, m)).2
              have hsp := congrFun (congrArg Subtype.val (congrFun h κ)) ⟨2 * (r.1 * b + m.1), by omega⟩
              have hdiv : (⟨2 * (r.1 * b + m.1) / 2, by omega⟩ : Fin (R_blk * b)) = eBlock (r, m) :=
                Fin.ext (by dsimp [eBlock, part4d_eBlock]; omega)
              dsimp only [mkFA] at hsp; rw [hdiv, Equiv.symm_apply_apply] at hsp
              by_cases h1 : m ∈ ((subsetEquiv b (vec_τ r κ)).symm (idx₁ r κ)).1 <;>
                by_cases h2 : m ∈ ((subsetEquiv b (vec_τ r κ)).symm (idx₂ r κ)).1 <;>
                simp [h1, h2] at hsp ⊢
            have hmkFB_inj : Function.Injective (fun p : (∀ κ r, StrictPart (h_B r κ).1) × (∀ κ r, StrictPart (h_B r κ).1) => mkFB p.1 p.2) := by
              rintro ⟨a₀, a₁⟩ ⟨b₀, b₁⟩ h
              refine Prod.ext (funext fun κ => funext fun r => Subtype.ext ?_)
                (funext fun κ => funext fun r => Subtype.ext ?_)
              · have hsp := congrFun (congrArg Subtype.val (congrFun h κ)) ⟨2 * r.1, by omega⟩
                dsimp only [mkFB] at hsp
                have hm : (2 * r.1) % 2 = 0 := by omega
                have hd : (⟨(2 * r.1) / 2, by omega⟩ : Fin R_blk) = r := Fin.ext (by dsimp; omega)
                rw [if_pos hm, if_pos hm, hd] at hsp; exact hsp
              · have hsp := congrFun (congrArg Subtype.val (congrFun h κ)) ⟨2 * r.1 + 1, by omega⟩
                dsimp only [mkFB] at hsp
                have hm : (2 * r.1 + 1) % 2 ≠ 0 := by omega
                have hd : (⟨(2 * r.1 + 1) / 2, by omega⟩ : Fin R_blk) = r := Fin.ext (by dsimp; omega)
                rw [if_neg hm, if_neg hm, hd] at hsp; exact hsp
            have hFA_img : ∀ F_A : ∀ κ, StrictPartPow (2 * (R_blk * b)) (EA0 κ).1,
                (∀ κ, part4d_okFA vec_τ κ (F_A κ)) → ∃ idx, mkFA idx = F_A := by
              intro F_A hok
              refine ⟨fun r κ => subsetEquiv b (vec_τ r κ) ⟨Finset.univ.filter fun m : Fin b =>
                0 ∈ (F_A κ).1 ⟨2 * (r.1 * b + m.1), by
                  have : r.1 * b + m.1 < R_blk * b := by
                    calc r.1 * b + m.1 < r.1 * b + b := Nat.add_lt_add_left m.2 _
                      _ = (r.1 + 1) * b := by ring
                      _ ≤ R_blk * b := Nat.mul_le_mul_right _ r.2
                  omega⟩, (hok κ).2 r⟩, ?_⟩
              funext κ; apply Subtype.ext; funext sp; dsimp only [mkFA]
              set rm := eBlock.symm ⟨sp.1 / 2, by omega⟩
              rw [Equiv.symm_apply_apply]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have hrm_eq : rm.1.1 * b + rm.2.1 = sp.1 / 2 :=
                congrArg Fin.val (Equiv.apply_symm_apply eBlock ⟨sp.1 / 2, by omega⟩)
              have hok_rm := (hok κ).1 rm.1 rm.2
              rcases Nat.mod_two_eq_zero_or_one sp.1 with h | h
              · have hsp0 : sp = ⟨2 * (rm.1.1 * b + rm.2.1), by omega⟩ := Fin.ext (by dsimp; omega)
                rw [hsp0]; rcases hok_rm.1 with h0 | h0 <;> simp [h0]
              · have hsp1 : sp = ⟨2 * (rm.1.1 * b + rm.2.1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [hsp1, hok_rm.2]; rcases hok_rm.1 with h0 | h0 <;> simp [h0]
            have hFB_img : ∀ F_B : ∀ κ, StrictPartPow (2 * R_blk) (EB0 κ).1,
                (∀ κ, part4d_okFB h_B κ (F_B κ)) →
                ∃ p : (∀ κ r, StrictPart (h_B r κ).1) × (∀ κ r, StrictPart (h_B r κ).1), mkFB p.1 p.2 = F_B := by
              intro F_B hok
              refine ⟨(fun κ r => ⟨(F_B κ).1 ⟨2 * r.1, by omega⟩, (hok κ r).1⟩,
                       fun κ r => ⟨(F_B κ).1 ⟨2 * r.1 + 1, by omega⟩, (hok κ r).2⟩), ?_⟩
              funext κ; apply Subtype.ext; funext sp'; dsimp only [mkFB]
              split_ifs with hpar
              · exact congrArg (F_B κ).1 (Fin.ext (by dsimp; omega))
              · exact congrArg (F_B κ).1 (Fin.ext (by dsimp; omega))
            rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image mkFA))]
            · rw [Finset.sum_image (fun _ _ _ _ h => hmkFA_inj h)]
              refine Finset.sum_congr rfl fun idx _ => ?_
              rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun p : (∀ κ r, StrictPart (h_B r κ).1) × (∀ κ r, StrictPart (h_B r κ).1) => mkFB p.1 p.2))]
              · rw [Finset.sum_image (fun _ _ _ _ h => hmkFB_inj h), Fintype.sum_prod_type]
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun w₀ _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun w₁ _ => ?_
                have hpar_FA : ∀ (κ : Fin ν) (r : Fin (R_blk * b)),
                    (∑ x ∈ (mkFA idx κ).1 ⟨2 * r.1, by omega⟩, (2 * x + 1)) % 2 =
                    (∑ x ∈ (mkFA idx κ).1 ⟨2 * r.1 + 1, by omega⟩, (2 * x + 1)) % 2 := fun κ r => by
                  dsimp only [mkFA]
                  have hd : (⟨(2 * r.1) / 2, by omega⟩ : Fin (R_blk * b)) = ⟨(2 * r.1 + 1) / 2, by omega⟩ :=
                    Fin.ext (by dsimp; omega)
                  rw [hd]
                have hpar_FB : ∀ (κ : Fin ν) (r : Fin R_blk),
                    (∑ x ∈ (mkFB w₀ w₁ κ).1 ⟨2 * r.1, by omega⟩, (2 * x + 1)) % 2 =
                    (∑ x ∈ (mkFB w₀ w₁ κ).1 ⟨2 * r.1 + 1, by omega⟩, (2 * x + 1)) % 2 := fun κ r => by
                  dsimp only [mkFB]
                  have h0 : (2 * r.1) % 2 = 0 := by omega
                  have h1 : (2 * r.1 + 1) % 2 ≠ 0 := by omega
                  have hd0 : (⟨(2 * r.1) / 2, by omega⟩ : Fin R_blk) = r := Fin.ext (by dsimp; omega)
                  have hd1 : (⟨(2 * r.1 + 1) / 2, by omega⟩ : Fin R_blk) = r := Fin.ext (by dsimp; omega)
                  rw [if_pos h0, if_neg h1, hd0, hd1, (w₀ κ r).2, (w₁ κ r).2]
                rw [if_pos ⟨hpar_FA, hpar_FB⟩, mul_right_comm]
                have hokFA_mk : ∀ κ, part4d_okFA vec_τ κ (mkFA idx κ) := fun κ => by
                  refine ⟨fun r m => ?_, fun r => ?_⟩
                  · dsimp only [mkFA]
                    have hrb : r.1 * b + m.1 < R_blk * b := (eBlock (r, m)).2
                    have hd0 : (⟨2 * (r.1 * b + m.1) / 2, by omega⟩ : Fin (R_blk * b)) = eBlock (r, m) :=
                      Fin.ext (by dsimp [eBlock, part4d_eBlock]; omega)
                    have hd1 : (⟨(2 * (r.1 * b + m.1) + 1) / 2, by omega⟩ : Fin (R_blk * b)) = eBlock (r, m) :=
                      Fin.ext (by dsimp [eBlock, part4d_eBlock]; omega)
                    rw [hd0, hd1]; split_ifs <;> simp
                  · dsimp only [mkFA]
                    have hset : (Finset.univ.filter fun m : Fin b =>
                        0 ∈ (if (eBlock.symm ⟨2 * (r.1 * b + m.1) / 2, by
                              have hrb : r.1 * b + m.1 < R_blk * b := (eBlock (r, m)).2; omega⟩).2 ∈
                            ((subsetEquiv b (vec_τ (eBlock.symm ⟨2 * (r.1 * b + m.1) / 2, by
                              have hrb : r.1 * b + m.1 < R_blk * b := (eBlock (r, m)).2; omega⟩).1 κ)).symm
                              (idx (eBlock.symm ⟨2 * (r.1 * b + m.1) / 2, by
                                have hrb : r.1 * b + m.1 < R_blk * b := (eBlock (r, m)).2; omega⟩).1 κ)).1
                          then ({0} : Finset ℕ) else ∅)) =
                        ((subsetEquiv b (vec_τ r κ)).symm (idx r κ)).1 := by
                      ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                      have hrb : r.1 * b + m.1 < R_blk * b := (eBlock (r, m)).2
                      have hd0 : (⟨2 * (r.1 * b + m.1) / 2, by omega⟩ : Fin (R_blk * b)) = eBlock (r, m) :=
                        Fin.ext (by dsimp [eBlock, part4d_eBlock]; omega)
                      rw [hd0, Equiv.symm_apply_apply]; split_ifs with hm <;> simp [hm]
                    rw [hset]; exact ((subsetEquiv b (vec_τ r κ)).symm (idx r κ)).2
                have hokFB_mk : ∀ κ, part4d_okFB h_B κ (mkFB w₀ w₁ κ) := fun κ r => by
                  dsimp only [mkFB]
                  have h0 : (2 * r.1) % 2 = 0 := by omega
                  have h1 : (2 * r.1 + 1) % 2 ≠ 0 := by omega
                  have hd0 : (⟨(2 * r.1) / 2, by omega⟩ : Fin R_blk) = r := Fin.ext (by dsimp; omega)
                  have hd1 : (⟨(2 * r.1 + 1) / 2, by omega⟩ : Fin R_blk) = r := Fin.ext (by dsimp; omega)
                  rw [if_pos h0, if_neg h1, hd0, hd1]; exact ⟨(w₀ κ r).2, (w₁ κ r).2⟩
                congr 1
                · congr 1
                  · refine Finset.prod_congr rfl fun κ _ => ?_
                    dsimp only [plantTable, part4d_plantTable]
                    have hglob_mk : part4d_histOf vec_τ = part4d_histOf vec_τ ∧
                        (∀ r, (∑ κ', (vec_τ r κ').1) ≤ b * N_gen) ∧
                        (∀ r κ', (h_B r κ').1 ≤ M_κ (vec_τ r) κ') ∧
                        (∀ τ, (part4d_histOf vec_τ τ).1 = 0 → (s_br τ).1 = 0) ∧
                        part4d_okFA vec_τ κ (mkFA idx κ) ∧ part4d_okFB h_B κ (mkFB w₀ w₁ κ) :=
                      ⟨rfl, hτ_ok, hhB, hsbr, hokFA_mk κ, hokFB_mk κ⟩
                    rw [part4d_decodeSel_encodeSel]; dsimp only; rw [dif_pos hglob_mk]
                    refine Finset.prod_congr rfl fun τ _ => ?_
                    by_cases hpos : 1 ≤ (part4d_histOf vec_τ τ).1
                    · rw [dif_pos hpos, dif_pos hpos]
                      congr 1
                      · funext i; apply Subtype.ext; dsimp only [mkFB]
                        have h0 : (2 * (part4d_fiberOf vec_τ τ i).1) % 2 = 0 := by omega
                        have hd0 : (⟨(2 * (part4d_fiberOf vec_τ τ i).1) / 2, by omega⟩ : Fin R_blk) = part4d_fiberOf vec_τ τ i :=
                          Fin.ext (by dsimp; omega)
                        rw [if_pos h0, hd0]
                      · funext i; apply Subtype.ext; dsimp only [mkFB]
                        have h1 : (2 * (part4d_fiberOf vec_τ τ i).1 + 1) % 2 ≠ 0 := by omega
                        have hd1 : (⟨(2 * (part4d_fiberOf vec_τ τ i).1 + 1) / 2, by omega⟩ : Fin R_blk) = part4d_fiberOf vec_τ τ i :=
                          Fin.ext (by dsimp; omega)
                        rw [if_neg h1, hd1]
                      · funext i
                        have hmem := part4d_fiberOf_mem vec_τ τ i
                        apply (subsetEquiv b (τ κ)).symm.injective
                        rw [Equiv.symm_apply_apply]; apply Subtype.ext; ext m
                        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mkFA]
                        have hrb : (part4d_fiberOf vec_τ τ i).1 * b + m.1 < R_blk * b :=
                          (eBlock (part4d_fiberOf vec_τ τ i, m)).2
                        have hd0 : (⟨2 * ((part4d_fiberOf vec_τ τ i).1 * b + m.1) / 2, by omega⟩ : Fin (R_blk * b)) =
                            eBlock (part4d_fiberOf vec_τ τ i, m) := Fin.ext (by dsimp [eBlock, part4d_eBlock]; omega)
                        rw [hd0, Equiv.symm_apply_apply]
                        have hsub_eq : ∀ (d₁ d₂ : Fin (b + 1)) (hd : d₁ = d₂) (x : Fin (Nat.choose b d₁.1)),
                            ((subsetEquiv b d₂).symm ⟨x.1, Nat.lt_of_lt_of_eq x.2 (congrArg (fun d => Nat.choose b d.1) hd)⟩).1 =
                            ((subsetEquiv b d₁).symm x).1 := by rintro d₁ _ rfl x; rfl
                        rw [hsub_eq (vec_τ (part4d_fiberOf vec_τ τ i) κ) (τ κ) (congrFun hmem κ) (idx (part4d_fiberOf vec_τ τ i) κ)]
                        split_ifs with hm <;> simp [hm]
                    · rw [dif_neg hpos, dif_neg hpos]
                  · rw [← Equiv.prod_comp e2r, Fintype.prod_prod_type]
                    refine Finset.prod_congr rfl fun r _ => ?_
                    rw [Fin.prod_univ_two]
                    have hpf_B_congr : ∀ (m₁ m₂ : Fin ν → ℕ)
                        (I₁ : ∀ κ, StrictPart (m₁ κ)) (I₂ : ∀ κ, StrictPart (m₂ κ)),
                        (∀ κ, (I₁ κ).1 = (I₂ κ).1) →
                        pfaffianList (cauchyPairEntry ξ) (cauchyVerts I₁) =
                        pfaffianList (cauchyPairEntry ξ) (cauchyVerts I₂) := by
                      intro m₁ m₂ I₁ I₂ hI; congr 1
                      unfold cauchyVerts; refine List.flatMap_congr fun κ _ => ?_; rw [hI κ]
                    congr 1
                    · refine hpf_B_congr _ _ _ _ fun κ => ?_
                      dsimp only [mkFB, e2r, Equiv.coe_fn_mk, Fin.val_zero]
                      have h0 : (2 * r.1 + 0) % 2 = 0 := by omega
                      have hd0 : (⟨(2 * r.1 + 0) / 2, by omega⟩ : Fin R_blk) = r := Fin.ext (by dsimp; omega)
                      rw [if_pos h0, hd0]
                    · refine hpf_B_congr _ _ _ _ fun κ => ?_
                      dsimp only [mkFB, e2r, Equiv.coe_fn_mk, Fin.val_one]
                      have h1 : (2 * r.1 + 1) % 2 ≠ 0 := by omega
                      have hd1 : (⟨(2 * r.1 + 1) / 2, by omega⟩ : Fin R_blk) = r := Fin.ext (by dsimp; omega)
                      rw [if_neg h1, hd1]
              · intro F_B _ hnot; split_ifs
                · have hnot_ok : ∃ κ, ¬ part4d_okFB h_B κ (F_B κ) := by
                    by_contra hall; push Not at hall; obtain ⟨p, hp⟩ := hFB_img F_B hall
                    exact hnot (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, hp⟩)
                  obtain ⟨κ1, hκ1⟩ := hnot_ok
                  have h0 : (∏ κ : Fin ν, plantTable (part4d_histOf vec_τ) s_br EA0 EB0 κ
                      (part4d_encodeSel R_blk ν b M_B_max vec_τ h_B) (mkFA idx κ) (F_B κ)) = 0 :=
                    Finset.prod_eq_zero (Finset.mem_univ κ1) (by
                      dsimp only [plantTable, part4d_plantTable]; rw [part4d_decodeSel_encodeSel]; dsimp only; rw [dif_neg (fun h => hκ1 h.2.2.2.2.2)])
                  rw [h0, zero_mul, zero_mul]
                · rfl
            · intro F_A _ hnot; refine Finset.sum_eq_zero fun F_B _ => ?_; split_ifs
              · have hnot_ok : ∃ κ, ¬ part4d_okFA vec_τ κ (F_A κ) := by
                  by_contra hall; push Not at hall; obtain ⟨idx, hidx⟩ := hFA_img F_A hall
                  exact hnot (Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, hidx⟩)
                obtain ⟨κ1, hκ1⟩ := hnot_ok
                have h0 : (∏ κ : Fin ν, plantTable (part4d_histOf vec_τ) s_br EA0 EB0 κ
                    (part4d_encodeSel R_blk ν b M_B_max vec_τ h_B) (F_A κ) (F_B κ)) = 0 :=
                  Finset.prod_eq_zero (Finset.mem_univ κ1) (by
                    dsimp only [plantTable, part4d_plantTable]; rw [part4d_decodeSel_encodeSel]; dsimp only; rw [dif_neg (fun h => hκ1 h.2.2.2.2.1)])
                rw [h0, zero_mul, zero_mul]
              · rfl
          · intro E_B _ hne; split_ifs
            · refine Finset.sum_eq_zero fun F_A _ => Finset.sum_eq_zero fun F_B _ => ?_; split_ifs
              · have hnot_ok : ∃ κ, ¬ part4d_okFB h_B κ (F_B κ) := by
                  by_contra hall; push Not at hall; exact hne (hEB_uniq E_B F_B hall)
                obtain ⟨κ1, hκ1⟩ := hnot_ok
                have h0 : (∏ κ : Fin ν, plantTable (part4d_histOf vec_τ) s_br EA0 E_B κ
                    (part4d_encodeSel R_blk ν b M_B_max vec_τ h_B) (F_A κ) (F_B κ)) = 0 :=
                  Finset.prod_eq_zero (Finset.mem_univ κ1) (by
                    dsimp only [plantTable, part4d_plantTable]; rw [part4d_decodeSel_encodeSel]; dsimp only; rw [dif_neg (fun h => hκ1 h.2.2.2.2.2)])
                rw [h0, zero_mul, zero_mul]
              · rfl
            · rfl
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro E_A _ hne; refine Finset.sum_eq_zero fun E_B _ => ?_; split_ifs
          · refine Finset.sum_eq_zero fun F_A _ => Finset.sum_eq_zero fun F_B _ => ?_; split_ifs
            · have hnot_ok : ∃ κ, ¬ part4d_okFA vec_τ κ (F_A κ) := by
                by_contra hall; push Not at hall; exact hne (hEA_uniq E_A F_A hall)
              obtain ⟨κ1, hκ1⟩ := hnot_ok
              have h0 : (∏ κ : Fin ν, plantTable (part4d_histOf vec_τ) s_br E_A E_B κ
                  (part4d_encodeSel R_blk ν b M_B_max vec_τ h_B) (F_A κ) (F_B κ)) = 0 :=
                Finset.prod_eq_zero (Finset.mem_univ κ1) (by
                  dsimp only [plantTable, part4d_plantTable]; rw [part4d_decodeSel_encodeSel]; dsimp only; rw [dif_neg (fun h => hκ1 h.2.2.2.2.1)])
              rw [h0, zero_mul, zero_mul]
            · rfl
          · rfl
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [if_neg hsbr]
        refine Finset.sum_eq_zero fun E_A _ => Finset.sum_eq_zero fun E_B _ => ?_; split_ifs
        · refine Finset.sum_eq_zero fun F_A _ => Finset.sum_eq_zero fun F_B _ => ?_; split_ifs
          · have h0 : (∏ κ : Fin ν, plantTable (part4d_histOf vec_τ) s_br E_A E_B κ
                (part4d_encodeSel R_blk ν b M_B_max vec_τ h_B) (F_A κ) (F_B κ)) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ κ0) (by
                dsimp only [plantTable, part4d_plantTable]; rw [part4d_decodeSel_encodeSel]; dsimp only; rw [dif_neg (fun h => hsbr h.2.2.2.1)])
            rw [h0, zero_mul, zero_mul]
          · rfl
        · rfl
    · rw [dif_neg hhB]
      refine Finset.sum_eq_zero fun s_br _ => Finset.sum_eq_zero fun E_A _ =>
        Finset.sum_eq_zero fun E_B _ => ?_; split_ifs
      · refine Finset.sum_eq_zero fun F_A _ => Finset.sum_eq_zero fun F_B _ => ?_; split_ifs
        · have h0 : (∏ κ : Fin ν, plantTable (part4d_histOf vec_τ) s_br E_A E_B κ
              (part4d_encodeSel R_blk ν b M_B_max vec_τ h_B) (F_A κ) (F_B κ)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ κ0) (by
              dsimp only [plantTable, part4d_plantTable]; rw [part4d_decodeSel_encodeSel]; dsimp only; rw [dif_neg (fun h => hhB h.2.2.1)])
          rw [h0, zero_mul, zero_mul]
        · rfl
      · rfl
  · intro hist _ hne
    refine Finset.sum_eq_zero fun s_br _ => Finset.sum_eq_zero fun E_A _ =>
      Finset.sum_eq_zero fun E_B _ => ?_; split_ifs
    · refine Finset.sum_eq_zero fun F_A _ => Finset.sum_eq_zero fun F_B _ => ?_; split_ifs
      · have h0 : (∏ κ : Fin ν, plantTable hist s_br E_A E_B κ
            (part4d_encodeSel R_blk ν b M_B_max vec_τ h_B) (F_A κ) (F_B κ)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ κ0) (by
            dsimp only [plantTable, part4d_plantTable]; rw [part4d_decodeSel_encodeSel]; dsimp only; rw [dif_neg (fun h => hne h.1.symm)])
        rw [h0, zero_mul, zero_mul]
      · rfl
    · rfl
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Helper 4d-C: Fiber-factored `hPlant` identity for fixed valid `(vec_τ, idx)`. -/
private lemma part4d_fiber_plant {K : Type} [Field K] {ν R_blk b N_max N_gen M_B_max : ℕ}
    (hNmax : 1 ≤ N_max) (ξ : Fin ν → K)
    (M_κ : (Fin ν → Fin (b + 1)) → Fin ν → ℕ)
    (hM_le_max : ∀ τ : Fin ν → Fin (b + 1), (∑ κ, (τ κ).1) ≤ b * N_gen → ∀ κ, M_κ τ κ ≤ M_B_max)
    (c_J : ∀ τ : Fin ν → Fin (b + 1), (∀ κ, Fin (Nat.choose b (τ κ).1)) → K)
    (L_plant : ∀ (τ : Fin ν → Fin (b + 1)), (∑ κ : Fin ν, (τ κ).1) ≤ b * N_gen →
      ∀ (d : ℕ), 1 ≤ d → ∀ κ : Fin ν, Fin N_max →
        ∀ h : Fin d → ∀ κ' : Fin ν, Fin (M_κ τ κ' + 1),
          (∀ r : Fin d, StrictPart (h r κ).1) →
          (∀ r : Fin d, StrictPart (h r κ).1) →
          (Fin d → Fin (Nat.choose b (τ κ).1)) → K)
    (hL_plant : ∀ (τ : Fin ν → Fin (b + 1)) (hτ : (∑ κ, (τ κ).1) ≤ b * N_gen) (d : ℕ) (hd : 1 ≤ d)
        (idx : ∀ κ, Fin d → Fin (Nat.choose b (τ κ).1)),
        (∏ r : Fin d, c_J τ (fun κ => idx κ r)) =
          ∑ s : Fin N_max, ∑ h : Fin d → ∀ κ, Fin (M_κ τ κ + 1),
            ∑ w₀ : ∀ κ, ∀ r : Fin d, StrictPart (h r κ).1,
              ∑ w₁ : ∀ κ, ∀ r : Fin d, StrictPart (h r κ).1,
                (∏ κ, L_plant τ hτ d hd κ s h (fun r => w₀ κ r) (fun r => w₁ κ r) (idx κ)) *
                (∏ r : Fin d,
                  pfaffianList (cauchyPairEntry ξ) (cauchyVerts (m := fun κ => (h r κ).1) (fun κ => w₀ κ r)) *
                  pfaffianList (cauchyPairEntry ξ) (cauchyVerts (m := fun κ => (h r κ).1) (fun κ => w₁ κ r))))
    (vec_τ : Fin R_blk → Fin ν → Fin (b + 1))
    (hτ_ok : ∀ r : Fin R_blk, (∑ κ : Fin ν, (vec_τ r κ).1) ≤ b * N_gen)
    (idx : ∀ r κ, Fin (Nat.choose b (vec_τ r κ).1)) :
    let BType := Fin ν → Fin (b + 1)
    (∑ h_B : Fin R_blk → Fin ν → Fin (M_B_max + 1),
      if hhB : ∀ r κ, (h_B r κ).1 ≤ M_κ (vec_τ r) κ then
        ∑ s_br : BType → Fin N_max,
          if ∀ τ : BType, (part4d_histOf vec_τ τ).1 = 0 → (s_br τ).1 = 0 then
            part4d_hB_core ξ M_κ L_plant vec_τ hτ_ok h_B hhB s_br idx
          else 0
      else 0) =
    ∏ r : Fin R_blk, c_J (vec_τ r) (idx r) := by
  intro BType
  dsimp only [part4d_hB_core]
  let eFib := part4d_eFib vec_τ
  let hτ_of : ∀ (τ : BType), 1 ≤ (part4d_histOf vec_τ τ).1 → (∑ κ', (τ κ').1) ≤ b * N_gen :=
    fun τ hpos => by rw [← part4d_fiberOf_mem vec_τ τ ⟨0, hpos⟩]; exact hτ_ok _
  let idxFib (τ : BType) (κ : Fin ν) (i : Fin (part4d_histOf vec_τ τ).1) : Fin (Nat.choose b (τ κ).1) :=
    ⟨(idx (part4d_fiberOf vec_τ τ i) κ).1,
      Nat.lt_of_lt_of_eq (idx (part4d_fiberOf vec_τ τ i) κ).2
        (congrArg (fun x => Nat.choose b (x κ).1) (part4d_fiberOf_mem vec_τ τ i))⟩
  -- Rewrite RHS via `eFib` and `hL_plant`!
  have hrhs_fib : (∏ r : Fin R_blk, c_J (vec_τ r) (idx r)) =
      ∏ τ : BType,
        if hpos : 1 ≤ (part4d_histOf vec_τ τ).1 then
          ∑ s : Fin N_max, ∑ h : Fin (part4d_histOf vec_τ τ).1 → ∀ κ, Fin (M_κ τ κ + 1),
            ∑ w₀ : ∀ κ, ∀ i : Fin (part4d_histOf vec_τ τ).1, StrictPart (h i κ).1,
              ∑ w₁ : ∀ κ, ∀ i : Fin (part4d_histOf vec_τ τ).1, StrictPart (h i κ).1,
                (∏ κ, L_plant τ (hτ_of τ hpos) (part4d_histOf vec_τ τ).1 hpos κ s h
                  (fun i => w₀ κ i) (fun i => w₁ κ i) (idxFib τ κ)) *
                (∏ i : Fin (part4d_histOf vec_τ τ).1,
                  pfaffianList (cauchyPairEntry ξ) (cauchyVerts (m := fun κ => (h i κ).1) (fun κ => w₀ κ i)) *
                  pfaffianList (cauchyPairEntry ξ) (cauchyVerts (m := fun κ => (h i κ).1) (fun κ => w₁ κ i)))
        else 1 := by
    rw [← Equiv.prod_comp eFib, Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun τ _ => ?_
    by_cases hpos : 1 ≤ (part4d_histOf vec_τ τ).1
    · rw [dif_pos hpos]
      have hcJ_eq : (∏ i : Fin (part4d_histOf vec_τ τ).1, c_J (vec_τ (eFib ⟨τ, i⟩)) (idx (eFib ⟨τ, i⟩))) =
          ∏ i : Fin (part4d_histOf vec_τ τ).1, c_J τ (fun κ => idxFib τ κ i) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        have hcast : ∀ (τ₁ τ₂ : BType) (h : τ₁ = τ₂) (x : ∀ κ, Fin (Nat.choose b (τ₁ κ).1)),
            c_J τ₁ x = c_J τ₂ (fun κ => ⟨(x κ).1, Nat.lt_of_lt_of_eq (x κ).2 (congrArg (fun t => Nat.choose b (t κ).1) h)⟩) := by
          rintro τ₁ _ rfl x; rfl
        exact hcast (vec_τ (part4d_fiberOf vec_τ τ i)) τ (part4d_fiberOf_mem vec_τ τ i) (idx (part4d_fiberOf vec_τ τ i))
      rw [hcJ_eq, hL_plant τ (hτ_of τ hpos) (part4d_histOf vec_τ τ).1 hpos (idxFib τ)]
    · rw [dif_neg hpos]
      have hempty : (Finset.univ : Finset (Fin (part4d_histOf vec_τ τ).1)) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro i; have hi := i.2; omega
      rw [hempty, Finset.prod_empty]
  rw [hrhs_fib]
  -- Expand RHS `∏ τ, if hpos then ∑ s, ... else 1` to `∑ s_br`!
  let HFib := ∀ τ : BType, Fin (part4d_histOf vec_τ τ).1 → ∀ κ : Fin ν, Fin (M_κ τ κ + 1)
  have h0_s : (1 : K) = ∑ s : Fin N_max, if s.1 = 0 then (1 : K) else 0 := by
    rw [Finset.sum_eq_single ⟨0, hNmax⟩]
    · simp
    · intro s _ hne; rw [if_neg (fun h0 => hne (Fin.ext h0))]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hRHS_expand :
      (∏ τ : BType,
        if hpos : 1 ≤ (part4d_histOf vec_τ τ).1 then
          ∑ s : Fin N_max, ∑ h : Fin (part4d_histOf vec_τ τ).1 → ∀ κ, Fin (M_κ τ κ + 1),
            ∑ w₀ : ∀ κ, ∀ i : Fin (part4d_histOf vec_τ τ).1, StrictPart (h i κ).1,
              ∑ w₁ : ∀ κ, ∀ i : Fin (part4d_histOf vec_τ τ).1, StrictPart (h i κ).1,
                (∏ κ, L_plant τ (hτ_of τ hpos) (part4d_histOf vec_τ τ).1 hpos κ s h
                  (fun i => w₀ κ i) (fun i => w₁ κ i) (idxFib τ κ)) *
                (∏ i : Fin (part4d_histOf vec_τ τ).1,
                  pfaffianList (cauchyPairEntry ξ) (cauchyVerts (m := fun κ => (h i κ).1) (fun κ => w₀ κ i)) *
                  pfaffianList (cauchyPairEntry ξ) (cauchyVerts (m := fun κ => (h i κ).1) (fun κ => w₁ κ i)))
        else 1) =
      ∑ s_br : BType → Fin N_max,
        if ∀ τ : BType, (part4d_histOf vec_τ τ).1 = 0 → (s_br τ).1 = 0 then
          ∑ h_all : HFib, ∑ w₀ : ∀ τ κ i, StrictPart (h_all τ i κ).1,
            ∑ w₁ : ∀ τ κ i, StrictPart (h_all τ i κ).1,
              ∏ τ : BType,
                if hpos : 1 ≤ (part4d_histOf vec_τ τ).1 then
                  (∏ κ, L_plant τ (hτ_of τ hpos) (part4d_histOf vec_τ τ).1 hpos κ (s_br τ) (h_all τ)
                    (fun i => w₀ τ κ i) (fun i => w₁ τ κ i) (idxFib τ κ)) *
                  (∏ i : Fin (part4d_histOf vec_τ τ).1,
                    pfaffianList (cauchyPairEntry ξ) (cauchyVerts (m := fun κ => (h_all τ i κ).1) (fun κ => w₀ τ κ i)) *
                    pfaffianList (cauchyPairEntry ξ) (cauchyVerts (m := fun κ => (h_all τ i κ).1) (fun κ => w₁ τ κ i)))
                else 1
        else 0 := by
    have hrw_s : ∀ τ : BType,
        (if hpos : 1 ≤ (part4d_histOf vec_τ τ).1 then
          ∑ s : Fin N_max, ∑ h : Fin (part4d_histOf vec_τ τ).1 → ∀ κ, Fin (M_κ τ κ + 1),
            ∑ w₀ : ∀ κ, ∀ i : Fin (part4d_histOf vec_τ τ).1, StrictPart (h i κ).1,
              ∑ w₁ : ∀ κ, ∀ i : Fin (part4d_histOf vec_τ τ).1, StrictPart (h i κ).1,
                (∏ κ, L_plant τ (hτ_of τ hpos) (part4d_histOf vec_τ τ).1 hpos κ s h
                  (fun i => w₀ κ i) (fun i => w₁ κ i) (idxFib τ κ)) *
                (∏ i : Fin (part4d_histOf vec_τ τ).1,
                  pfaffianList (cauchyPairEntry ξ) (cauchyVerts (m := fun κ => (h i κ).1) (fun κ => w₀ κ i)) *
                  pfaffianList (cauchyPairEntry ξ) (cauchyVerts (m := fun κ => (h i κ).1) (fun κ => w₁ κ i)))
         else (1 : K)) =
        ∑ s : Fin N_max,
          if hpos : 1 ≤ (part4d_histOf vec_τ τ).1 then
            ∑ h : Fin (part4d_histOf vec_τ τ).1 → ∀ κ, Fin (M_κ τ κ + 1),
              ∑ w₀ : ∀ κ, ∀ i : Fin (part4d_histOf vec_τ τ).1, StrictPart (h i κ).1,
                ∑ w₁ : ∀ κ, ∀ i : Fin (part4d_histOf vec_τ τ).1, StrictPart (h i κ).1,
                  (∏ κ, L_plant τ (hτ_of τ hpos) (part4d_histOf vec_τ τ).1 hpos κ s h
                    (fun i => w₀ κ i) (fun i => w₁ κ i) (idxFib τ κ)) *
                  (∏ i : Fin (part4d_histOf vec_τ τ).1,
                    pfaffianList (cauchyPairEntry ξ) (cauchyVerts (m := fun κ => (h i κ).1) (fun κ => w₀ κ i)) *
                    pfaffianList (cauchyPairEntry ξ) (cauchyVerts (m := fun κ => (h i κ).1) (fun κ => w₁ κ i)))
          else if s.1 = 0 then (1 : K) else 0 := fun τ => by
      by_cases hpos : 1 ≤ (part4d_histOf vec_τ τ).1
      · simp only [dif_pos hpos]
      · simp only [dif_neg hpos]; exact h0_s
    rw [Finset.prod_congr rfl (fun τ _ => hrw_s τ), Fintype.prod_sum]
    refine Finset.sum_congr rfl fun s_br _ => ?_
    by_cases hsbr : ∀ τ : BType, (part4d_histOf vec_τ τ).1 = 0 → (s_br τ).1 = 0
    · rw [if_pos hsbr]
      have hrw_h : ∀ τ : BType,
          (if hpos : 1 ≤ (part4d_histOf vec_τ τ).1 then
            ∑ h : Fin (part4d_histOf vec_τ τ).1 → ∀ κ, Fin (M_κ τ κ + 1),
              ∑ w₀ : ∀ κ, ∀ i : Fin (part4d_histOf vec_τ τ).1, StrictPart (h i κ).1,
                ∑ w₁ : ∀ κ, ∀ i : Fin (part4d_histOf vec_τ τ).1, StrictPart (h i κ).1,
                  (∏ κ, L_plant τ (hτ_of τ hpos) (part4d_histOf vec_τ τ).1 hpos κ (s_br τ) h
                    (fun i => w₀ κ i) (fun i => w₁ κ i) (idxFib τ κ)) *
                  (∏ i : Fin (part4d_histOf vec_τ τ).1,
                    pfaffianList (cauchyPairEntry ξ) (cauchyVerts (m := fun κ => (h i κ).1) (fun κ => w₀ κ i)) *
                    pfaffianList (cauchyPairEntry ξ) (cauchyVerts (m := fun κ => (h i κ).1) (fun κ => w₁ κ i)))
           else if (s_br τ).1 = 0 then (1 : K) else 0) =
          ∑ h : Fin (part4d_histOf vec_τ τ).1 → ∀ κ, Fin (M_κ τ κ + 1),
            ∑ w₀ : ∀ κ, ∀ i : Fin (part4d_histOf vec_τ τ).1, StrictPart (h i κ).1,
              ∑ w₁ : ∀ κ, ∀ i : Fin (part4d_histOf vec_τ τ).1, StrictPart (h i κ).1,
                if hpos : 1 ≤ (part4d_histOf vec_τ τ).1 then
                  (∏ κ, L_plant τ (hτ_of τ hpos) (part4d_histOf vec_τ τ).1 hpos κ (s_br τ) h
                    (fun i => w₀ κ i) (fun i => w₁ κ i) (idxFib τ κ)) *
                  (∏ i : Fin (part4d_histOf vec_τ τ).1,
                    pfaffianList (cauchyPairEntry ξ) (cauchyVerts (m := fun κ => (h i κ).1) (fun κ => w₀ κ i)) *
                    pfaffianList (cauchyPairEntry ξ) (cauchyVerts (m := fun κ => (h i κ).1) (fun κ => w₁ κ i)))
                else 1 := fun τ => by
        by_cases hpos : 1 ≤ (part4d_histOf vec_τ τ).1
        · simp only [dif_pos hpos]
        · simp only [dif_neg hpos, if_pos (hsbr τ (by omega))]
          have : Unique (Fin (part4d_histOf vec_τ τ).1 → ∀ κ, Fin (M_κ τ κ + 1)) :=
            ⟨⟨fun i => (by have hi := i.2; omega : False).elim⟩, fun f => funext fun i => (by have hi := i.2; omega : False).elim⟩
          have : ∀ h : Fin (part4d_histOf vec_τ τ).1 → ∀ κ, Fin (M_κ τ κ + 1),
              Unique (∀ κ, ∀ i : Fin (part4d_histOf vec_τ τ).1, StrictPart (h i κ).1) := fun _ =>
            ⟨⟨fun _ i => (by have hi := i.2; omega : False).elim⟩, fun f => funext fun _ => funext fun i => (by have hi := i.2; omega : False).elim⟩
          simp
      rw [Finset.prod_congr rfl (fun τ _ => hrw_h τ), Fintype.prod_sum]
      refine Finset.sum_congr rfl fun h_all _ => ?_
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun w₀ _ => ?_
      exact Fintype.prod_sum _
    · rw [if_neg hsbr]
      push Not at hsbr; obtain ⟨τ0, hτ0, hs0⟩ := hsbr
      exact Finset.prod_eq_zero (Finset.mem_univ τ0) (by rw [dif_neg (by omega), if_neg hs0])
  rw [hRHS_expand]
  -- Swap `h_B` and `s_br` on LHS, then biject valid `h_B ↔ HFib` and `w ↔ w'`!
  let mkHB (h_all : HFib) : Fin R_blk → Fin ν → Fin (M_B_max + 1) := fun r κ =>
    let p := eFib.symm r
    ⟨(h_all p.1 p.2 κ).1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ (h_all p.1 p.2 κ).2)
      (hM_le_max p.1 (hτ_ok r) κ))⟩
  have hmkHB_inj : Function.Injective mkHB := fun h₁ h₂ heq => by
    funext τ i κ; apply Fin.ext
    have hr := congrArg Fin.val (congrFun (congrFun heq (part4d_fiberOf vec_τ τ i)) κ)
    dsimp only [mkHB] at hr
    have hinv : eFib.symm (part4d_fiberOf vec_τ τ i) = ⟨τ, i⟩ := eFib.left_inv ⟨τ, i⟩
    have hcast : ∀ (p₁ p₂ : Σ τ : BType, Fin (part4d_histOf vec_τ τ).1) (hp : p₁ = p₂) (f : HFib),
        (f p₁.1 p₁.2 κ).1 = (f p₂.1 p₂.2 κ).1 := by rintro p₁ _ rfl _; rfl
    rw [hcast _ _ hinv h₁, hcast _ _ hinv h₂] at hr; exact hr
  have hmkHB_ok : ∀ h_all : HFib, ∀ r κ, (mkHB h_all r κ).1 ≤ M_κ (vec_τ r) κ := fun h_all r κ =>
    Nat.le_of_lt_succ (h_all (eFib.symm r).1 (eFib.symm r).2 κ).2
  have hmkHB_img : ∀ h_B : Fin R_blk → Fin ν → Fin (M_B_max + 1),
      (∀ r κ, (h_B r κ).1 ≤ M_κ (vec_τ r) κ) → ∃ h_all : HFib, mkHB h_all = h_B := by
    intro h_B hhB
    refine ⟨fun τ i κ => ⟨(h_B (part4d_fiberOf vec_τ τ i) κ).1, Nat.lt_succ_of_le
      (le_of_le_of_eq (hhB (part4d_fiberOf vec_τ τ i) κ)
        (congrArg (fun x => M_κ x κ) (part4d_fiberOf_mem vec_τ τ i)))⟩, ?_⟩
    funext r κ; apply Fin.ext; dsimp only [mkHB]
    exact congrArg (fun x => (h_B x κ).1) (eFib.right_inv r)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image mkHB))]
  · rw [Finset.sum_image (fun _ _ _ _ h => hmkHB_inj h)]
    trans ∑ h_all : HFib, ∑ s_br : BType → Fin N_max,
      if ∀ τ : BType, (part4d_histOf vec_τ τ).1 = 0 → (s_br τ).1 = 0 then
        ∑ w₀ : ∀ τ κ i, StrictPart (h_all τ i κ).1, ∑ w₁ : ∀ τ κ i, StrictPart (h_all τ i κ).1,
          ∏ τ : BType,
            if hpos : 1 ≤ (part4d_histOf vec_τ τ).1 then
              (∏ κ, L_plant τ (hτ_of τ hpos) (part4d_histOf vec_τ τ).1 hpos κ (s_br τ) (h_all τ)
                (fun i => w₀ τ κ i) (fun i => w₁ τ κ i) (idxFib τ κ)) *
              (∏ i : Fin (part4d_histOf vec_τ τ).1,
                pfaffianList (cauchyPairEntry ξ) (cauchyVerts (m := fun κ => (h_all τ i κ).1) (fun κ => w₀ τ κ i)) *
                pfaffianList (cauchyPairEntry ξ) (cauchyVerts (m := fun κ => (h_all τ i κ).1) (fun κ => w₁ τ κ i)))
            else 1
      else 0
    · refine Finset.sum_congr rfl fun h_all _ => ?_
      rw [dif_pos (hmkHB_ok h_all)]
      refine Finset.sum_congr rfl fun s_br _ => ?_
      by_cases hsbr : ∀ τ : BType, (part4d_histOf vec_τ τ).1 = 0 → (s_br τ).1 = 0
      · rw [if_pos hsbr, if_pos hsbr]
        have hval_eq : ∀ τ i κ, (mkHB h_all (part4d_fiberOf vec_τ τ i) κ).1 = (h_all τ i κ).1 := fun τ i κ => by
          dsimp only [mkHB]
          have hinv : eFib.symm (part4d_fiberOf vec_τ τ i) = ⟨τ, i⟩ := eFib.left_inv ⟨τ, i⟩
          have hcast : ∀ (p₁ p₂ : Σ τ : BType, Fin (part4d_histOf vec_τ τ).1) (hp : p₁ = p₂),
              (h_all p₁.1 p₁.2 κ).1 = (h_all p₂.1 p₂.2 κ).1 := by rintro p₁ _ rfl; rfl
          exact hcast _ _ hinv
        let eW : (∀ κ r, StrictPart (mkHB h_all r κ).1) ≃ (∀ τ κ i, StrictPart (h_all τ i κ).1) :=
          { toFun := fun w τ κ i => ⟨(w κ (part4d_fiberOf vec_τ τ i)).1, (w κ (part4d_fiberOf vec_τ τ i)).2.trans (hval_eq τ i κ)⟩
            invFun := fun w' κ r => ⟨(w' (eFib.symm r).1 κ (eFib.symm r).2).1, (w' (eFib.symm r).1 κ (eFib.symm r).2).2⟩
            left_inv := fun w => funext fun κ => funext fun r => Subtype.ext (congrArg (fun x => (w κ x).1) (eFib.right_inv r))
            right_inv := fun w' => funext fun τ => funext fun κ => funext fun i => Subtype.ext (by
              dsimp only
              have hinv : eFib.symm (part4d_fiberOf vec_τ τ i) = ⟨τ, i⟩ := eFib.left_inv ⟨τ, i⟩
              have hcast : ∀ (p₁ p₂ : Σ τ : BType, Fin (part4d_histOf vec_τ τ).1) (hp : p₁ = p₂),
                  (w' p₁.1 κ p₁.2).1 = (w' p₂.1 κ p₂.2).1 := by rintro p₁ _ rfl; rfl
              exact hcast _ _ hinv) }
        rw [← Equiv.sum_comp eW.symm]
        refine Finset.sum_congr rfl fun w₀ _ => ?_
        rw [← Equiv.sum_comp eW.symm]
        refine Finset.sum_congr rfl fun w₁ _ => ?_
        rw [Finset.prod_comm, ← Equiv.prod_comp eFib, Fintype.prod_sigma, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun τ _ => ?_
        by_cases hpos : 1 ≤ (part4d_histOf vec_τ τ).1
        · rw [dif_pos hpos]
          simp only [dif_pos hpos]
          have hfib_eq : (fun i κ' => (⟨(mkHB h_all (part4d_fiberOf vec_τ τ i) κ').1,
              Nat.lt_succ_of_le (le_of_le_of_eq (hmkHB_ok h_all (part4d_fiberOf vec_τ τ i) κ')
                (congrArg (fun x => M_κ x κ') (part4d_fiberOf_mem vec_τ τ i)))⟩ : Fin (M_κ τ κ' + 1))) = h_all τ :=
            funext fun i => funext fun κ' => Fin.ext (hval_eq τ i κ')
          have hgen_eq : ∀ (h₁ h₂ : Fin (part4d_histOf vec_τ τ).1 → ∀ κ', Fin (M_κ τ κ' + 1)) (hh : h₁ = h₂)
              (a₀ : ∀ κ i, StrictPart (h₁ i κ).1) (a₁ : ∀ κ i, StrictPart (h₁ i κ).1)
              (b₀ : ∀ κ i, StrictPart (h₂ i κ).1) (b₁ : ∀ κ i, StrictPart (h₂ i κ).1),
              (∀ κ i, (a₀ κ i).1 = (b₀ κ i).1) → (∀ κ i, (a₁ κ i).1 = (b₁ κ i).1) →
              (∏ κ, L_plant τ (hτ_of τ hpos) (part4d_histOf vec_τ τ).1 hpos κ (s_br τ) h₁ (a₀ κ) (a₁ κ) (idxFib τ κ)) *
              (∏ i : Fin (part4d_histOf vec_τ τ).1,
                pfaffianList (cauchyPairEntry ξ) (cauchyVerts (m := fun κ => (h₁ i κ).1) (fun κ => a₀ κ i)) *
                pfaffianList (cauchyPairEntry ξ) (cauchyVerts (m := fun κ => (h₁ i κ).1) (fun κ => a₁ κ i))) =
              (∏ κ, L_plant τ (hτ_of τ hpos) (part4d_histOf vec_τ τ).1 hpos κ (s_br τ) h₂ (b₀ κ) (b₁ κ) (idxFib τ κ)) *
              (∏ i : Fin (part4d_histOf vec_τ τ).1,
                pfaffianList (cauchyPairEntry ξ) (cauchyVerts (m := fun κ => (h₂ i κ).1) (fun κ => b₀ κ i)) *
                pfaffianList (cauchyPairEntry ξ) (cauchyVerts (m := fun κ => (h₂ i κ).1) (fun κ => b₁ κ i))) := by
            rintro h₁ _ rfl a₀ a₁ b₀ b₁ h0 h1
            have ha0 : a₀ = b₀ := funext fun κ => funext fun i => Subtype.ext (h0 κ i)
            have ha1 : a₁ = b₁ := funext fun κ => funext fun i => Subtype.ext (h1 κ i)
            rw [ha0, ha1]
          refine hgen_eq _ _ hfib_eq _ _ _ _ (fun κ i => ?_) (fun κ i => ?_)
          · dsimp only [eW]
            have hinv : eFib.symm (part4d_fiberOf vec_τ τ i) = ⟨τ, i⟩ := eFib.left_inv ⟨τ, i⟩
            have hcast : ∀ (p₁ p₂ : Σ τ : BType, Fin (part4d_histOf vec_τ τ).1) (hp : p₁ = p₂),
                (w₀ p₁.1 κ p₁.2).1 = (w₀ p₂.1 κ p₂.2).1 := by rintro p₁ _ rfl; rfl
            exact hcast _ _ hinv
          · dsimp only [eW]
            have hinv : eFib.symm (part4d_fiberOf vec_τ τ i) = ⟨τ, i⟩ := eFib.left_inv ⟨τ, i⟩
            have hcast : ∀ (p₁ p₂ : Σ τ : BType, Fin (part4d_histOf vec_τ τ).1) (hp : p₁ = p₂),
                (w₁ p₁.1 κ p₁.2).1 = (w₁ p₂.1 κ p₂.2).1 := by rintro p₁ _ rfl; rfl
            exact hcast _ _ hinv
        · have hempty : (Finset.univ : Finset (Fin (part4d_histOf vec_τ τ).1)) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro i; have hi := i.2; omega
          rw [dif_neg hpos]; simp only [dif_neg hpos, Finset.prod_const_one, one_mul, hempty, Finset.prod_empty]
      · rw [if_neg hsbr, if_neg hsbr]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s_br _ => ?_
      by_cases hsbr : ∀ τ : BType, (part4d_histOf vec_τ τ).1 = 0 → (s_br τ).1 = 0
      · rw [if_pos hsbr]; refine Finset.sum_congr rfl fun _ _ => if_pos hsbr
      · rw [if_neg hsbr]; exact Finset.sum_eq_zero fun _ _ => if_neg hsbr
  · intro h_B _ hnot
    by_cases hhB : ∀ r κ, (h_B r κ).1 ≤ M_κ (vec_τ r) κ
    · obtain ⟨h_all, hh⟩ := hmkHB_img h_B hhB
      exact (hnot (Finset.mem_image.mpr ⟨h_all, Finset.mem_univ _, hh⟩)).elim
    · rw [dif_neg hhB]

/-- Step 4d-2: Single-chunk planting identity (`M_ch = 1`). -/
private lemma part4d_single_chunk
    {K : Type} [Field K] [Fintype K]
    (s_cell M_gen : ℕ) (hν : 1 < s_cell * M_gen)
    (z_P : Fin s_cell → K) (ξ_P : Fin (s_cell * M_gen) → K) (ξ : Fin (s_cell * M_gen) → K)
    (hpf_nz : ∀ T : Finset (Fin (s_cell * M_gen)), T.card % 2 = 0 →
      pfaffianList (cauchyPairEntry ξ_P) ((T.sort (· ≤ ·)).map fun κ => (κ, 0)) ≠ 0)
    (b N_max : ℕ) (hb : 1 ≤ b) (hNmax : 1 ≤ N_max)
    (hBinom : ∀ (τ : Fin (s_cell * M_gen) → Fin (b + 1)) (N_gen : ℕ),
      (∑ κ : Fin (s_cell * M_gen), (τ κ).1) ≤ b * N_gen →
      let ν := s_cell * M_gen
      let u : Fin ν → ℝ := fun κ =>
        (1 : ℝ) / (ν : ℝ) +
          min 1 (2 * max (((τ κ).1 : ℝ) / (b : ℝ)) (1 / (ν : ℝ)) +
            (((τ κ).1 : ℝ) / (b : ℝ)) * (Real.log (ν : ℝ) / Real.log 2))
      (∀ κ : Fin ν, 1 / (ν : ℝ) ≤ u κ ∧ u κ ≤ 2) ∧
      (∀ κ : Fin ν, (Nat.choose b (τ κ).1 : ℝ) ≤ (2 : ℝ) ^ ((b : ℝ) * u κ)) ∧
      (∑ κ : Fin ν, u κ) ≤ 3 + (2 + Real.log (ν : ℝ) / Real.log 2) * (N_gen : ℝ))
    (hPlant : ∀ (τ : Fin (s_cell * M_gen) → Fin (b + 1)) (u : Fin (s_cell * M_gen) → ℝ),
      (∀ κ, 1 / ((s_cell * M_gen : ℕ) : ℝ) ≤ u κ ∧ u κ ≤ 2) →
      (∀ κ, (Nat.choose b (τ κ).1 : ℝ) ≤ (2 : ℝ) ^ ((b : ℝ) * u κ)) →
      ∀ (c_J : (∀ κ, Fin (Nat.choose b (τ κ).1)) → K) (d : ℕ), 1 ≤ d →
        let M_κ : Fin (s_cell * M_gen) → ℕ := fun κ =>
          Nat.floor (2 * ((b : ℝ) * (2 * Real.log 2 * u κ) / lambdaConst) ^ 2)
        ∃ L : ∀ κ : Fin (s_cell * M_gen), Fin N_max →
            ∀ h : Fin d → ∀ κ', Fin (M_κ κ' + 1),
              (∀ r : Fin d, StrictPart (h r κ).1) →
              (∀ r : Fin d, StrictPart (h r κ).1) →
              (Fin d → Fin (Nat.choose b (τ κ).1)) → K,
          ∀ idx : ∀ κ, Fin d → Fin (Nat.choose b (τ κ).1),
            (∏ r : Fin d, c_J (fun κ => idx κ r)) =
              ∑ s : Fin N_max,
                ∑ h : Fin d → ∀ κ, Fin (M_κ κ + 1),
                  ∑ w₀ : ∀ κ, ∀ r : Fin d, StrictPart (h r κ).1,
                    ∑ w₁ : ∀ κ, ∀ r : Fin d, StrictPart (h r κ).1,
                      (∏ κ, L κ s h (fun r => w₀ κ r) (fun r => w₁ κ r) (idx κ)) *
                      (∏ r : Fin d,
                        pfaffianList (cauchyPairEntry ξ)
                          (cauchyVerts (m := fun κ => (h r κ).1) (fun κ => w₀ κ r)) *
                        pfaffianList (cauchyPairEntry ξ)
                          (cauchyVerts (m := fun κ => (h r κ).1) (fun κ => w₁ κ r))))
    (R_blk : ℕ) (h_sp : Fin s_cell → ℕ)
    (L : (∀ i : Fin s_cell, StrictPart (h_sp i)) → K)
    (α : Finset (Fin (s_cell * M_gen)) → K)
    (hα_supp : ∀ T : Finset (Fin (s_cell * M_gen)), α T ≠ 0 →
      T.card ≤ (∑ i : Fin s_cell, Nat.sqrt (h_sp i)) ∧ T.card % 2 = 0)
    (hα_eval : ∀ I : ∀ i : Fin s_cell, StrictPart (h_sp i),
      L I = ∑ T : Finset (Fin (s_cell * M_gen)), α T *
        pfaffianList (cauchyPairEntry (Fin.append z_P ξ_P))
          (((T.sort (· ≤ ·)).map fun κ => (Fin.natAdd s_cell κ, 0)) ++
            (List.finRange s_cell).flatMap fun i =>
              ((I i).1.sort (· ≤ ·)).map fun m => (Fin.castAdd (s_cell * M_gen) i, m))) :
    let ν := s_cell * M_gen
    let N_gen := ∑ i : Fin s_cell, Nat.sqrt (h_sp i)
    let M_B_max := Nat.floor (2 * ((b : ℝ) * (4 * Real.log 2) / lambdaConst) ^ 2)
    let BType := Fin ν → Fin (b + 1)
    let E_B_tot_cap :=
      Nat.ceil (2 * (R_blk : ℝ) *
        (2 * ((b : ℝ) * (2 * Real.log 2) / lambdaConst) ^ 2) *
        (2 * (3 + (2 + Real.log (ν : ℝ) / Real.log 2) * (N_gen : ℝ))))
    ∃ (plantTable :
        ∀ (hist : BType → Fin (R_blk + 1))
          (s_br : BType → Fin N_max)
          (E_A_ch : Fin ν → Fin (2 * R_blk * b + 1))
          (E_B_ch : Fin ν → Fin (2 * R_blk * M_B_max + 1))
          (κ : Fin ν),
          (Fin (part4d_selW R_blk ν b M_B_max) → Bool) →
          StrictPartPow (2 * (R_blk * b)) (E_A_ch κ).1 →
          StrictPartPow (2 * R_blk) (E_B_ch κ).1 → K),
      ∀ (I_ch : Fin (R_blk * b) → ∀ i : Fin s_cell, StrictPart (h_sp i)),
        (∏ sp : Fin (R_blk * b), L (I_ch sp)) =
          ∑ hist : BType → Fin (R_blk + 1),
            if (∑ τ : BType, (hist τ).1) = R_blk then
              ∑ s_br : BType → Fin N_max,
                ∑ E_A_ch : Fin ν → Fin (2 * R_blk * b + 1),
                  ∑ E_B_ch : Fin ν → Fin (2 * R_blk * M_B_max + 1),
                    if (∑ κ : Fin ν, (E_A_ch κ).1) ≤ 2 * R_blk * b * N_gen ∧
                       (∑ κ : Fin ν, (E_B_ch κ).1) ≤ E_B_tot_cap ∧
                       (∀ κ : Fin ν, (E_A_ch κ).1 % 2 = 0 ∧ (E_B_ch κ).1 % 2 = 0) then
                      ∑ sel : Fin (part4d_selW R_blk ν b M_B_max) → Bool,
                        ∑ F_A : ∀ κ : Fin ν, StrictPartPow (2 * (R_blk * b)) (E_A_ch κ).1,
                          ∑ F_B : ∀ κ : Fin ν, StrictPartPow (2 * R_blk) (E_B_ch κ).1,
                            if (∀ (κ : Fin ν) (r : Fin (R_blk * b)),
                                  (∑ x ∈ (F_A κ).1 ⟨2 * r.1, by omega⟩, (2 * x + 1)) % 2 =
                                  (∑ x ∈ (F_A κ).1 ⟨2 * r.1 + 1, by omega⟩, (2 * x + 1)) % 2) ∧
                               (∀ (κ : Fin ν) (r : Fin R_blk),
                                  (∑ x ∈ (F_B κ).1 ⟨2 * r.1, by omega⟩, (2 * x + 1)) % 2 =
                                  (∑ x ∈ (F_B κ).1 ⟨2 * r.1 + 1, by omega⟩, (2 * x + 1)) % 2) then
                              (∏ κ : Fin ν, plantTable hist s_br E_A_ch E_B_ch κ sel (F_A κ) (F_B κ)) *
                              (∏ sp : Fin (2 * (R_blk * b)),
                                pfaffianList (cauchyPairEntry (Fin.append z_P ξ_P))
                                  (cauchyVerts
                                    (m := Fin.append
                                      (fun i => if sp.1 % 2 = 0 then h_sp i else 0)
                                      (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)))
                                    (Fin.addCases
                                      (motive := fun x => StrictPart (Fin.append
                                        (fun i => if sp.1 % 2 = 0 then h_sp i else 0)
                                        (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)) x))
                                      (fun i =>
                                        if hpar : sp.1 % 2 = 0 then
                                          ⟨(I_ch ⟨sp.1 / 2, by omega⟩ i).1, by simp [hpar, (I_ch _ i).2]⟩
                                        else ⟨∅, by simp [hpar]⟩)
                                      (fun κ => ⟨(F_A κ).1 sp, by simp⟩)))) *
                              (∏ sp' : Fin (2 * R_blk),
                                pfaffianList (cauchyPairEntry ξ)
                                  (cauchyVerts
                                    (m := fun κ => ∑ x ∈ (F_B κ).1 sp', (2 * x + 1))
                                    (fun κ => ⟨(F_B κ).1 sp', rfl⟩)))
                            else 0
                    else 0
            else 0 := by
  intro ν N_gen M_B_max BType E_B_tot_cap
  obtain ⟨hα'_supp, htwin⟩ := part4d_twin_1species z_P ξ_P hpf_nz h_sp L α hα_supp hα_eval
  let α' : Finset (Fin ν) → K := fun T =>
    if T.card % 2 = 0 then
      α T / pfaffianList (cauchyPairEntry ξ_P) ((T.sort (· ≤ ·)).map fun κ => (κ, 0))
    else 0
  let uOf (τ : BType) (κ : Fin ν) : ℝ :=
    (1 : ℝ) / (ν : ℝ) +
      min 1 (2 * max (((τ κ).1 : ℝ) / (b : ℝ)) (1 / (ν : ℝ)) +
        (((τ κ).1 : ℝ) / (b : ℝ)) * (Real.log (ν : ℝ) / Real.log 2))
  let M_κ (τ : BType) (κ : Fin ν) : ℕ :=
    Nat.floor (2 * ((b : ℝ) * (2 * Real.log 2 * uOf τ κ) / lambdaConst) ^ 2)
  have hM_le_max : ∀ τ : BType, (∑ κ : Fin ν, (τ κ).1) ≤ b * N_gen → ∀ κ : Fin ν, M_κ τ κ ≤ M_B_max := by
    intro τ hτ κ
    have hu := (hBinom τ N_gen hτ).1 κ
    have hlog_pos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hlam_pos : 0 < lambdaConst := by unfold lambdaConst; positivity
    have hu0 : 0 ≤ uOf τ κ := le_trans (by positivity) hu.1
    have hmul : 2 * Real.log 2 * uOf τ κ ≤ 4 * Real.log 2 := by nlinarith [hu.2, hlog_pos]
    have hbase_nn : 0 ≤ (b : ℝ) * (2 * Real.log 2 * uOf τ κ) / lambdaConst := by positivity
    have hbase_le : (b : ℝ) * (2 * Real.log 2 * uOf τ κ) / lambdaConst ≤
        (b : ℝ) * (4 * Real.log 2) / lambdaConst := by gcongr
    exact Nat.floor_mono (by gcongr)
  have hEB_cap : ∀ (vec_τ : Fin R_blk → BType), (∀ r, (∑ κ, (vec_τ r κ).1) ≤ b * N_gen) →
      ∀ (h_B : Fin R_blk → Fin ν → Fin (M_B_max + 1)), (∀ r κ, (h_B r κ).1 ≤ M_κ (vec_τ r) κ) →
      (∑ κ : Fin ν, 2 * ∑ r : Fin R_blk, (h_B r κ).1) ≤ E_B_tot_cap := by
    intro vec_τ hτ_ok h_B hhB_le
    have hreal : ((∑ κ : Fin ν, 2 * ∑ r : Fin R_blk, (h_B r κ).1 : ℕ) : ℝ) ≤
        2 * (R_blk : ℝ) * (2 * ((b : ℝ) * (2 * Real.log 2) / lambdaConst) ^ 2) *
          (2 * (3 + (2 + Real.log (ν : ℝ) / Real.log 2) * (N_gen : ℝ))) := by
      rw [Nat.cast_sum]
      have hswap_sum : (∑ κ : Fin ν, ((2 * ∑ r : Fin R_blk, (h_B r κ).1 : ℕ) : ℝ)) =
          2 * ∑ r : Fin R_blk, ∑ κ : Fin ν, ((h_B r κ).1 : ℝ) := by
        simp_rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, ← Finset.mul_sum]
        congr 1; exact Finset.sum_comm
      rw [hswap_sum]
      have hper_r : ∀ r : Fin R_blk,
          (∑ κ : Fin ν, ((h_B r κ).1 : ℝ)) ≤
            (2 * ((b : ℝ) * (2 * Real.log 2) / lambdaConst) ^ 2) *
            (2 * (3 + (2 + Real.log (ν : ℝ) / Real.log 2) * (N_gen : ℝ))) := by
        intro r
        have hbin := hBinom (vec_τ r) N_gen (hτ_ok r)
        have hC_nn : 0 ≤ 2 * ((b : ℝ) * (2 * Real.log 2) / lambdaConst) ^ 2 := by positivity
        calc ∑ κ : Fin ν, ((h_B r κ).1 : ℝ)
            ≤ ∑ κ : Fin ν, (M_κ (vec_τ r) κ : ℝ) := Finset.sum_le_sum fun κ _ => Nat.cast_le.mpr (hhB_le r κ)
          _ ≤ ∑ κ : Fin ν, (2 * ((b : ℝ) * (2 * Real.log 2 * uOf (vec_τ r) κ) / lambdaConst) ^ 2) :=
              Finset.sum_le_sum fun κ _ => Nat.floor_le (by positivity)
          _ = (2 * ((b : ℝ) * (2 * Real.log 2) / lambdaConst) ^ 2) * ∑ κ : Fin ν, (uOf (vec_τ r) κ) ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun κ _ => by ring
          _ ≤ (2 * ((b : ℝ) * (2 * Real.log 2) / lambdaConst) ^ 2) * ∑ κ : Fin ν, (2 * uOf (vec_τ r) κ) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun κ _ => ?_) hC_nn
              have hu := hbin.1 κ; have hu0 : 0 ≤ uOf (vec_τ r) κ := le_trans (by positivity) hu.1
              nlinarith [hu.2]
          _ = (2 * ((b : ℝ) * (2 * Real.log 2) / lambdaConst) ^ 2) * (2 * ∑ κ : Fin ν, uOf (vec_τ r) κ) := by
              rw [← Finset.mul_sum]
          _ ≤ (2 * ((b : ℝ) * (2 * Real.log 2) / lambdaConst) ^ 2) *
                (2 * (3 + (2 + Real.log (ν : ℝ) / Real.log 2) * (N_gen : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbin.2.2 (by norm_num)) hC_nn
      calc 2 * ∑ r : Fin R_blk, ∑ κ : Fin ν, ((h_B r κ).1 : ℝ)
          ≤ 2 * ∑ _r : Fin R_blk, ((2 * ((b : ℝ) * (2 * Real.log 2) / lambdaConst) ^ 2) *
              (2 * (3 + (2 + Real.log (ν : ℝ) / Real.log 2) * (N_gen : ℝ)))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => hper_r r) (by norm_num)
        _ = 2 * (R_blk : ℝ) * (2 * ((b : ℝ) * (2 * Real.log 2) / lambdaConst) ^ 2) *
              (2 * (3 + (2 + Real.log (ν : ℝ) / Real.log 2) * (N_gen : ℝ))) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hceil : ((∑ κ : Fin ν, 2 * ∑ r : Fin R_blk, (h_B r κ).1 : ℕ) : ℝ) ≤ (E_B_tot_cap : ℝ) :=
      le_trans hreal (Nat.le_ceil _)
    exact_mod_cast hceil
  let c_J (τ : BType) (idx : ∀ κ : Fin ν, Fin (Nat.choose b (τ κ).1)) : K :=
    ∏ m : Fin b, α' (part4d_TofIdx τ idx m)
  let L_plant (τ : BType) (hτ : (∑ κ : Fin ν, (τ κ).1) ≤ b * N_gen) (d : ℕ) (hd : 1 ≤ d) :
      ∀ κ : Fin ν, Fin N_max → ∀ h : Fin d → ∀ κ' : Fin ν, Fin (M_κ τ κ' + 1),
        (∀ r : Fin d, StrictPart (h r κ).1) → (∀ r : Fin d, StrictPart (h r κ).1) →
        (Fin d → Fin (Nat.choose b (τ κ).1)) → K :=
    (hPlant τ (uOf τ) (hBinom τ N_gen hτ).1 (hBinom τ N_gen hτ).2.1 (c_J τ) d hd).choose
  have hL_plant : ∀ (τ : BType) (hτ : (∑ κ, (τ κ).1) ≤ b * N_gen) (d : ℕ) (hd : 1 ≤ d)
      (idx : ∀ κ, Fin d → Fin (Nat.choose b (τ κ).1)),
      (∏ r : Fin d, c_J τ (fun κ => idx κ r)) =
        ∑ s : Fin N_max, ∑ h : Fin d → ∀ κ, Fin (M_κ τ κ + 1),
          ∑ w₀ : ∀ κ, ∀ r : Fin d, StrictPart (h r κ).1,
            ∑ w₁ : ∀ κ, ∀ r : Fin d, StrictPart (h r κ).1,
              (∏ κ, L_plant τ hτ d hd κ s h (fun r => w₀ κ r) (fun r => w₁ κ r) (idx κ)) *
              (∏ r : Fin d,
                pfaffianList (cauchyPairEntry ξ) (cauchyVerts (m := fun κ => (h r κ).1) (fun κ => w₀ κ r)) *
                pfaffianList (cauchyPairEntry ξ) (cauchyVerts (m := fun κ => (h r κ).1) (fun κ => w₁ κ r))) :=
    fun τ hτ d hd => (hPlant τ (uOf τ) (hBinom τ N_gen hτ).1 (hBinom τ N_gen hτ).2.1 (c_J τ) d hd).choose_spec
  let plantTable := part4d_plantTable (R_blk := R_blk) (N_max := N_max) (N_gen := N_gen) (M_B_max := M_B_max) M_κ L_plant
  refine ⟨plantTable, fun I_ch => ?_⟩
  rw [part4d_lhs_expand hb z_P ξ_P h_sp L α' N_gen hα'_supp htwin I_ch]
  symm
  let κ0 : Fin ν := ⟨0, by omega⟩
  let innerTerm (hist : BType → Fin (R_blk + 1)) (s_br : BType → Fin N_max)
      (E_A_ch : Fin ν → Fin (2 * R_blk * b + 1)) (E_B_ch : Fin ν → Fin (2 * R_blk * M_B_max + 1))
      (sel : Fin (part4d_selW R_blk ν b M_B_max) → Bool) : K :=
    if (∑ τ : BType, (hist τ).1) = R_blk ∧
       (∑ κ : Fin ν, (E_A_ch κ).1) ≤ 2 * R_blk * b * N_gen ∧
       (∑ κ : Fin ν, (E_B_ch κ).1) ≤ E_B_tot_cap ∧
       (∀ κ : Fin ν, (E_A_ch κ).1 % 2 = 0 ∧ (E_B_ch κ).1 % 2 = 0) then
      ∑ F_A : ∀ κ : Fin ν, StrictPartPow (2 * (R_blk * b)) (E_A_ch κ).1,
        ∑ F_B : ∀ κ : Fin ν, StrictPartPow (2 * R_blk) (E_B_ch κ).1,
          if (∀ (κ : Fin ν) (r : Fin (R_blk * b)),
                (∑ x ∈ (F_A κ).1 ⟨2 * r.1, by omega⟩, (2 * x + 1)) % 2 =
                (∑ x ∈ (F_A κ).1 ⟨2 * r.1 + 1, by omega⟩, (2 * x + 1)) % 2) ∧
             (∀ (κ : Fin ν) (r : Fin R_blk),
                (∑ x ∈ (F_B κ).1 ⟨2 * r.1, by omega⟩, (2 * x + 1)) % 2 =
                (∑ x ∈ (F_B κ).1 ⟨2 * r.1 + 1, by omega⟩, (2 * x + 1)) % 2) then
            (∏ κ : Fin ν, plantTable hist s_br E_A_ch E_B_ch κ sel (F_A κ) (F_B κ)) *
            (∏ sp : Fin (2 * (R_blk * b)),
              pfaffianList (cauchyPairEntry (Fin.append z_P ξ_P))
                (cauchyVerts
                  (m := Fin.append (fun i => if sp.1 % 2 = 0 then h_sp i else 0)
                    (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)))
                  (Fin.addCases
                    (motive := fun x => StrictPart (Fin.append
                      (fun i => if sp.1 % 2 = 0 then h_sp i else 0)
                      (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)) x))
                    (fun i => if hpar : sp.1 % 2 = 0 then ⟨(I_ch ⟨sp.1 / 2, by omega⟩ i).1, by simp [hpar, (I_ch _ i).2]⟩
                      else ⟨∅, by simp [hpar]⟩)
                    (fun κ => ⟨(F_A κ).1 sp, by simp⟩)))) *
            (∏ sp' : Fin (2 * R_blk),
              pfaffianList (cauchyPairEntry ξ)
                (cauchyVerts (m := fun κ => ∑ x ∈ (F_B κ).1 sp', (2 * x + 1))
                  (fun κ => ⟨(F_B κ).1 sp', rfl⟩)))
          else 0
    else 0
  -- Reorder `sel` to outermost sum!
  have hreord :
      (∑ hist : BType → Fin (R_blk + 1),
        if (∑ τ : BType, (hist τ).1) = R_blk then
          ∑ s_br : BType → Fin N_max,
            ∑ E_A_ch : Fin ν → Fin (2 * R_blk * b + 1),
              ∑ E_B_ch : Fin ν → Fin (2 * R_blk * M_B_max + 1),
                if (∑ κ : Fin ν, (E_A_ch κ).1) ≤ 2 * R_blk * b * N_gen ∧
                   (∑ κ : Fin ν, (E_B_ch κ).1) ≤ E_B_tot_cap ∧
                   (∀ κ : Fin ν, (E_A_ch κ).1 % 2 = 0 ∧ (E_B_ch κ).1 % 2 = 0) then
                  ∑ sel : Fin (part4d_selW R_blk ν b M_B_max) → Bool,
                    ∑ F_A : ∀ κ : Fin ν, StrictPartPow (2 * (R_blk * b)) (E_A_ch κ).1,
                      ∑ F_B : ∀ κ : Fin ν, StrictPartPow (2 * R_blk) (E_B_ch κ).1,
                        if (∀ (κ : Fin ν) (r : Fin (R_blk * b)),
                              (∑ x ∈ (F_A κ).1 ⟨2 * r.1, by omega⟩, (2 * x + 1)) % 2 =
                              (∑ x ∈ (F_A κ).1 ⟨2 * r.1 + 1, by omega⟩, (2 * x + 1)) % 2) ∧
                           (∀ (κ : Fin ν) (r : Fin R_blk),
                              (∑ x ∈ (F_B κ).1 ⟨2 * r.1, by omega⟩, (2 * x + 1)) % 2 =
                              (∑ x ∈ (F_B κ).1 ⟨2 * r.1 + 1, by omega⟩, (2 * x + 1)) % 2) then
                          (∏ κ : Fin ν, plantTable hist s_br E_A_ch E_B_ch κ sel (F_A κ) (F_B κ)) *
                          (∏ sp : Fin (2 * (R_blk * b)),
                            pfaffianList (cauchyPairEntry (Fin.append z_P ξ_P))
                              (cauchyVerts
                                (m := Fin.append (fun i => if sp.1 % 2 = 0 then h_sp i else 0)
                                  (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)))
                                (Fin.addCases
                                  (motive := fun x => StrictPart (Fin.append
                                    (fun i => if sp.1 % 2 = 0 then h_sp i else 0)
                                    (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)) x))
                                  (fun i => if hpar : sp.1 % 2 = 0 then ⟨(I_ch ⟨sp.1 / 2, by omega⟩ i).1, by simp [hpar, (I_ch _ i).2]⟩
                                    else ⟨∅, by simp [hpar]⟩)
                                  (fun κ => ⟨(F_A κ).1 sp, by simp⟩)))) *
                          (∏ sp' : Fin (2 * R_blk),
                            pfaffianList (cauchyPairEntry ξ)
                              (cauchyVerts (m := fun κ => ∑ x ∈ (F_B κ).1 sp', (2 * x + 1))
                                (fun κ => ⟨(F_B κ).1 sp', rfl⟩)))
                        else 0
                else 0
        else 0) =
      ∑ sel : Fin (part4d_selW R_blk ν b M_B_max) → Bool,
        ∑ hist, ∑ s_br, ∑ E_A_ch, ∑ E_B_ch, innerTerm hist s_br E_A_ch E_B_ch sel := by
    have h1 :
        (∑ hist : BType → Fin (R_blk + 1),
          if (∑ τ : BType, (hist τ).1) = R_blk then
            ∑ s_br : BType → Fin N_max, ∑ E_A_ch : Fin ν → Fin (2 * R_blk * b + 1),
              ∑ E_B_ch : Fin ν → Fin (2 * R_blk * M_B_max + 1),
                if (∑ κ : Fin ν, (E_A_ch κ).1) ≤ 2 * R_blk * b * N_gen ∧
                   (∑ κ : Fin ν, (E_B_ch κ).1) ≤ E_B_tot_cap ∧
                   (∀ κ : Fin ν, (E_A_ch κ).1 % 2 = 0 ∧ (E_B_ch κ).1 % 2 = 0) then
                  ∑ sel : Fin (part4d_selW R_blk ν b M_B_max) → Bool,
                    ∑ F_A : ∀ κ : Fin ν, StrictPartPow (2 * (R_blk * b)) (E_A_ch κ).1,
                      ∑ F_B : ∀ κ : Fin ν, StrictPartPow (2 * R_blk) (E_B_ch κ).1,
                        if (∀ (κ : Fin ν) (r : Fin (R_blk * b)),
                              (∑ x ∈ (F_A κ).1 ⟨2 * r.1, by omega⟩, (2 * x + 1)) % 2 =
                              (∑ x ∈ (F_A κ).1 ⟨2 * r.1 + 1, by omega⟩, (2 * x + 1)) % 2) ∧
                           (∀ (κ : Fin ν) (r : Fin R_blk),
                              (∑ x ∈ (F_B κ).1 ⟨2 * r.1, by omega⟩, (2 * x + 1)) % 2 =
                              (∑ x ∈ (F_B κ).1 ⟨2 * r.1 + 1, by omega⟩, (2 * x + 1)) % 2) then
                          (∏ κ : Fin ν, plantTable hist s_br E_A_ch E_B_ch κ sel (F_A κ) (F_B κ)) *
                          (∏ sp : Fin (2 * (R_blk * b)),
                            pfaffianList (cauchyPairEntry (Fin.append z_P ξ_P))
                              (cauchyVerts
                                (m := Fin.append (fun i => if sp.1 % 2 = 0 then h_sp i else 0)
                                  (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)))
                                (Fin.addCases
                                  (motive := fun x => StrictPart (Fin.append
                                    (fun i => if sp.1 % 2 = 0 then h_sp i else 0)
                                    (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)) x))
                                  (fun i => if hpar : sp.1 % 2 = 0 then ⟨(I_ch ⟨sp.1 / 2, by omega⟩ i).1, by simp [hpar, (I_ch _ i).2]⟩
                                    else ⟨∅, by simp [hpar]⟩)
                                  (fun κ => ⟨(F_A κ).1 sp, by simp⟩)))) *
                          (∏ sp' : Fin (2 * R_blk),
                            pfaffianList (cauchyPairEntry ξ)
                              (cauchyVerts (m := fun κ => ∑ x ∈ (F_B κ).1 sp', (2 * x + 1))
                                (fun κ => ⟨(F_B κ).1 sp', rfl⟩)))
                        else 0
                else 0
          else 0) =
        ∑ hist, ∑ s_br, ∑ E_A_ch, ∑ E_B_ch, ∑ sel, innerTerm hist s_br E_A_ch E_B_ch sel := by
      refine Finset.sum_congr rfl fun hist _ => ?_
      by_cases hh : (∑ τ : BType, (hist τ).1) = R_blk
      · rw [if_pos hh]
        refine Finset.sum_congr rfl fun s_br _ => Finset.sum_congr rfl fun E_A _ =>
          Finset.sum_congr rfl fun E_B _ => ?_
        dsimp only [innerTerm]
        by_cases hc : (∑ κ : Fin ν, (E_A κ).1) ≤ 2 * R_blk * b * N_gen ∧
            (∑ κ : Fin ν, (E_B κ).1) ≤ E_B_tot_cap ∧
            (∀ κ : Fin ν, (E_A κ).1 % 2 = 0 ∧ (E_B κ).1 % 2 = 0)
        · rw [if_pos hc]; refine Finset.sum_congr rfl fun sel _ => by rw [if_pos ⟨hh, hc⟩]
        · rw [if_neg hc]; symm; exact Finset.sum_eq_zero fun sel _ => if_neg (fun h => hc h.2)
      · rw [if_neg hh]; symm
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by dsimp only [innerTerm]; rw [if_neg (fun h => hh h.1)]
    rw [h1]
    trans ∑ hist, ∑ s_br, ∑ E_A, ∑ sel, ∑ E_B, innerTerm hist s_br E_A E_B sel
    · refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    trans ∑ hist, ∑ s_br, ∑ sel, ∑ E_A, ∑ E_B, innerTerm hist s_br E_A E_B sel
    · refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    trans ∑ hist, ∑ sel, ∑ s_br, ∑ E_A, ∑ E_B, innerTerm hist s_br E_A E_B sel
    · refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    exact Finset.sum_comm
  rw [hreord]
  -- Restrict `sel` to image of `part4d_encodeSel`!
  let enc := fun p : (Fin R_blk → BType) × (Fin R_blk → Fin ν → Fin (M_B_max + 1)) =>
    part4d_encodeSel R_blk ν b M_B_max p.1 p.2
  have henc_inj : Function.Injective enc := fun p₁ p₂ h => by
    have h1 := congrArg (part4d_decodeSel R_blk ν b M_B_max) h
    rw [part4d_decodeSel_encodeSel, part4d_decodeSel_encodeSel] at h1
    exact Option.some.inj h1
  have hsel_eq :
      (∑ sel : Fin (part4d_selW R_blk ν b M_B_max) → Bool,
        ∑ hist, ∑ s_br, ∑ E_A_ch, ∑ E_B_ch, innerTerm hist s_br E_A_ch E_B_ch sel) =
      ∑ vec_τ : Fin R_blk → BType, ∑ h_B : Fin R_blk → Fin ν → Fin (M_B_max + 1),
        ∑ hist, ∑ s_br, ∑ E_A_ch, ∑ E_B_ch,
          innerTerm hist s_br E_A_ch E_B_ch (part4d_encodeSel R_blk ν b M_B_max vec_τ h_B) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image enc))]
    · rw [Finset.sum_image (fun _ _ _ _ h => henc_inj h), Fintype.sum_prod_type]
    · intro sel _ hnot
      have hnone : part4d_decodeSel R_blk ν b M_B_max sel = none := by
        cases hdec : part4d_decodeSel R_blk ν b M_B_max sel with
        | none => rfl
        | some p =>
          exfalso; apply hnot
          exact Finset.mem_image.mpr ⟨p, Finset.mem_univ _, (part4d_encodeSel_eq_of_decodeSel R_blk ν b M_B_max sel p.1 p.2 hdec).symm⟩
      refine Finset.sum_eq_zero fun hist _ => Finset.sum_eq_zero fun s_br _ =>
        Finset.sum_eq_zero fun E_A _ => Finset.sum_eq_zero fun E_B _ => ?_
      dsimp only [innerTerm]; split_ifs
      · refine Finset.sum_eq_zero fun F_A _ => Finset.sum_eq_zero fun F_B _ => ?_; split_ifs
        · have h0 : (∏ κ : Fin ν, plantTable hist s_br E_A E_B κ sel (F_A κ) (F_B κ)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ κ0) (by dsimp only [plantTable, part4d_plantTable]; rw [hnone])
          rw [h0, zero_mul, zero_mul]
        · rfl
      · rfl
  rw [hsel_eq]
  refine Finset.sum_congr rfl fun vec_τ _ => ?_
  by_cases hτ_ok : ∀ r : Fin R_blk, (∑ κ : Fin ν, (vec_τ r κ).1) ≤ b * N_gen
  · rw [if_pos hτ_ok]
    refine (Finset.sum_congr rfl fun h_B (_ : h_B ∈ Finset.univ) =>
      part4d_collapse_hB hν hb z_P ξ_P ξ h_sp M_κ L_plant hEB_cap I_ch vec_τ hτ_ok h_B).trans ?_
    trans ∑ h_B : Fin R_blk → Fin ν → Fin (M_B_max + 1),
      ∑ idx : ∀ r κ, Fin (Nat.choose b (vec_τ r κ).1),
        (if hhB : ∀ r κ, (h_B r κ).1 ≤ M_κ (vec_τ r) κ then
          ∑ s_br : BType → Fin N_max,
            if ∀ τ : BType, (part4d_histOf vec_τ τ).1 = 0 → (s_br τ).1 = 0 then
              part4d_hB_core ξ M_κ L_plant vec_τ hτ_ok h_B hhB s_br idx
            else 0
         else 0) * part4d_pfA_term hb z_P ξ_P h_sp I_ch vec_τ idx
    · refine Finset.sum_congr rfl fun h_B _ => ?_
      by_cases hhB : ∀ r κ, (h_B r κ).1 ≤ M_κ (vec_τ r) κ
      · rw [dif_pos hhB]
        have hpush : ∀ s_br : BType → Fin N_max,
            (if ∀ τ : BType, (part4d_histOf vec_τ τ).1 = 0 → (s_br τ).1 = 0 then
              ∑ idx : ∀ r κ, Fin (Nat.choose b (vec_τ r κ).1),
                part4d_hB_core ξ M_κ L_plant vec_τ hτ_ok h_B hhB s_br idx *
                part4d_pfA_term hb z_P ξ_P h_sp I_ch vec_τ idx
             else 0) =
            ∑ idx : ∀ r κ, Fin (Nat.choose b (vec_τ r κ).1),
              (if ∀ τ : BType, (part4d_histOf vec_τ τ).1 = 0 → (s_br τ).1 = 0 then
                part4d_hB_core ξ M_κ L_plant vec_τ hτ_ok h_B hhB s_br idx
               else 0) * part4d_pfA_term hb z_P ξ_P h_sp I_ch vec_τ idx := fun s_br => by
          by_cases hsbr : ∀ τ : BType, (part4d_histOf vec_τ τ).1 = 0 → (s_br τ).1 = 0
          · rw [if_pos hsbr]; refine Finset.sum_congr rfl fun idx _ => by rw [if_pos hsbr]
          · rw [if_neg hsbr]; symm; exact Finset.sum_eq_zero fun idx _ => by rw [if_neg hsbr, zero_mul]
        rw [Finset.sum_congr rfl (fun s_br _ => hpush s_br), Finset.sum_comm]
        refine Finset.sum_congr rfl fun idx _ => by rw [dif_pos hhB, Finset.sum_mul]
      · rw [dif_neg hhB]; symm; exact Finset.sum_eq_zero fun idx _ => by rw [dif_neg hhB, zero_mul]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun idx _ => ?_
      rw [← Finset.sum_mul]
      congr 1
      exact part4d_fiber_plant hNmax ξ M_κ hM_le_max c_J L_plant hL_plant vec_τ hτ_ok idx
  · rw [if_neg hτ_ok]
    refine Finset.sum_eq_zero fun h_B _ => Finset.sum_eq_zero fun hist _ =>
      Finset.sum_eq_zero fun s_br _ => Finset.sum_eq_zero fun E_A _ => Finset.sum_eq_zero fun E_B _ => ?_
    dsimp only [innerTerm]; split_ifs
    · refine Finset.sum_eq_zero fun F_A _ => Finset.sum_eq_zero fun F_B _ => ?_; split_ifs
      · have h0 : (∏ κ : Fin ν, plantTable hist s_br E_A E_B κ
            (part4d_encodeSel R_blk ν b M_B_max vec_τ h_B) (F_A κ) (F_B κ)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ κ0) (by
            dsimp only [plantTable, part4d_plantTable]; rw [part4d_decodeSel_encodeSel]; dsimp only; rw [dif_neg (fun h => hτ_ok h.2.1)])
        rw [h0, zero_mul, zero_mul]
      · rfl
    · rfl

/-- Step 4d: Full `M_ch`-chunked cell planting identity (exact product of `part4d_single_chunk`). -/
private lemma part4d_cell_planting
    (p : ℕ) [Fact (Nat.Prime p)] (K : Type) [Field K] [Fintype K] [Algebra (ZMod p) K]
    (s_cell M_gen : ℕ) (_hs : 1 ≤ s_cell) (_hM : 1 ≤ M_gen) :
    let ν := s_cell * M_gen
    ∀ (hν : 1 < ν)
      (z_P : Fin s_cell → K) (ξ_P : Fin ν → K) (ξ : Fin ν → K),
      Function.Injective (Fin.append z_P ξ_P) →
      Function.Injective ξ →
      (∀ T : Finset (Fin ν), T.card % 2 = 0 →
        pfaffianList (cauchyPairEntry ξ_P) ((T.sort (· ≤ ·)).map fun κ => (κ, 0)) ≠ 0) →
      ∀ (b N_max : ℕ), 1 ≤ b → 1 ≤ N_max →
        (∀ (τ : Fin ν → Fin (b + 1)) (N_gen : ℕ), (∑ κ : Fin ν, (τ κ).1) ≤ b * N_gen →
          let u : Fin ν → ℝ := fun κ =>
            (1 : ℝ) / (ν : ℝ) +
              min 1 (2 * max (((τ κ).1 : ℝ) / (b : ℝ)) (1 / (ν : ℝ)) +
                (((τ κ).1 : ℝ) / (b : ℝ)) * (Real.log (ν : ℝ) / Real.log 2))
          (∀ κ : Fin ν, 1 / (ν : ℝ) ≤ u κ ∧ u κ ≤ 2) ∧
          (∀ κ : Fin ν, (Nat.choose b (τ κ).1 : ℝ) ≤ (2 : ℝ) ^ ((b : ℝ) * u κ)) ∧
          (∑ κ : Fin ν, u κ) ≤ 3 + (2 + Real.log (ν : ℝ) / Real.log 2) * (N_gen : ℝ)) →
        (∀ (τ : Fin ν → Fin (b + 1)) (u : Fin ν → ℝ),
          (∀ κ : Fin ν, 1 / (ν : ℝ) ≤ u κ ∧ u κ ≤ 2) →
          (∀ κ : Fin ν, (Nat.choose b (τ κ).1 : ℝ) ≤ (2 : ℝ) ^ ((b : ℝ) * u κ)) →
          ∀ (c_J : (∀ κ : Fin ν, Fin (Nat.choose b (τ κ).1)) → K) (d : ℕ), 1 ≤ d →
            let M_κ : Fin ν → ℕ := fun κ =>
              Nat.floor (2 * ((b : ℝ) * (2 * Real.log 2 * u κ) / lambdaConst) ^ 2)
            ∃ L : ∀ κ : Fin ν, Fin N_max →
                ∀ h : Fin d → ∀ κ' : Fin ν, Fin (M_κ κ' + 1),
                  (∀ r : Fin d, StrictPart (h r κ).1) →
                  (∀ r : Fin d, StrictPart (h r κ).1) →
                  (Fin d → Fin (Nat.choose b (τ κ).1)) → K,
              ∀ idx : ∀ κ : Fin ν, Fin d → Fin (Nat.choose b (τ κ).1),
                (∏ r : Fin d, c_J (fun κ => idx κ r)) =
                  ∑ s : Fin N_max,
                    ∑ h : Fin d → ∀ κ : Fin ν, Fin (M_κ κ + 1),
                      ∑ w₀ : ∀ κ : Fin ν, ∀ r : Fin d, StrictPart (h r κ).1,
                        ∑ w₁ : ∀ κ : Fin ν, ∀ r : Fin d, StrictPart (h r κ).1,
                          (∏ κ : Fin ν, L κ s h (fun r => w₀ κ r) (fun r => w₁ κ r) (idx κ)) *
                          (∏ r : Fin d,
                            pfaffianList (cauchyPairEntry ξ)
                              (cauchyVerts (m := fun κ => (h r κ).1) (fun κ => w₀ κ r)) *
                            pfaffianList (cauchyPairEntry ξ)
                              (cauchyVerts (m := fun κ => (h r κ).1) (fun κ => w₁ κ r)))) →
        ∀ (R_blk M_ch : ℕ), 1 ≤ R_blk → 1 ≤ M_ch →
          let R' := R_blk * M_ch
          let R := R' * b
          ∀ (h_sp : Fin s_cell → ℕ),
            (∀ i : Fin s_cell, h_sp i % 2 = 0 ∧ h_sp i < 2 * M_gen) →
            ∀ (L : (∀ i : Fin s_cell, StrictPart (h_sp i)) → K),
              (∃ α : Finset (Fin ν) → K,
                (∀ T : Finset (Fin ν), α T ≠ 0 →
                  T.card ≤ (∑ i : Fin s_cell, Nat.sqrt (h_sp i)) ∧ T.card % 2 = 0) ∧
                ∀ I : ∀ i : Fin s_cell, StrictPart (h_sp i),
                  L I = ∑ T : Finset (Fin ν), α T *
                    pfaffianList (cauchyPairEntry (Fin.append z_P ξ_P))
                      (((T.sort (· ≤ ·)).map fun κ => (Fin.natAdd s_cell κ, 0)) ++
                        (List.finRange s_cell).flatMap fun i =>
                          ((I i).1.sort (· ≤ ·)).map fun m => (Fin.castAdd ν i, m))) →
              let N_gen := ∑ i : Fin s_cell, Nat.sqrt (h_sp i)
              let M_B_max := Nat.floor (2 * ((b : ℝ) * (4 * Real.log 2) / lambdaConst) ^ 2)
              let BType := Fin ν → Fin (b + 1)
              let E_B_tot_cap :=
                Nat.ceil (2 * (R_blk : ℝ) *
                  (2 * ((b : ℝ) * (2 * Real.log 2) / lambdaConst) ^ 2) *
                  (2 * (3 + (2 + Real.log (ν : ℝ) / Real.log 2) * (N_gen : ℝ))))
              ∃ (selW : ℕ)
                (plantTable :
                  ∀ (_hist : BType → Fin (R_blk + 1))
                    (_s_br : BType → Fin N_max)
                    (E_A_ch : Fin ν → Fin (2 * R_blk * b + 1))
                    (E_B_ch : Fin ν → Fin (2 * R_blk * M_B_max + 1))
                    (κ : Fin ν),
                    (Fin selW → Bool) →
                    StrictPartPow (2 * (R_blk * b)) (E_A_ch κ).1 →
                    StrictPartPow (2 * R_blk) (E_B_ch κ).1 → K),
                selW ≤ R_blk * (ν * (Nat.log 2 (b + 1) + 1) +
                  ν * (Nat.log 2 (M_B_max + 1) + 1)) ∧
                ∀ (I : Fin R → ∀ i : Fin s_cell, StrictPart (h_sp i)),
                  (∏ sp : Fin R, L (I sp)) =
                    ∑ hist : Fin M_ch → BType → Fin (R_blk + 1),
                      if ∀ j : Fin M_ch, (∑ τ : BType, (hist j τ).1) = R_blk then
                        ∑ s_br : Fin M_ch → BType → Fin N_max,
                          ∑ E_A_ch : Fin M_ch → Fin ν → Fin (2 * R_blk * b + 1),
                            ∑ E_B_ch : Fin M_ch → Fin ν → Fin (2 * R_blk * M_B_max + 1),
                              if (∀ j : Fin M_ch,
                                    (∑ κ : Fin ν, (E_A_ch j κ).1) ≤ 2 * R_blk * b * N_gen ∧
                                    (∑ κ : Fin ν, (E_B_ch j κ).1) ≤ E_B_tot_cap ∧
                                    (∀ κ : Fin ν, (E_A_ch j κ).1 % 2 = 0 ∧ (E_B_ch j κ).1 % 2 = 0)) then
                                ∏ j : Fin M_ch,
                                  ∑ sel : Fin selW → Bool,
                                    ∑ F_A : ∀ κ : Fin ν, StrictPartPow (2 * (R_blk * b)) (E_A_ch j κ).1,
                                      ∑ F_B : ∀ κ : Fin ν, StrictPartPow (2 * R_blk) (E_B_ch j κ).1,
                                        if (∀ (κ : Fin ν) (r : Fin (R_blk * b)),
                                              (∑ x ∈ (F_A κ).1 ⟨2 * r.1, by omega⟩, (2 * x + 1)) % 2 =
                                              (∑ x ∈ (F_A κ).1 ⟨2 * r.1 + 1, by omega⟩, (2 * x + 1)) % 2) ∧
                                           (∀ (κ : Fin ν) (r : Fin R_blk),
                                              (∑ x ∈ (F_B κ).1 ⟨2 * r.1, by omega⟩, (2 * x + 1)) % 2 =
                                              (∑ x ∈ (F_B κ).1 ⟨2 * r.1 + 1, by omega⟩, (2 * x + 1)) % 2) then
                                          (∏ κ : Fin ν,
                                            plantTable (hist j) (s_br j) (E_A_ch j) (E_B_ch j) κ
                                              sel (F_A κ) (F_B κ)) *
                                          (∏ sp : Fin (2 * (R_blk * b)),
                                            pfaffianList (cauchyPairEntry (Fin.append z_P ξ_P))
                                              (cauchyVerts
                                                (m := Fin.append
                                                  (fun i => if sp.1 % 2 = 0 then h_sp i else 0)
                                                  (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)))
                                                (Fin.addCases
                                                  (motive := fun x => StrictPart (Fin.append
                                                    (fun i => if sp.1 % 2 = 0 then h_sp i else 0)
                                                    (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)) x))
                                                  (fun i =>
                                                    if hpar : sp.1 % 2 = 0 then
                                                      ⟨(I ⟨j.1 * (R_blk * b) + sp.1 / 2, by
                                                        have hj := j.2; have _hsp := sp.2
                                                        have _hdiv : sp.1 / 2 < R_blk * b := by omega
                                                        have hR : R = M_ch * (R_blk * b) := by
                                                          dsimp only [R, R']; ring
                                                        rw [hR]
                                                        calc j.1 * (R_blk * b) + sp.1 / 2
                                                            < j.1 * (R_blk * b) + R_blk * b := by omega
                                                          _ = (j.1 + 1) * (R_blk * b) := by ring
                                                          _ ≤ M_ch * (R_blk * b) := Nat.mul_le_mul_right _ hj⟩ i).1,
                                                        by simp [hpar, (I _ i).2]⟩
                                                    else ⟨∅, by simp [hpar]⟩)
                                                  (fun κ => ⟨(F_A κ).1 sp, by simp⟩)))) *
                                          (∏ sp' : Fin (2 * R_blk),
                                            pfaffianList (cauchyPairEntry ξ)
                                              (cauchyVerts
                                                (m := fun κ => ∑ x ∈ (F_B κ).1 sp', (2 * x + 1))
                                                (fun κ => ⟨(F_B κ).1 sp', rfl⟩)))
                                        else 0
                              else 0
                      else 0 := by
  intro ν hν z_P ξ_P ξ _hinj_zξ _hinj_ξ hpf_nz b N_max hb hNmax hBinom hPlant
    R_blk M_ch hRblk _hMch R' R h_sp _hh_sp L ⟨α, hα_supp, hα_eval⟩ N_gen M_B_max BType E_B_tot_cap
  obtain ⟨plantTable, hsingle⟩ := part4d_single_chunk s_cell M_gen hν z_P ξ_P ξ hpf_nz
    b N_max hb hNmax hBinom hPlant R_blk h_sp L α hα_supp hα_eval
  refine ⟨part4d_selW R_blk ν b M_B_max, plantTable, le_rfl, fun I => ?_⟩
  have hR_eq : R = M_ch * (R_blk * b) := by dsimp only [R, R']; ring
  have hRb_pos : 0 < R_blk * b := Nat.mul_pos hRblk hb
  let eChunk : Fin M_ch × Fin (R_blk * b) ≃ Fin R :=
    { toFun := fun ⟨j, m⟩ => ⟨j.1 * (R_blk * b) + m.1, by
        rw [hR_eq]
        calc j.1 * (R_blk * b) + m.1 < j.1 * (R_blk * b) + R_blk * b := Nat.add_lt_add_left m.2 _
          _ = (j.1 + 1) * (R_blk * b) := by ring
          _ ≤ M_ch * (R_blk * b) := Nat.mul_le_mul_right _ j.2⟩
      invFun := fun sp =>
        (⟨sp.1 / (R_blk * b), (Nat.div_lt_iff_lt_mul hRb_pos).mpr (hR_eq ▸ sp.2)⟩,
         ⟨sp.1 % (R_blk * b), Nat.mod_lt _ hRb_pos⟩)
      left_inv := fun ⟨j, m⟩ => Prod.ext
        (Fin.ext (by dsimp; rw [Nat.mul_comm j.1 (R_blk * b), Nat.mul_add_div hRb_pos, Nat.div_eq_of_lt m.2, add_zero]))
        (Fin.ext (by dsimp; rw [Nat.mul_comm j.1 (R_blk * b), Nat.mul_add_mod, Nat.mod_eq_of_lt m.2]))
      right_inv := fun sp => Fin.ext (by dsimp; rw [Nat.mul_comm (sp.1 / (R_blk * b)) (R_blk * b), Nat.div_add_mod]) }
  rw [← Equiv.prod_comp eChunk, Fintype.prod_prod_type]
  have hprod_single : (∏ j : Fin M_ch, ∏ m : Fin (R_blk * b), L (I (eChunk (j, m)))) =
      ∏ j : Fin M_ch,
        ∑ hist_j : BType → Fin (R_blk + 1),
          if (∑ τ : BType, (hist_j τ).1) = R_blk then
            ∑ s_br_j : BType → Fin N_max,
              ∑ E_A_j : Fin ν → Fin (2 * R_blk * b + 1),
                ∑ E_B_j : Fin ν → Fin (2 * R_blk * M_B_max + 1),
                  if (∑ κ : Fin ν, (E_A_j κ).1) ≤ 2 * R_blk * b * N_gen ∧
                     (∑ κ : Fin ν, (E_B_j κ).1) ≤ E_B_tot_cap ∧
                     (∀ κ : Fin ν, (E_A_j κ).1 % 2 = 0 ∧ (E_B_j κ).1 % 2 = 0) then
                    ∑ sel : Fin (part4d_selW R_blk ν b M_B_max) → Bool,
                      ∑ F_A : ∀ κ : Fin ν, StrictPartPow (2 * (R_blk * b)) (E_A_j κ).1,
                        ∑ F_B : ∀ κ : Fin ν, StrictPartPow (2 * R_blk) (E_B_j κ).1,
                          if (∀ (κ : Fin ν) (r : Fin (R_blk * b)),
                                (∑ x ∈ (F_A κ).1 ⟨2 * r.1, by omega⟩, (2 * x + 1)) % 2 =
                                (∑ x ∈ (F_A κ).1 ⟨2 * r.1 + 1, by omega⟩, (2 * x + 1)) % 2) ∧
                             (∀ (κ : Fin ν) (r : Fin R_blk),
                                (∑ x ∈ (F_B κ).1 ⟨2 * r.1, by omega⟩, (2 * x + 1)) % 2 =
                                (∑ x ∈ (F_B κ).1 ⟨2 * r.1 + 1, by omega⟩, (2 * x + 1)) % 2) then
                            (∏ κ : Fin ν, plantTable hist_j s_br_j E_A_j E_B_j κ sel (F_A κ) (F_B κ)) *
                            (∏ sp : Fin (2 * (R_blk * b)),
                              pfaffianList (cauchyPairEntry (Fin.append z_P ξ_P))
                                (cauchyVerts
                                  (m := Fin.append
                                    (fun i => if sp.1 % 2 = 0 then h_sp i else 0)
                                    (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)))
                                  (Fin.addCases
                                    (motive := fun x => StrictPart (Fin.append
                                      (fun i => if sp.1 % 2 = 0 then h_sp i else 0)
                                      (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)) x))
                                    (fun i =>
                                      if hpar : sp.1 % 2 = 0 then
                                        ⟨(I (eChunk (j, ⟨sp.1 / 2, by omega⟩)) i).1, by simp [hpar, (I _ i).2]⟩
                                      else ⟨∅, by simp [hpar]⟩)
                                    (fun κ => ⟨(F_A κ).1 sp, by simp⟩)))) *
                            (∏ sp' : Fin (2 * R_blk),
                              pfaffianList (cauchyPairEntry ξ)
                                (cauchyVerts
                                  (m := fun κ => ∑ x ∈ (F_B κ).1 sp', (2 * x + 1))
                                  (fun κ => ⟨(F_B κ).1 sp', rfl⟩)))
                          else 0
                  else 0
          else 0 :=
    Finset.prod_congr rfl fun j _ => hsingle (fun m => I (eChunk (j, m)))
  rw [hprod_single, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun hist _ => ?_
  by_cases hh : ∀ j : Fin M_ch, (∑ τ : BType, (hist j τ).1) = R_blk
  · rw [if_pos hh]
    rw [Finset.prod_congr rfl fun j _ => if_pos (hh j)]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun s_br _ => ?_
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun E_A_ch _ => ?_
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun E_B_ch _ => ?_
    by_cases hcond : ∀ j : Fin M_ch,
        (∑ κ : Fin ν, (E_A_ch j κ).1) ≤ 2 * R_blk * b * N_gen ∧
        (∑ κ : Fin ν, (E_B_ch j κ).1) ≤ E_B_tot_cap ∧
        (∀ κ : Fin ν, (E_A_ch j κ).1 % 2 = 0 ∧ (E_B_ch j κ).1 % 2 = 0)
    · rw [if_pos hcond]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [if_pos (hcond j)]
      rfl
    · rw [if_neg hcond]
      obtain ⟨j0, hj0⟩ := not_forall.mp hcond
      exact Finset.prod_eq_zero (Finset.mem_univ j0) (if_neg hj0)
  · rw [if_neg hh]
    obtain ⟨j0, hj0⟩ := not_forall.mp hh
    exact Finset.prod_eq_zero (Finset.mem_univ j0) (if_neg hj0)

end SimpleOmega94.LocalConcStep4

open SimpleOmega94 in
theorem solution :
    -- (4a) `walkReach` ball bounds + 1-step deterministic Linial `q^2`-coloring reduction
    (∀ (g R_rad C_D_0 : ℕ), 1 ≤ g → 1 ≤ R_rad → 1 ≤ C_D_0 →
      ∃ (q C_D : ℕ)
        (linialColor : ∀ (numCols : ℕ), numCols ≤ C_D →
          Fin numCols → (Fin numCols → Bool) → Fin (q ^ 2)),
        Nat.Prime q ∧ 1 ≤ q ∧ C_D_0 ≤ C_D ∧
        (g + 1) ^ (2 * R_rad) + 1 ≤ C_D ∧
        (q ^ 2 + 2) * R_rad ≤ C_D ∧
        ∀ (numHost numCols : ℕ) (hnc : numCols ≤ C_D)
          (adj : Fin numHost → Fin numHost → Bool),
          (∀ u v, adj u v = adj v u) →
          (∀ u, adj u u = false) →
          (∀ u, (Finset.univ.filter fun v => adj u v = true).card ≤ g) →
          let walkReach : ℕ → Fin numHost → Fin numHost → Prop :=
            Nat.rec (fun u v => u = v)
              (fun _ prev u v => prev u v ∨ ∃ w, prev u w ∧ adj w v = true)
          (∀ (k : ℕ) (u : Fin numHost),
            (@Finset.filter (Fin numHost) (fun v => walkReach k u v) (Classical.decPred _)
              Finset.univ).card ≤ (g + 1) ^ k) ∧
          (∀ (k : ℕ) (u : Fin numHost), walkReach k u u) ∧
          (∀ (k₁ k₂ : ℕ) (u v : Fin numHost), k₁ ≤ k₂ → walkReach k₁ u v → walkReach k₂ u v) ∧
          (∀ (k₁ k₂ : ℕ) (u v w : Fin numHost), walkReach k₁ u v → walkReach k₂ v w → walkReach (k₁ + k₂) u w) ∧
          (∀ (k : ℕ) (u v : Fin numHost), walkReach k u v → walkReach k v u) ∧
          ∀ (col : Fin numHost → Fin numCols),
            (∀ u v, u ≠ v → walkReach (2 * R_rad) u v → col u ≠ col v) →
            let col' : Fin numHost → Fin (q ^ 2) := fun h =>
              linialColor numCols hnc (col h)
                (fun c => @decide (∃ h' : Fin numHost, walkReach (2 * R_rad) h h' ∧ col h' = c)
                  (Classical.propDecidable _))
            ∀ u v, u ≠ v → walkReach (2 * R_rad) u v → col' u ≠ col' v) ∧
    -- (4b) Canonical bundled output network builder from symmetric local slot specs
    (∀ (numHost numCols D_c nExt : ℕ), 1 ≤ D_c →
      ∀ (adj : Fin numHost → Fin numHost → Bool),
        (∀ u v, adj u v = adj v u) →
        (∀ u, adj u u = false) →
        ∀ (col : Fin numHost → Fin numCols),
          (∀ u v, u ≠ v →
            (adj u v = true ∨ ∃ w, adj u w = true ∧ adj w v = true) → col u ≠ col v) →
          ∀ (occ : Fin numHost → Fin D_c → Bool)
            (isFrz : Fin numHost → Fin D_c → Bool)
            (extCnt : Fin numHost → Fin D_c → ℕ)
            (extBit : ∀ h s, Fin (extCnt h s) → Fin nExt)
            (nbrBW : Fin numHost → Fin D_c → Fin numCols × Fin D_c → ℕ),
            (∀ h₁ s₁ p₁ h₂ s₂ p₂,
              occ h₁ s₁ = true → occ h₂ s₂ = true →
              extBit h₁ s₁ p₁ = extBit h₂ s₂ p₂ →
              h₁ = h₂ ∧ s₁ = s₂ ∧ p₁.1 = p₂.1) →
            (∀ h s, occ h s = true → nbrBW h s (col h, s) = 0) →
            (∀ h s c' s', occ h s = true → 0 < nbrBW h s (c', s') →
              ∃ h' : Fin numHost, (h' = h ∨ adj h h' = true) ∧ col h' = c' ∧
                occ h' s' = true ∧ nbrBW h' s' (col h, s) = nbrBW h s (c', s')) →
            ∃ (outNumVerts outNumIntEdges outNumBundles : ℕ)
              (outDeg : Fin outNumVerts → ℕ)
              (outWire : ∀ v : Fin outNumVerts, Fin (outDeg v) → Fin outNumIntEdges ⊕ Fin nExt)
              (_outInt : ∀ e : Fin outNumIntEdges,
                (Finset.univ.filter fun vp : Σ v : Fin outNumVerts, Fin (outDeg v) =>
                  outWire vp.1 vp.2 = Sum.inl e).card ≤ 2)
              (_outExt : ∀ b : Fin nExt,
                (Finset.univ.filter fun vp : Σ v : Fin outNumVerts, Fin (outDeg v) =>
                  outWire vp.1 vp.2 = Sum.inr b).card ≤ 1)
              (outSlot : Fin outNumVerts → Fin numHost × Fin D_c)
              (outFrozen : Fin outNumVerts → Bool)
              (outBundle : Fin outNumIntEdges → Fin outNumBundles)
              (edgeEquiv :
                Fin outNumIntEdges ≃
                  Σ p : Fin outNumVerts × Fin outNumVerts,
                    Fin (if p.1.1 < p.2.1 ∧
                            ((outSlot p.1).1 = (outSlot p.2).1 ∨
                              adj (outSlot p.1).1 (outSlot p.2).1 = true)
                         then nbrBW (outSlot p.1).1 (outSlot p.1).2
                           (col (outSlot p.2).1, (outSlot p.2).2)
                         else 0)),
              Function.Injective outSlot ∧
              (∀ h s, occ h s = false → ∀ v : Fin outNumVerts, outSlot v ≠ (h, s)) ∧
              (∀ h s, occ h s = true →
                ∃ v : Fin outNumVerts,
                  outSlot v = (h, s) ∧
                  outFrozen v = isFrz h s ∧
                  outDeg v = extCnt h s + ∑ cs : Fin numCols × Fin D_c, nbrBW h s cs ∧
                  (∀ p : Fin (outDeg v), p.1 < extCnt h s ↔ ∃ b, outWire v p = Sum.inr b) ∧
                  (∀ (p : Fin (outDeg v)) (hp : p.1 < extCnt h s),
                    outWire v p = Sum.inr (extBit h s ⟨p.1, hp⟩))) ∧
              (∀ (h : Fin numHost) (s : Fin D_c) (v : Fin outNumVerts)
                  (c' : Fin numCols) (s' : Fin D_c) (h' : Fin numHost) (v' : Fin outNumVerts),
                outSlot v = (h, s) → (h' = h ∨ adj h h' = true) → col h' = c' →
                outSlot v' = (h', s') → v' ≠ v →
                (Finset.univ.filter (fun e : Fin outNumIntEdges =>
                  (∃ p, outWire v p = Sum.inl e) ∧ (∃ q, outWire v' q = Sum.inl e))).card =
                  nbrBW h s (c', s') ∧
                ∀ j : ℕ, j < nbrBW h s (c', s') →
                  ∃ (e : Fin outNumIntEdges) (pv : Fin (outDeg v)) (pv' : Fin (outDeg v')),
                    pv.1 = extCnt h s +
                      (∑ cs' ∈ Finset.univ.filter (fun cs' : Fin numCols × Fin D_c =>
                        cs'.1.1 * D_c + cs'.2.1 < c'.1 * D_c + s'.1),
                        nbrBW h s cs') + j ∧
                    pv'.1 = extCnt h' s' +
                      (∑ cs' ∈ Finset.univ.filter (fun cs' : Fin numCols × Fin D_c =>
                        cs'.1.1 * D_c + cs'.2.1 < (col h).1 * D_c + s.1),
                        nbrBW h' s' cs') + j ∧
                    outWire v pv = Sum.inl e ∧ outWire v' pv' = Sum.inl e ∧
                    (v.1 < v'.1 → (edgeEquiv e).1 = (v, v') ∧ (edgeEquiv e).2.1 = j) ∧
                    (v'.1 < v.1 → (edgeEquiv e).1 = (v', v) ∧ (edgeEquiv e).2.1 = j)) ∧
              (∀ v₁ p₁ v₂ p₂ e,
                outWire v₁ p₁ = Sum.inl e → outWire v₂ p₂ = Sum.inl e →
                (outSlot v₁).1 = (outSlot v₂).1 ∨ adj (outSlot v₁).1 (outSlot v₂).1 = true) ∧
              (∀ v₁ p₁ v₂ p₂ e,
                outWire v₁ p₁ = Sum.inl e → outWire v₂ p₂ = Sum.inl e →
                (⟨v₁, p₁⟩ : Σ v, Fin (outDeg v)) ≠ ⟨v₂, p₂⟩ → v₁ ≠ v₂) ∧
              (∀ v : Fin outNumVerts,
                (Finset.univ.filter fun b : Fin outNumBundles =>
                  ∃ p e, outWire v p = Sum.inl e ∧ outBundle e = b).card =
                (Finset.univ.filter fun cs : Fin numCols × Fin D_c =>
                  0 < nbrBW (outSlot v).1 (outSlot v).2 cs).card) ∧
              (∀ b : Fin outNumBundles,
                ∃ u v : Fin outNumVerts, u ≠ v ∧
                  (∀ e : Fin outNumIntEdges, outBundle e = b →
                    ∀ w p, outWire w p = Sum.inl e → w = u ∨ w = v) ∧
                  (Finset.univ.filter fun e => outBundle e = b).card =
                    nbrBW (outSlot u).1 (outSlot u).2 (col (outSlot v).1, (outSlot v).2) ∧
                  0 < nbrBW (outSlot u).1 (outSlot u).2 (col (outSlot v).1, (outSlot v).2))) ∧
    -- (4c) Balanced binary gather tree with `w_min`-padded dummy wires
    (∀ (k : ℕ), 1 ≤ k → ∀ (w : Fin k → ℕ) (w_min : ℕ), 1 ≤ w_min →
      ∃ (nNodes nInt : ℕ)
        (_rootIdx : Fin nNodes)
        (leafIdx : Fin k → Fin nNodes)
        (edgeEnd : Fin nInt → Fin nNodes × Fin nNodes)
        (edgeW : Fin nInt → ℕ),
        nNodes ≤ 2 * k ∧
        nInt ≤ 2 * k ∧
        Function.Injective leafIdx ∧
        (∀ e, (edgeEnd e).1 ≠ (edgeEnd e).2) ∧
        (∀ e₁ e₂, edgeEnd e₁ = edgeEnd e₂ → e₁ = e₂) ∧
        (∀ e, w_min ≤ edgeW e) ∧
        (∀ u : Fin nNodes,
          (Finset.univ.filter fun e : Fin nInt => (edgeEnd e).1 = u ∨ (edgeEnd e).2 = u).card +
          (Finset.univ.filter fun i : Fin k => leafIdx i = u).card ≤ 3) ∧
        (∀ u : Fin nNodes,
          (∑ e ∈ Finset.univ.filter (fun e : Fin nInt => (edgeEnd e).1 = u ∨ (edgeEnd e).2 = u),
            edgeW e) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin k => leafIdx i = u), max (w i) w_min) ≤
            2 * (∑ i : Fin k, w i) + 3 * w_min) ∧
        ((∑ u : Fin nNodes,
          ((∑ e ∈ Finset.univ.filter (fun e : Fin nInt => (edgeEnd e).1 = u ∨ (edgeEnd e).2 = u),
            edgeW e) +
           (∑ i ∈ Finset.univ.filter (fun i : Fin k => leafIdx i = u), max (w i) w_min))) ≤
          (2 * Nat.log 2 k + 3) * (∑ i : Fin k, w i) + 6 * k * w_min) ∧
        ∀ (K : Type) [Field K]
          (hubTable : (∀ i : Fin k, Fin (w i) → Bool) → K),
          ∃ (nodeTable : ∀ (u : Fin nNodes),
              (∀ e : Fin nInt, (edgeEnd e).1 = u ∨ (edgeEnd e).2 = u → Fin (edgeW e) → Bool) →
              (∀ i : Fin k, leafIdx i = u → Fin (max (w i) w_min) → Bool) → K),
            (∀ (ext : ∀ i : Fin k, Fin (max (w i) w_min) → Bool),
              (∑ assign : ∀ e : Fin nInt, Fin (edgeW e) → Bool,
                ∏ u : Fin nNodes,
                  nodeTable u (fun e _ => assign e) (fun i _ => ext i)) =
              if ∀ (i : Fin k) (p : Fin (max (w i) w_min)), w i ≤ p.1 → ext i p = false then
                hubTable (fun i p => ext i ⟨p.1, lt_of_lt_of_le p.2 (le_max_left _ _)⟩)
              else 0)) ∧
    -- (4d) Twin-paired `M_ch`-chunked cell planting identity over a finite extension `K / ZMod p`
    (∀ (p : ℕ) [Fact (Nat.Prime p)] (K : Type) [Field K] [Fintype K] [Algebra (ZMod p) K]
        (s_cell M_gen : ℕ), 1 ≤ s_cell → 1 ≤ M_gen →
      let ν := s_cell * M_gen
      ∀ (hν : 1 < ν)
        (z_P : Fin s_cell → K) (ξ_P : Fin ν → K) (ξ : Fin ν → K),
        Function.Injective (Fin.append z_P ξ_P) →
        Function.Injective ξ →
        (∀ T : Finset (Fin ν), T.card % 2 = 0 →
          pfaffianList (cauchyPairEntry ξ_P) ((T.sort (· ≤ ·)).map fun κ => (κ, 0)) ≠ 0) →
        ∀ (b N_max : ℕ), 1 ≤ b → 1 ≤ N_max →
          (∀ (τ : Fin ν → Fin (b + 1)) (N_gen : ℕ), (∑ κ : Fin ν, (τ κ).1) ≤ b * N_gen →
            let u : Fin ν → ℝ := fun κ =>
              (1 : ℝ) / (ν : ℝ) +
                min 1 (2 * max (((τ κ).1 : ℝ) / (b : ℝ)) (1 / (ν : ℝ)) +
                  (((τ κ).1 : ℝ) / (b : ℝ)) * (Real.log (ν : ℝ) / Real.log 2))
            (∀ κ : Fin ν, 1 / (ν : ℝ) ≤ u κ ∧ u κ ≤ 2) ∧
            (∀ κ : Fin ν, (Nat.choose b (τ κ).1 : ℝ) ≤ (2 : ℝ) ^ ((b : ℝ) * u κ)) ∧
            (∑ κ : Fin ν, u κ) ≤ 3 + (2 + Real.log (ν : ℝ) / Real.log 2) * (N_gen : ℝ)) →
          (∀ (τ : Fin ν → Fin (b + 1)) (u : Fin ν → ℝ),
            (∀ κ : Fin ν, 1 / (ν : ℝ) ≤ u κ ∧ u κ ≤ 2) →
            (∀ κ : Fin ν, (Nat.choose b (τ κ).1 : ℝ) ≤ (2 : ℝ) ^ ((b : ℝ) * u κ)) →
            ∀ (c_J : (∀ κ : Fin ν, Fin (Nat.choose b (τ κ).1)) → K) (d : ℕ), 1 ≤ d →
              let M_κ : Fin ν → ℕ := fun κ =>
                Nat.floor (2 * ((b : ℝ) * (2 * Real.log 2 * u κ) / lambdaConst) ^ 2)
              ∃ L : ∀ κ : Fin ν, Fin N_max →
                  ∀ h : Fin d → ∀ κ' : Fin ν, Fin (M_κ κ' + 1),
                    (∀ r : Fin d, StrictPart (h r κ).1) →
                    (∀ r : Fin d, StrictPart (h r κ).1) →
                    (Fin d → Fin (Nat.choose b (τ κ).1)) → K,
                ∀ idx : ∀ κ : Fin ν, Fin d → Fin (Nat.choose b (τ κ).1),
                  (∏ r : Fin d, c_J (fun κ => idx κ r)) =
                    ∑ s : Fin N_max,
                      ∑ h : Fin d → ∀ κ : Fin ν, Fin (M_κ κ + 1),
                        ∑ w₀ : ∀ κ : Fin ν, ∀ r : Fin d, StrictPart (h r κ).1,
                          ∑ w₁ : ∀ κ : Fin ν, ∀ r : Fin d, StrictPart (h r κ).1,
                            (∏ κ : Fin ν, L κ s h (fun r => w₀ κ r) (fun r => w₁ κ r) (idx κ)) *
                            (∏ r : Fin d,
                              pfaffianList (cauchyPairEntry ξ)
                                (cauchyVerts (m := fun κ => (h r κ).1) (fun κ => w₀ κ r)) *
                              pfaffianList (cauchyPairEntry ξ)
                                (cauchyVerts (m := fun κ => (h r κ).1) (fun κ => w₁ κ r)))) →
          ∀ (R_blk M_ch : ℕ), 1 ≤ R_blk → 1 ≤ M_ch →
            let R' := R_blk * M_ch
            let R := R' * b
            ∀ (h_sp : Fin s_cell → ℕ),
              (∀ i : Fin s_cell, h_sp i % 2 = 0 ∧ h_sp i < 2 * M_gen) →
              ∀ (L : (∀ i : Fin s_cell, StrictPart (h_sp i)) → K),
                (∃ α : Finset (Fin ν) → K,
                  (∀ T : Finset (Fin ν), α T ≠ 0 →
                    T.card ≤ (∑ i : Fin s_cell, Nat.sqrt (h_sp i)) ∧ T.card % 2 = 0) ∧
                  ∀ I : ∀ i : Fin s_cell, StrictPart (h_sp i),
                    L I = ∑ T : Finset (Fin ν), α T *
                      pfaffianList (cauchyPairEntry (Fin.append z_P ξ_P))
                        (((T.sort (· ≤ ·)).map fun κ => (Fin.natAdd s_cell κ, 0)) ++
                          (List.finRange s_cell).flatMap fun i =>
                            ((I i).1.sort (· ≤ ·)).map fun m => (Fin.castAdd ν i, m))) →
                let N_gen := ∑ i : Fin s_cell, Nat.sqrt (h_sp i)
                let M_B_max := Nat.floor (2 * ((b : ℝ) * (4 * Real.log 2) / lambdaConst) ^ 2)
                let BType := Fin ν → Fin (b + 1)
                let E_B_tot_cap :=
                  Nat.ceil (2 * (R_blk : ℝ) *
                    (2 * ((b : ℝ) * (2 * Real.log 2) / lambdaConst) ^ 2) *
                    (2 * (3 + (2 + Real.log (ν : ℝ) / Real.log 2) * (N_gen : ℝ))))
                ∃ (selW : ℕ)
                  (plantTable :
                    ∀ (_hist : BType → Fin (R_blk + 1))
                      (_s_br : BType → Fin N_max)
                      (E_A_ch : Fin ν → Fin (2 * R_blk * b + 1))
                      (E_B_ch : Fin ν → Fin (2 * R_blk * M_B_max + 1))
                      (κ : Fin ν),
                      (Fin selW → Bool) →
                      StrictPartPow (2 * (R_blk * b)) (E_A_ch κ).1 →
                      StrictPartPow (2 * R_blk) (E_B_ch κ).1 → K),
                  selW ≤ R_blk * (ν * (Nat.log 2 (b + 1) + 1) +
                    ν * (Nat.log 2 (M_B_max + 1) + 1)) ∧
                  ∀ (I : Fin R → ∀ i : Fin s_cell, StrictPart (h_sp i)),
                    (∏ sp : Fin R, L (I sp)) =
                      ∑ hist : Fin M_ch → BType → Fin (R_blk + 1),
                        if ∀ j : Fin M_ch, (∑ τ : BType, (hist j τ).1) = R_blk then
                          ∑ s_br : Fin M_ch → BType → Fin N_max,
                            ∑ E_A_ch : Fin M_ch → Fin ν → Fin (2 * R_blk * b + 1),
                              ∑ E_B_ch : Fin M_ch → Fin ν → Fin (2 * R_blk * M_B_max + 1),
                                if (∀ j : Fin M_ch,
                                      (∑ κ : Fin ν, (E_A_ch j κ).1) ≤ 2 * R_blk * b * N_gen ∧
                                      (∑ κ : Fin ν, (E_B_ch j κ).1) ≤ E_B_tot_cap ∧
                                      (∀ κ : Fin ν, (E_A_ch j κ).1 % 2 = 0 ∧ (E_B_ch j κ).1 % 2 = 0)) then
                                  ∏ j : Fin M_ch,
                                    ∑ sel : Fin selW → Bool,
                                      ∑ F_A : ∀ κ : Fin ν, StrictPartPow (2 * (R_blk * b)) (E_A_ch j κ).1,
                                        ∑ F_B : ∀ κ : Fin ν, StrictPartPow (2 * R_blk) (E_B_ch j κ).1,
                                          if (∀ (κ : Fin ν) (r : Fin (R_blk * b)),
                                                (∑ x ∈ (F_A κ).1 ⟨2 * r.1, by omega⟩, (2 * x + 1)) % 2 =
                                                (∑ x ∈ (F_A κ).1 ⟨2 * r.1 + 1, by omega⟩, (2 * x + 1)) % 2) ∧
                                             (∀ (κ : Fin ν) (r : Fin R_blk),
                                                (∑ x ∈ (F_B κ).1 ⟨2 * r.1, by omega⟩, (2 * x + 1)) % 2 =
                                                (∑ x ∈ (F_B κ).1 ⟨2 * r.1 + 1, by omega⟩, (2 * x + 1)) % 2) then
                                            (∏ κ : Fin ν,
                                              plantTable (hist j) (s_br j) (E_A_ch j) (E_B_ch j) κ
                                                sel (F_A κ) (F_B κ)) *
                                            (∏ sp : Fin (2 * (R_blk * b)),
                                              pfaffianList (cauchyPairEntry (Fin.append z_P ξ_P))
                                                (cauchyVerts
                                                  (m := Fin.append
                                                    (fun i => if sp.1 % 2 = 0 then h_sp i else 0)
                                                    (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)))
                                                  (Fin.addCases
                                                    (motive := fun x => StrictPart (Fin.append
                                                      (fun i => if sp.1 % 2 = 0 then h_sp i else 0)
                                                      (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)) x))
                                                    (fun i =>
                                                      if hpar : sp.1 % 2 = 0 then
                                                        ⟨(I ⟨j.1 * (R_blk * b) + sp.1 / 2, by
                                                          have hj := j.2; have _hsp := sp.2
                                                          have _hdiv : sp.1 / 2 < R_blk * b := by omega
                                                          have hR : R = M_ch * (R_blk * b) := by
                                                            dsimp only [R, R']; ring
                                                          rw [hR]
                                                          calc j.1 * (R_blk * b) + sp.1 / 2
                                                              < j.1 * (R_blk * b) + R_blk * b := by omega
                                                            _ = (j.1 + 1) * (R_blk * b) := by ring
                                                            _ ≤ M_ch * (R_blk * b) := Nat.mul_le_mul_right _ hj⟩ i).1,
                                                          by simp [hpar, (I _ i).2]⟩
                                                      else ⟨∅, by simp [hpar]⟩)
                                                    (fun κ => ⟨(F_A κ).1 sp, by simp⟩)))) *
                                            (∏ sp' : Fin (2 * R_blk),
                                              pfaffianList (cauchyPairEntry ξ)
                                                (cauchyVerts
                                                  (m := fun κ => ∑ x ∈ (F_B κ).1 sp', (2 * x + 1))
                                                  (fun κ => ⟨(F_B κ).1 sp', rfl⟩)))
                                          else 0
                                else 0
                        else 0) :=
  ⟨SimpleOmega94.LocalConcStep4.part4a_linial_coloring,
   SimpleOmega94.LocalConcStep4.part4b_canonical_net,
   SimpleOmega94.LocalConcStep4.part4c_binary_gather_tree,
   SimpleOmega94.LocalConcStep4.part4d_cell_planting⟩
