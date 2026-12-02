-- Prove2me | solution 1 for CutwidthCircuitLB.corollary_4_2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:47:17.215973+00:00
-- url     : https://prove2.me/submissions/1a2794cd-bd3a-453d-b73c-4b44f5936df4

import Definitions.hex_40.hex_08.Def_CutwidthCircuitLB_DependsOn
import Definitions.hex_56.hex_26.Def_CutwidthCircuitLB_IsRectangleDisperser
import Definitions.hex_63.hex_70.Def_CutwidthCircuitLB_ROBP
import Definitions.hex_ba.hex_13.Def_CutwidthCircuitLB_ROBP_Accepts
import Definitions.hex_75.hex_e9.Def_CutwidthCircuitLB_ROBP_Computes
import Definitions.hex_32.hex_2e.Def_CutwidthCircuitLB_ROBP_IsAcceptingPath
import Definitions.hex_1b.hex_e8.Def_CutwidthCircuitLB_ROBP_IsConsistentSegment
import Definitions.hex_3f.hex_a3.Def_CutwidthCircuitLB_ROBP_PSet
import Definitions.hex_5b.hex_6a.Def_CutwidthCircuitLB_ROBP_QSet
import Definitions.hex_0c.hex_02.Def_CutwidthCircuitLB_ROBP_numEdges
import Definitions.hex_b7.hex_bc.Def_CutwidthCircuitLB_ROBP_past
import Definitions.hex_5f.hex_4d.Def_CutwidthCircuitLB_SumsetBalanced
import Definitions.hex_6b.hex_c4.Def_CutwidthCircuitLB_rect
import Mathlib
import Theorems.hex_93.hex_12.Thm_CutwidthCircuitLB_claim_2_1

namespace CutwidthCircuitLB.Dev22

open CutwidthCircuitLB

abbrev Arc {n : ℕ} (R : ROBP n) : Type := (t : Fin R.len) × Fin (R.edges t).length

def Rel {n : ℕ} (R : ROBP n) (K : ℝ) (x : Fin n → Bool) (a : Arc R) : Prop :=
  ((R.PSet a.1.castSucc ((R.edges a.1).get a.2).1).ncard : ℝ) < K ∧
  ((R.QSet a.1.succ ((R.edges a.1).get a.2).2.1).ncard : ℝ) < K ∧
  (fun j : {j // j ∈ R.past a.1.castSucc} => x j.1) ∈
    R.PSet a.1.castSucc ((R.edges a.1).get a.2).1 ∧
  (fun j : {j // j ∈ (R.past a.1.succ)ᶜ} => x j.1) ∈
    R.QSet a.1.succ ((R.edges a.1).get a.2).2.1 ∧
  ∀ j : Fin n, R.tag a.1 = some j → ((R.edges a.1).get a.2).2.2 = x j

theorem cons_mono {n : ℕ} (R : ROBP n) {a b a' b' : ℕ} (ha : a ≤ a') (hb : b' ≤ b)
    {vs : (i : Fin (R.len + 1)) → Fin (R.layerSize i)}
    {es : (t : Fin R.len) → Fin (R.edges t).length} {x : Fin n → Bool}
    (h : R.IsConsistentSegment a b vs es x) : R.IsConsistentSegment a' b' vs es x :=
  fun t h1 h2 => h t (ha.trans h1) (lt_of_lt_of_le h2 hb)

theorem card_le_of_rel {n : ℕ} (R : ROBP n) (K : ℝ) (acc : Finset (Fin n → Bool))
    (h : ∀ x ∈ acc, ∃ a, Rel R K x a) :
    (acc.card : ℝ) ≤ (R.numEdges : ℝ) * K ^ 2 := by
  classical
  have hsub : acc ⊆ (Finset.univ : Finset (Arc R)).biUnion
      (fun a => acc.filter (fun x => Rel R K x a)) := by
    intro x hx
    obtain ⟨a, ha⟩ := h x hx
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨a, hx, ha⟩
  have hfib : ∀ a : Arc R, ((acc.filter (fun x => Rel R K x a)).card : ℝ) ≤ K ^ 2 := by
    intro a
    obtain ⟨t, i⟩ := a
    rcases (acc.filter (fun x => Rel R K x ⟨t, i⟩)).eq_empty_or_nonempty with he | ⟨x0, hx0⟩
    · rw [he]; simp; positivity
    · obtain ⟨hP, hQ, -, -, -⟩ := (Finset.mem_filter.1 hx0).2
      have hPf := Set.toFinite (R.PSet t.castSucc ((R.edges t).get i).1)
      have hQf := Set.toFinite (R.QSet t.succ ((R.edges t).get i).2.1)
      have hcard : (acc.filter (fun x => Rel R K x ⟨t, i⟩)).card ≤
          hPf.toFinset.card * hQf.toFinset.card := by
        rw [← Finset.card_product]
        apply Finset.card_le_card_of_injOn
          (fun x => ((fun j : {j // j ∈ R.past t.castSucc} => x j.1),
            (fun j : {j // j ∈ (R.past t.succ)ᶜ} => x j.1)))
        · intro x hx
          have hx' := (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
          simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Set.Finite.mem_toFinset]
          exact ⟨hx'.2.2.1, hx'.2.2.2.1⟩
        · intro x hx y hy hxy
          have hx' := (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
          have hy' := (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).2
          obtain ⟨h1, h2⟩ := Prod.mk.inj hxy
          funext k
          by_cases hk1 : k ∈ R.past t.castSucc
          · exact congrFun h1 ⟨k, hk1⟩
          · by_cases hk2 : k ∈ R.past t.succ
            · have htag : R.tag t = some k := by
                have hk1' := hk1
                simp only [ROBP.past, Finset.mem_filter, Finset.mem_univ, true_and] at hk1' hk2
                obtain ⟨t', ht', htk⟩ := hk2
                have : t' = t := by
                  apply Fin.ext
                  by_contra hne
                  apply hk1'
                  refine ⟨t', ?_, htk⟩
                  simp only [Fin.val_succ] at ht'
                  simp only [Fin.val_castSucc]
                  omega
                subst this
                exact htk
              rw [← hx'.2.2.2.2 k htag, ← hy'.2.2.2.2 k htag]
            · exact congrFun h2 ⟨k, Finset.mem_compl.2 hk2⟩
      calc ((acc.filter (fun x => Rel R K x ⟨t, i⟩)).card : ℝ)
          ≤ ((hPf.toFinset.card * hQf.toFinset.card : ℕ) : ℝ) := by exact_mod_cast hcard
        _ = ((R.PSet t.castSucc ((R.edges t).get i).1).ncard : ℝ) *
            ((R.QSet t.succ ((R.edges t).get i).2.1).ncard : ℝ) := by
          rw [Set.ncard_eq_toFinset_card _ hPf, Set.ncard_eq_toFinset_card _ hQf]
          push_cast; ring
        _ ≤ K * K := mul_le_mul hP.le hQ.le (Nat.cast_nonneg _)
            ((Nat.cast_nonneg _).trans hP.le)
        _ = K ^ 2 := by ring
  calc (acc.card : ℝ)
      ≤ (((Finset.univ : Finset (Arc R)).biUnion
          (fun a => acc.filter (fun x => Rel R K x a))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ a : Arc R, ((acc.filter (fun x => Rel R K x a)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _a : Arc R, K ^ 2 := Finset.sum_le_sum (fun a _ => hfib a)
    _ = (R.numEdges : ℝ) * K ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_sigma]
        simp [ROBP.numEdges]

theorem past_last {n : ℕ} (R : ROBP n) : R.past (Fin.last R.len) = Finset.univ := by
  ext j
  simp only [ROBP.past, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  obtain ⟨t, ht, -⟩ := R.tag_unique j
  exact ⟨t, by rw [Fin.val_last]; exact t.isLt, ht⟩

theorem Q_last_le {n : ℕ} (R : ROBP n) (v : Fin (R.layerSize (Fin.last R.len))) :
    (R.QSet (Fin.last R.len) v).ncard ≤ 1 := by
  have : Subsingleton ({j // j ∈ (R.past (Fin.last R.len))ᶜ} → Bool) := by
    constructor
    intro f g
    funext j
    exfalso
    have h := Finset.mem_compl.1 j.2
    exact h (Finset.eq_univ_iff_forall.1 (past_last R) j.1)
  exact Set.ncard_le_one_of_subsingleton _

theorem rel_of_path {n : ℕ} (R : ROBP n) (K : ℝ) (x : Fin n → Bool)
    (vs : (i : Fin (R.len + 1)) → Fin (R.layerSize i))
    (es : (t : Fin R.len) → Fin (R.edges t).length)
    (hvs0 : vs 0 = R.start) (hvsl : vs (Fin.last R.len) = R.accept)
    (hc : R.IsConsistentSegment 0 R.len vs es x) (t : Fin R.len)
    (hP : ((R.PSet t.castSucc (vs t.castSucc)).ncard : ℝ) < K)
    (hQ : ((R.QSet t.succ (vs t.succ)).ncard : ℝ) < K) :
    Rel R K x ⟨t, es t⟩ := by
  obtain ⟨h1, h2, h3⟩ := hc t (Nat.zero_le _) t.isLt
  unfold Rel
  dsimp only
  rw [h1, h2]
  refine ⟨hP, hQ, ?_, ?_, h3⟩
  · exact ⟨x, fun j => rfl, vs, es, hvs0, rfl,
      cons_mono R (le_refl 0) (by simp) hc⟩
  · exact ⟨x, fun j => rfl, vs, es, rfl, hvsl,
      cons_mono R (by simp) (le_refl _) hc⟩

theorem exists_rel {n : ℕ} (R : ROBP n) (K : ℝ) (hK : 1 < K)
    (hR : ∀ (i : Fin (R.len + 1)) (v : Fin (R.layerSize i)),
      ¬ (K ≤ ((R.PSet i v).ncard : ℝ) ∧ K ≤ ((R.QSet i v).ncard : ℝ)))
    (hQ0 : K ≤ ((R.QSet 0 R.start).ncard : ℝ)) (x : Fin n → Bool) (hx : R.Accepts x) :
    ∃ a, Rel R K x a := by
  obtain ⟨vs, es, h0, hl, hc⟩ := hx
  by_contra hno
  have key : ∀ m (hm : m < R.len + 1),
      K ≤ ((R.QSet ⟨m, hm⟩ (vs ⟨m, hm⟩)).ncard : ℝ) := by
    intro m
    induction m with
    | zero =>
      intro hm
      have e : (⟨0, hm⟩ : Fin (R.len + 1)) = 0 := Fin.ext (by simp)
      rw [e, h0]
      exact hQ0
    | succ m ih =>
      intro hm
      have ih' := ih (by omega)
      by_contra hlt
      push_neg at hlt
      have hm' : m < R.len := by omega
      have hP : ((R.PSet (Fin.castSucc (⟨m, hm'⟩ : Fin R.len))
          (vs (Fin.castSucc (⟨m, hm'⟩ : Fin R.len)))).ncard : ℝ) < K := by
        have := hR (Fin.castSucc (⟨m, hm'⟩ : Fin R.len)) (vs (Fin.castSucc (⟨m, hm'⟩ : Fin R.len)))
        by_contra hge
        push_neg at hge
        exact this ⟨hge, ih'⟩
      exact hno ⟨⟨⟨m, hm'⟩, es ⟨m, hm'⟩⟩,
        rel_of_path R K x vs es h0 hl hc ⟨m, hm'⟩ hP hlt⟩
  have h1 : K ≤ ((R.QSet (Fin.last R.len) (vs (Fin.last R.len))).ncard : ℝ) :=
    key R.len (by omega)
  have h2 : ((R.QSet (Fin.last R.len) (vs (Fin.last R.len))).ncard : ℝ) ≤ 1 := by
    exact_mod_cast Q_last_le R (vs (Fin.last R.len))
  linarith

theorem lemma_2_2_pos {n : ℕ} (hn : 1 ≤ n) (R : ROBP n) (K : ℝ) (hK : 1 < K)
    (hR : ∀ (i : Fin (R.len + 1)) (v : Fin (R.layerSize i)),
      ¬ (K ≤ ((R.PSet i v).ncard : ℝ) ∧ K ≤ ((R.QSet i v).ncard : ℝ))) :
    (({x : Fin n → Bool | R.Accepts x}.ncard : ℕ) : ℝ) ≤ (R.numEdges : ℝ) * K ^ 2 := by
  classical
  have hfin : {x : Fin n → Bool | R.Accepts x}.Finite := Set.toFinite _
  by_cases hex : ∃ x, R.Accepts x
  swap
  · have : {x : Fin n → Bool | R.Accepts x} = ∅ := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h => hex ⟨x, h⟩
    rw [this]
    simp
    positivity
  have hne : (1 : ℝ) ≤ R.numEdges := by
    obtain ⟨x0, vs, es, -⟩ := hex
    obtain ⟨t0, -⟩ := R.tag_unique ⟨0, hn⟩
    have h1 : (R.edges t0).length ≤ R.numEdges :=
      Finset.single_le_sum (f := fun t => (R.edges t).length)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ t0)
    have h2 : 0 < (R.edges t0).length := (es t0).pos
    exact_mod_cast (h2.trans_le h1)
  have hK2 : K ≤ K ^ 2 := by nlinarith
  have hmul : K ^ 2 ≤ (R.numEdges : ℝ) * K ^ 2 := by
    have := mul_le_mul_of_nonneg_right hne (sq_nonneg K)
    linarith
  by_cases hQ0 : K ≤ ((R.QSet 0 R.start).ncard : ℝ)
  · rw [Set.ncard_eq_toFinset_card _ hfin]
    apply card_le_of_rel R K hfin.toFinset
    intro x hx
    exact exists_rel R K hK hR hQ0 x (by simpa using hx)
  · push_neg at hQ0
    have hinj : {x : Fin n → Bool | R.Accepts x}.ncard ≤ (R.QSet 0 R.start).ncard := by
      apply Set.ncard_le_ncard_of_injOn
        (fun x => (fun j : {j // j ∈ (R.past 0)ᶜ} => x j.1))
      · intro x hx
        obtain ⟨vs, es, h0, hl, hc⟩ := hx
        exact ⟨x, fun j => rfl, vs, es, h0, hl,
          cons_mono R (by simp) (le_refl _) hc⟩
      · intro x _ y _ hxy
        funext k
        exact congrFun hxy ⟨k, by simp [ROBP.past]⟩
    have : (({x : Fin n → Bool | R.Accepts x}.ncard : ℕ) : ℝ) ≤ ((R.QSet 0 R.start).ncard : ℝ) := by
      exact_mod_cast hinj
    linarith


end CutwidthCircuitLB.Dev22



namespace CutwidthCircuitLB.Dev42

open Filter

/-- The sumset property at a fixed `n`. -/
def Bal (c : ℝ) (n : ℕ) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ A B : Finset (Fin n → Bool),
    (n : ℝ) ^ c ≤ (A.card : ℝ) → (n : ℝ) ^ c ≤ (B.card : ℝ) →
      (3 / 8 : ℝ) ≤ 1 / ((A.card : ℝ) * B.card) *
          ∑ a ∈ A, ∑ b ∈ B, (if f (fun i => xor (a i) (b i)) then (1 : ℝ) else 0) ∧
        1 / ((A.card : ℝ) * B.card) *
          ∑ a ∈ A, ∑ b ∈ B, (if f (fun i => xor (a i) (b i)) then (1 : ℝ) else 0) ≤ 5 / 8

theorem eventually_pow (c : ℝ) : ∃ N : ℕ, ∀ n ≥ N, 8 * (n : ℝ) ^ (2 * c) ≤ 2 ^ n := by
  have h := (isLittleO_rpow_exp_pos_mul_atTop (2 * c) (Real.log_pos (by norm_num : (1:ℝ) < 2)))
  have h2 := h.bound (by norm_num : (0:ℝ) < 1 / 8)
  have h3 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h2
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h3.and (eventually_ge_atTop 1))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h4, h5⟩ := hN n hn
  have hnn : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
  have hp : 0 ≤ (n:ℝ) ^ (2 * c) := Real.rpow_nonneg hnn _
  have he : Real.exp (Real.log 2 * (n:ℝ)) = 2 ^ n := by
    rw [Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
  rw [Real.norm_of_nonneg hp, Real.norm_of_nonneg (Real.exp_pos _).le, he] at h4
  linarith

theorem part1 {n : ℕ} (c : ℝ) (f : (Fin n → Bool) → Bool) (hB : Bal c n f)
    (h : (n : ℝ) ^ c ≤ 2 ^ n) :
    (2 : ℝ) ^ n / 4 ≤ (({x | f x = true}.ncard : ℕ) : ℝ) := by
  classical
  have hcard : ((Finset.univ : Finset (Fin n → Bool)).card : ℝ) = 2 ^ n := by simp
  have h1 := (hB Finset.univ Finset.univ (by rw [hcard]; exact h) (by rw [hcard]; exact h)).1
  have hset : {x | f x = true} = ↑(Finset.univ.filter (fun x => f x = true)) := by
    ext x; simp
  have hm : ({x | f x = true}.ncard : ℕ) = (Finset.univ.filter (fun x => f x = true)).card := by
    rw [hset, Set.ncard_coe_finset]
  let e : (Fin n → Bool) → Equiv.Perm (Fin n → Bool) := fun b =>
    Function.Involutive.toPerm (fun a => fun i => xor (a i) (b i)) (by
      intro a; funext i; simp)
  have hinner : ∀ b : Fin n → Bool,
      ∑ a : Fin n → Bool, (if f (fun i => xor (a i) (b i)) then (1:ℝ) else 0)
        = (Finset.univ.filter (fun x => f x = true)).card := by
    intro b
    rw [Fintype.sum_equiv (e b) (fun a => if f (fun i => xor (a i) (b i)) then (1:ℝ) else 0)
      (fun a => if f a then (1:ℝ) else 0) (fun a => rfl)]
    rw [Finset.sum_boole]
  have hsum : ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
      (if f (fun i => xor (a i) (b i)) then (1:ℝ) else 0)
      = 2 ^ n * (({x | f x = true}.ncard : ℕ) : ℝ) := by
    rw [Finset.sum_comm]
    simp_rw [hinner]
    rw [hm]; simp
  rw [hsum, hcard] at h1
  have hpos : (0:ℝ) < 2 ^ n := by positivity
  have : (3/8 : ℝ) * (2 ^ n * 2 ^ n) ≤ 2 ^ n * (({x | f x = true}.ncard : ℕ) : ℝ) := by
    have := h1
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at this
    linarith
  nlinarith

theorem disp {n : ℕ} (c : ℝ) (f : (Fin n → Bool) → Bool) (hB : Bal c n f)
    (hpos : 0 < (n : ℝ) ^ c) : IsRectangleDisperser ((n : ℝ) ^ c) f := by
  classical
  intro U P Q hP hQ
  let eP : ({j // j ∈ U} → Bool) → (Fin n → Bool) := fun p j => if h : j ∈ U then p ⟨j, h⟩ else false
  let eQ : ({j // j ∈ Uᶜ} → Bool) → (Fin n → Bool) := fun q j =>
    if h : j ∈ Uᶜ then q ⟨j, h⟩ else false
  have eP_inj : Function.Injective eP := by
    intro p p' h; funext ⟨j, hj⟩
    have := congrFun h j
    simpa [eP, hj] using this
  have eQ_inj : Function.Injective eQ := by
    intro p p' h; funext ⟨j, hj⟩
    have := congrFun h j
    have hj' : j ∉ U := by simpa using hj
    simpa [eQ, hj, hj'] using this
  have hPf : P.Finite := Set.toFinite P
  have hQf : Q.Finite := Set.toFinite Q
  let A : Finset (Fin n → Bool) := hPf.toFinset.image eP
  let B : Finset (Fin n → Bool) := hQf.toFinset.image eQ
  have hA : A.card = P.ncard := by
    rw [Finset.card_image_of_injective _ eP_inj, Set.ncard_eq_toFinset_card P hPf]
  have hBc : B.card = Q.ncard := by
    rw [Finset.card_image_of_injective _ eQ_inj, Set.ncard_eq_toFinset_card Q hQf]
  have hAc : (n : ℝ) ^ c ≤ A.card := by rw [hA]; exact hP
  have hBc' : (n : ℝ) ^ c ≤ B.card := by rw [hBc]; exact hQ
  have key : ∀ a ∈ A, ∀ b ∈ B, (fun i => xor (a i) (b i)) ∈ rect U P Q := by
    intro a ha b hb
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hb
    have hp' : p ∈ P := hPf.mem_toFinset.1 hp
    have hq' : q ∈ Q := hQf.mem_toFinset.1 hq
    refine ⟨?_, ?_⟩
    · have : (fun j : {j // j ∈ U} => xor (eP p j.1) (eQ q j.1)) = p := by
        funext ⟨j, hj⟩; simp [eP, eQ, hj]
      show (fun j : {j // j ∈ U} => xor (eP p j.1) (eQ q j.1)) ∈ P
      rw [this]; exact hp'
    · have : (fun j : {j // j ∈ Uᶜ} => xor (eP p j.1) (eQ q j.1)) = q := by
        funext ⟨j, hj⟩
        have : j ∉ U := by simpa using hj
        simp [eP, eQ, hj, this]
      show (fun j : {j // j ∈ Uᶜ} => xor (eP p j.1) (eQ q j.1)) ∈ Q
      rw [this]; exact hq'
  obtain ⟨h1, h2⟩ := hB A B hAc hBc'
  have hApos : (0:ℝ) < A.card := lt_of_lt_of_le hpos hAc
  have hBpos : (0:ℝ) < B.card := lt_of_lt_of_le hpos hBc'
  constructor
  · by_contra hno
    push_neg at hno
    have hs : ∑ a ∈ A, ∑ b ∈ B, (if f (fun i => xor (a i) (b i)) then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero (fun a ha => Finset.sum_eq_zero (fun b hb => by
        have := hno _ (key a ha b hb)
        simp [this]))
    rw [hs] at h1; norm_num at h1
  · by_contra hno
    push_neg at hno
    have hs : ∑ a ∈ A, ∑ b ∈ B, (if f (fun i => xor (a i) (b i)) then (1 : ℝ) else 0)
        = (A.card : ℝ) * B.card := by
      have : ∀ a ∈ A, ∑ b ∈ B, (if f (fun i => xor (a i) (b i)) then (1 : ℝ) else 0)
          = (B.card : ℝ) := by
        intro a ha
        rw [Finset.sum_congr rfl (g := fun _ => (1:ℝ))]
        · simp
        · intro b hb
          have := hno _ (key a ha b hb)
          simp at this
          simp [this]
      rw [Finset.sum_congr rfl this]
      simp
    rw [hs] at h2
    have : 1 / ((A.card : ℝ) * B.card) * ((A.card : ℝ) * B.card) = 1 := by
      field_simp
    rw [this] at h2; norm_num at h2

/-- Invariance under coordinates the function does not depend on. -/
theorem invariant {n : ℕ} (f : (Fin n → Bool) → Bool) (J : Finset (Fin n))
    (hJ : ∀ j ∈ J, ¬ DependsOn f j) (s : Finset (Fin n)) (hs : s ⊆ J) :
    ∀ x y : Fin n → Bool, (∀ i, i ∉ s → x i = y i) → f x = f y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro x y h
    have : x = y := funext fun i => h i (by simp)
    rw [this]
  | insert a s ha ih =>
    intro x y h
    have haJ : a ∈ J := hs (Finset.mem_insert_self a s)
    have hs' : s ⊆ J := fun i hi => hs (Finset.mem_insert_of_mem hi)
    have hflip : f (Function.update y a (x a)) = f y := by
      by_cases hxy : x a = y a
      · rw [hxy]; simp
      · have hb : x a = !y a := by
          cases hx : x a <;> cases hy : y a <;> simp_all
        rw [hb]
        have := hJ a haJ
        unfold DependsOn at this
        push_neg at this
        exact this y
    rw [← hflip]
    apply ih hs'
    intro i hi
    by_cases hia : i = a
    · subst hia; simp
    · rw [Function.update_of_ne hia]
      exact h i (by simp [hia, hi])

theorem part3 {n : ℕ} (c : ℝ) (hc : 0 < c) (hn : 1 ≤ n) (f : (Fin n → Bool) → Bool)
    (hD : IsRectangleDisperser ((n : ℝ) ^ c) f)
    (hm : (2 : ℝ) ^ n / 4 ≤ (({x | f x = true}.ncard : ℕ) : ℝ))
    (hbig : 8 * (n : ℝ) ^ (2 * c) ≤ 2 ^ n) :
    (({j : Fin n | ¬ DependsOn f j}.ncard : ℕ) : ℝ) ≤ c * Real.logb 2 n + 1 := by
  classical
  by_contra hcon
  push_neg at hcon
  set J : Finset (Fin n) := Finset.univ.filter (fun j => ¬ DependsOn f j) with hJdef
  have hJset : {j : Fin n | ¬ DependsOn f j} = ↑J := by ext j; simp [hJdef]
  rw [hJset, Set.ncard_coe_finset] at hcon
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 ≤ c * Real.logb 2 n :=
    mul_nonneg hc.le (Real.logb_nonneg (by norm_num) hnR)
  set k : ℕ := ⌈c * Real.logb 2 n⌉₊ with hk
  have hk1 : (k : ℝ) < c * Real.logb 2 n + 1 := Nat.ceil_lt_add_one hlog
  have hk2 : c * Real.logb 2 n ≤ k := Nat.le_ceil _
  obtain ⟨J', hJ'J, hJ'c⟩ := Finset.exists_subset_card_eq (s := J) (n := k)
    (by exact_mod_cast (hk1.trans hcon).le)
  have hinv : ∀ x y : Fin n → Bool, (∀ i, i ∉ J' → x i = y i) → f x = f y :=
    invariant f J (fun j hj => by simpa [hJdef] using hj) J' hJ'J
  have hnpos : (0:ℝ) < n := by linarith
  have hT : (n : ℝ) ^ c = 2 ^ (c * Real.logb 2 n) := by
    rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hnpos]
  have hTlow : (n : ℝ) ^ c ≤ 2 ^ k := by
    rw [hT, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hk2
  have hTup : (2:ℝ) ^ k ≤ 2 * (n : ℝ) ^ c := by
    rw [hT, ← Real.rpow_natCast]
    calc (2:ℝ) ^ (k:ℝ) ≤ 2 ^ (c * Real.logb 2 n + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hk1.le
      _ = 2 * 2 ^ (c * Real.logb 2 n) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
  have htpos : (0:ℝ) < (n : ℝ) ^ c := Real.rpow_pos_of_pos hnpos c
  have hsq : (n : ℝ) ^ (2 * c) = ((n : ℝ) ^ c) ^ 2 := by
    rw [mul_comm, Real.rpow_mul hnpos.le]; norm_cast
  -- the extension by zero on J'ᶜ
  let ext0 : ({j // j ∈ J'ᶜ} → Bool) → (Fin n → Bool) := fun q j =>
    if h : j ∈ J'ᶜ then q ⟨j, h⟩ else false
  let Q' : Finset ({j // j ∈ J'ᶜ} → Bool) := Finset.univ.filter (fun q => f (ext0 q) = true)
  let M : Finset (Fin n → Bool) := Finset.univ.filter (fun x => f x = true)
  have hMc : (M.card : ℝ) = (({x | f x = true}.ncard : ℕ) : ℝ) := by
    have : {x | f x = true} = (↑M : Set (Fin n → Bool)) := by ext x; simp [M]
    rw [this, Set.ncard_coe_finset]
  have hMle : M.card ≤ 2 ^ k * Q'.card := by
    have : M.card ≤ ((Finset.univ : Finset ({j // j ∈ J'} → Bool)) ×ˢ Q').card := by
      apply Finset.card_le_card_of_injOn
        (fun x => ((fun j : {j // j ∈ J'} => x j.1), (fun j : {j // j ∈ J'ᶜ} => x j.1)))
      · intro x hx
        have hx' : f x = true := by simpa [M] using hx
        rw [Finset.mem_coe, Finset.mem_product]
        refine ⟨Finset.mem_univ _, ?_⟩
        simp only [Q', Finset.mem_filter, Finset.mem_univ, true_and]
        have hh : f (ext0 (fun j : {j // j ∈ J'ᶜ} => x j.1)) = f x := by
          apply hinv
          intro i hi
          have : i ∈ J'ᶜ := by simpa using hi
          simp [ext0, hi]
        rw [hh]; exact hx'
      · intro x _ y _ hxy
        simp only [Prod.mk.injEq] at hxy
        funext i
        by_cases hi : i ∈ J'
        · exact congrFun hxy.1 ⟨i, hi⟩
        · exact congrFun hxy.2 ⟨i, by simpa using hi⟩
    simpa [Finset.card_product, hJ'c] using this
  have hMleR : (M.card : ℝ) ≤ 2 ^ k * Q'.card := by exact_mod_cast hMle
  have hQge : (n : ℝ) ^ c ≤ Q'.card := by
    by_contra hlt
    push_neg at hlt
    have hQ0 : (0:ℝ) ≤ Q'.card := Nat.cast_nonneg _
    rw [hMc] at hMleR
    rw [hsq] at hbig
    have h1 : (2:ℝ) ^ k * Q'.card ≤ 2 * (n : ℝ) ^ c * Q'.card :=
      mul_le_mul_of_nonneg_right hTup hQ0
    nlinarith
  have hPc : (n : ℝ) ^ c ≤ ((Set.univ : Set ({j // j ∈ J'} → Bool)).ncard : ℝ) := by
    rw [Set.ncard_univ]
    have : Nat.card ({j // j ∈ J'} → Bool) = 2 ^ k := by
      rw [Nat.card_eq_fintype_card]; simp [hJ'c]
    rw [this]; exact_mod_cast hTlow
  have hQc : (n : ℝ) ^ c ≤ (((↑Q' : Set ({j // j ∈ J'ᶜ} → Bool)).ncard : ℕ) : ℝ) := by
    rw [Set.ncard_coe_finset]; exact hQge
  obtain ⟨_, x, hx, hfx⟩ := hD J' Set.univ (↑Q') hPc hQc
  obtain ⟨_, hxQ⟩ := hx
  have hq : f (ext0 (fun j : {j // j ∈ J'ᶜ} => x j.1)) = true := by
    simpa [Q'] using hxQ
  have : f x = f (ext0 (fun j : {j // j ∈ J'ᶜ} => x j.1)) := by
    apply hinv
    intro i hi
    have : i ∈ J'ᶜ := by simpa using hi
    simp [ext0, hi]
  rw [hq] at this
  rw [this] at hfx
  exact absurd hfx (by simp)

end CutwidthCircuitLB.Dev42

namespace CutwidthCircuitLB

theorem chk_corollary_4_2 (c : ℝ) (hc : 1 < c) (F : (n : ℕ) → (Fin n → Bool) → Bool)
    (hF : SumsetBalanced c F) :
    ∃ N : ℕ, ∀ n ≥ N,
      (2 : ℝ) ^ ((n : ℝ) - 2) ≤ (({x : Fin n → Bool | F n x = true}.ncard : ℕ) : ℝ) ∧
      IsRectangleDisperser ((n : ℝ) ^ c) (F n) ∧
      (({j : Fin n | ¬ DependsOn (F n) j}.ncard : ℕ) : ℝ) ≤ c * Real.logb 2 n + 1 ∧
      ∀ R : ROBP n, R.Computes (F n) →
        (2 : ℝ) ^ ((n : ℝ) - 2) / (n : ℝ) ^ (2 * c) ≤ (R.numEdges : ℝ) := by
  obtain ⟨N0, hN0⟩ := hF
  obtain ⟨N1, hN1⟩ := Dev42.eventually_pow c
  refine ⟨max (max N0 N1) 2, fun n hn => ?_⟩
  have hn0 : n ≥ N0 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn1 : n ≥ N1 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hbig := hN1 n hn1
  have hBal : Dev42.Bal c n (F n) := fun A B h1 h2 => hN0 n hn0 A B h1 h2
  have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn2
  have hnpos : (0:ℝ) < n := by linarith
  have hsq : (n : ℝ) ^ (2 * c) = ((n : ℝ) ^ c) ^ 2 := by
    rw [mul_comm, Real.rpow_mul hnpos.le]; norm_cast
  have htpos : (0:ℝ) < (n : ℝ) ^ c := Real.rpow_pos_of_pos hnpos c
  have hle : (n : ℝ) ^ c ≤ 2 ^ n := by
    rw [hsq] at hbig
    have h1 : (1:ℝ) ≤ (n : ℝ) ^ c := Real.one_le_rpow (by linarith) (by linarith)
    nlinarith
  have hp1 := Dev42.part1 c (F n) hBal hle
  have hp1' : (2 : ℝ) ^ ((n : ℝ) - 2) ≤ (({x : Fin n → Bool | F n x = true}.ncard : ℕ) : ℝ) := by
    have : (2 : ℝ) ^ ((n : ℝ) - 2) = 2 ^ n / 4 := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_natCast]; norm_num
    rw [this]; exact hp1
  have hD := Dev42.disp c (F n) hBal htpos
  refine ⟨hp1', hD, Dev42.part3 c (by linarith) (by omega) (F n) hD hp1 hbig, ?_⟩
  intro R hR
  have hK : 1 < (n : ℝ) ^ c := Real.one_lt_rpow (by linarith) (by linarith)
  have hmain := Dev22.lemma_2_2_pos (by omega) R ((n : ℝ) ^ c) hK (by
    rintro i v ⟨h1, h2⟩
    obtain ⟨_, x, hx, hfx⟩ := hD (R.past i) (R.PSet i v) (R.QSet i v) h1 h2
    have := claim_2_1 R (F n) hR i v x hx
    rw [this] at hfx
    exact absurd hfx (by simp))
  have hset : {x : Fin n → Bool | R.Accepts x} = {x : Fin n → Bool | F n x = true} := by
    ext x; exact hR x
  rw [hset] at hmain
  rw [hsq, div_le_iff₀ (by positivity)]
  linarith
end CutwidthCircuitLB



theorem solution : type_of% @CutwidthCircuitLB.chk_corollary_4_2 := @CutwidthCircuitLB.chk_corollary_4_2
