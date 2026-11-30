-- Prove2me | solution 1 for AMPLowDeg.RankOne.leaf_removal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:53:28.080282+00:00
-- url     : https://prove2.me/submissions/231ff574-9760-4163-a4f2-1adb067f87bb

import Mathlib
import Definitions.hex_40.hex_4c.Def_AMPLowDeg_RankOne_Lib
import Theorems.hex_9d.hex_10.Thm_AMPLowDeg_RankOne_fcum_hasDerivAt
import Theorems.hex_20.hex_7c.Thm_AMPLowDeg_RankOne_post_regular
import Theorems.hex_aa.hex_7e.Thm_AMPLowDeg_RankOne_fcum_map

open MeasureTheory ProbabilityTheory
open Classical

namespace AMPLD_FAB
open AMPLowDeg.RankOne

theorem fcum_congr {ι : Type*} [DecidableEq ι] (m m' : Finset ι → ℝ) (S : Finset ι)
    (h : ∀ A ⊆ S, m A = m' A) : fcum m S = fcum m' S := by
  unfold fcum
  refine Finset.sum_congr rfl fun P _ => ?_
  congr 1
  exact Finset.prod_congr rfl fun A hA => h A (P.le hA)

theorem prod_parts_ite {ι : Type*} [DecidableEq ι] (S : Finset ι) (P : Finpartition S) (a : ι)
    (ha : a ∈ S) (x : ℝ) : ∏ B ∈ P.parts, (if a ∈ B then x else 1) = x := by
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  have : (P.parts.filter (fun B => a ∈ B)) = {P.part a} := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hB, haB⟩
      exact (P.part_eq_of_mem hB haB).symm
    · rintro rfl
      exact ⟨P.part_mem.2 ha, P.mem_part_self.2 ha⟩
  rw [this, Finset.card_singleton, pow_one]

theorem fcum_factor {ι : Type*} [DecidableEq ι] (m m' : Finset ι → ℝ) (T : Finset ι) (a : ι)
    (ha : a ∈ T) (x : ℝ) (h : ∀ B ⊆ T, m B = (if a ∈ B then x else 1) * m' B) :
    fcum m T = x * fcum m' T := by
  unfold fcum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Finset.prod_congr rfl fun B hB => h B (P.le hB), Finset.prod_mul_distrib,
    prod_parts_ite T P a ha x]
  ring

def ov {n : ℕ} (r : Fin n) (α : Edge n → ℕ) (j : CumIdx α) (i : Fin n) : ℕ :=
  match j with
  | none => if r = i then 1 else 0
  | some ⟨e, _⟩ => incid e i

theorem occ_eq {n : ℕ} (r : Fin n) (α : Edge n → ℕ) (A : Finset (CumIdx α)) (i : Fin n) :
    occ r α A i = ∑ j ∈ A, ov r α j i := rfl

theorem prod_cumVars {n : ℕ} (r : Fin n) (α : Edge n → ℕ) (A : Finset (CumIdx α))
    (θ : Fin n → ℝ) : ∏ j ∈ A, cumVars r α j θ = ∏ i, θ i ^ occ r α A i := by
  simp_rw [occ_eq, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => ?_
  rcases j with _ | ⟨e, k⟩
  · simp [ov, cumVars, pow_ite, Finset.prod_ite_eq]
  · simp only [ov, cumVars, edgeVar, incid, pow_add]
    rw [Finset.prod_mul_distrib]
    simp [pow_ite, Finset.prod_ite_eq]

theorem moment_eq (π : Measure ℝ) [IsProbabilityMeasure π] {n : ℕ} (s : ℝ) (hs : 0 < s)
    (r : Fin n) (α : Edge n → ℕ) (h : Fin n → ℝ) (A : Finset (CumIdx α)) :
    ∫ θ, ∏ j ∈ A, cumVars r α j θ ∂(Measure.pi fun i => post π s (h i)) =
      ∏ i, muPost π s (occ r α A i) (h i) := by
  simp_rw [prod_cumVars]
  exact (post_regular π s hs).2.2.2.2.2 n (occ r α A) h

theorem ccum_fcum (π : Measure ℝ) [IsProbabilityMeasure π] {n : ℕ} (s : ℝ) (hs : 0 < s)
    (r : Fin n) (α : Edge n → ℕ) (h : Fin n → ℝ) :
    Ccum π s r α h = fcum (fun B => ∏ i, muPost π s (occ r α B i) (h i)) Finset.univ := by
  unfold Ccum cum fcum
  refine Finset.sum_congr rfl fun P _ => ?_
  congr 1
  exact Finset.prod_congr rfl fun A _ => moment_eq π s hs r α h A

theorem upd_le {n : ℕ} (α : Edge n → ℕ) (e0 : Edge n) (e : Edge n) :
    Function.update α e0 (α e0 - 1) e ≤ α e := by
  rw [Function.update_apply]
  split_ifs with h
  · subst h; omega
  · exact le_rfl

def iota {n : ℕ} (α : Edge n → ℕ) (e0 : Edge n) :
    CumIdx (Function.update α e0 (α e0 - 1)) → CumIdx α
  | none => none
  | some ⟨e, k⟩ => some ⟨e, Fin.castLE (upd_le α e0 e) k⟩

theorem iota_inj {n : ℕ} (α : Edge n → ℕ) (e0 : Edge n) : Function.Injective (iota α e0) := by
  intro x y hxy
  rcases x with _ | ⟨e, k⟩ <;> rcases y with _ | ⟨e', k'⟩ <;> simp [iota] at hxy ⊢
  obtain ⟨rfl, h2⟩ := hxy
  refine ⟨rfl, ?_⟩
  rw [heq_iff_eq] at h2 ⊢
  exact Fin.castLE_injective _ h2

def iotaE {n : ℕ} (α : Edge n → ℕ) (e0 : Edge n) :
    CumIdx (Function.update α e0 (α e0 - 1)) ↪ CumIdx α := ⟨iota α e0, iota_inj α e0⟩

theorem cumVars_iota {n : ℕ} (r : Fin n) (α : Edge n → ℕ) (e0 : Edge n)
    (j : CumIdx (Function.update α e0 (α e0 - 1))) :
    cumVars r α (iota α e0 j) = cumVars r (Function.update α e0 (α e0 - 1)) j := by
  rcases j with _ | ⟨e, k⟩ <;> rfl

theorem univ_eq {n : ℕ} (α : Edge n → ℕ) (e0 : Edge n) (hpos : 0 < α e0) :
    (Finset.univ : Finset (CumIdx α)) =
      insert (some ⟨e0, ⟨α e0 - 1, by omega⟩⟩) (Finset.univ.map (iotaE α e0)) := by
  ext j
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, true_and, true_iff]
  rcases j with _ | ⟨e, k⟩
  · exact Or.inr ⟨none, rfl⟩
  · by_cases he : e = e0
    · subst he
      by_cases hk : k.val = α e - 1
      · left; congr; ext; simp [hk]
      · right
        refine ⟨some ⟨e, ⟨k.val, ?_⟩⟩, ?_⟩
        · rw [Function.update_self]; omega
        · rfl
    · right
      refine ⟨some ⟨e, ⟨k.val, ?_⟩⟩, ?_⟩
      · rw [Function.update_of_ne he]; exact k.2
      · rfl

theorem j0_not_mem {n : ℕ} (α : Edge n → ℕ) (e0 : Edge n) (hpos : 0 < α e0) :
    (some ⟨e0, ⟨α e0 - 1, by omega⟩⟩ : CumIdx α) ∉ Finset.univ.map (iotaE α e0) := by
  simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists]
  intro x hx
  rcases x with _ | ⟨e, k⟩
  · simp [iotaE, iota] at hx
  · simp only [iotaE, iota, Function.Embedding.coeFn_mk, Option.some.injEq] at hx
    rw [Sigma.mk.inj_iff] at hx
    obtain ⟨rfl, h2⟩ := hx
    have h3 := congrArg Fin.val (eq_of_heq h2)
    have hk : (k : ℕ) < α e - 1 := lt_of_lt_of_eq k.2 (Function.update_self _ _ _)
    simp at h3
    omega

theorem incid_mkEdge {n : ℕ} (v w i : Fin n) :
    incid (mkEdge v w) i = (if v = i then 1 else 0) + (if w = i then 1 else 0) := by
  unfold incid mkEdge
  split_ifs <;> simp_all <;> omega

theorem split3 {n : ℕ} (v w : Fin n) (hvw : v ≠ w) (f : Fin n → ℝ) :
    ∏ i, f i = f v * f w * ∏ i ∈ (Finset.univ.erase v).erase w, f i := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ v),
    ← Finset.mul_prod_erase (Finset.univ.erase v) f
      (Finset.mem_erase.2 ⟨hvw.symm, Finset.mem_univ w⟩)]
  ring

end AMPLD_FAB

open AMPLowDeg.RankOne AMPLD_FAB

theorem solution (π : Measure ℝ) [IsProbabilityMeasure π] (n : ℕ) (r : Fin n) (s : ℝ)
    (hs : 0 < s) (α : Edge n → ℕ) (v w : Fin n) (hv : v ≠ r) (hdeg : deg α v = 1)
    (hvw : 0 < α (mkEdge v w)) (h : Fin n → ℝ) :
    ∃ d : ℝ, HasDerivAt (fun t : ℝ => Ccum π s r
        (Function.update α (mkEdge v w) (α (mkEdge v w) - 1)) (Function.update h w t)) d (h w) ∧
      Ccum π s r α h = eta π s (h v) * d := by
  set e0 := mkEdge v w with he0
  have hreg := post_regular π s hs
  have mu0 : ∀ x, muPost π s 0 x = 1 := by
    intro x
    haveI := hreg.1 x
    simp [muPost]
  -- degree bookkeeping
  have hsingle : α e0 * incid e0 v ≤ deg α v :=
    Finset.single_le_sum (f := fun e => α e * incid e v) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ e0)
  have hvw' : v ≠ w := by
    intro hvw0
    rw [incid_mkEdge, ← hvw0] at hsingle
    simp at hsingle
    omega
  have hinc_v : incid e0 v = 1 := by rw [incid_mkEdge]; simp [hvw', Ne.symm hvw']
  have ha1 : α e0 = 1 := by rw [hinc_v, hdeg] at hsingle; omega
  have hother : ∀ e, e ≠ e0 → 0 < α e → incid e v = 0 := by
    intro e he hpos
    have hsum := hdeg
    unfold deg at hsum
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e0), ha1, hinc_v] at hsum
    have h0 : ∑ x ∈ Finset.univ.erase e0, α x * incid x v = 0 := by omega
    rw [Finset.sum_eq_zero_iff] at h0
    have := h0 e (Finset.mem_erase.2 ⟨he, Finset.mem_univ e⟩)
    rcases Nat.mul_eq_zero.1 this with h1 | h1
    · omega
    · exact h1
  set α' := Function.update α e0 (α e0 - 1) with hα'
  set j0 : CumIdx α := some ⟨e0, ⟨α e0 - 1, by omega⟩⟩ with hj0
  set S : Finset (CumIdx α) := Finset.univ.map (iotaE α e0) with hS
  have hj0S : j0 ∉ S := j0_not_mem α e0 hvw
  have huniv : (Finset.univ : Finset (CumIdx α)) = insert j0 S := univ_eq α e0 hvw
  -- occurrence facts
  have hov_j0 : ∀ i, ov r α j0 i = incid e0 i := fun i => rfl
  have hov_v : ∀ j : CumIdx α, j ≠ j0 → ov r α j v = 0 := by
    intro j hj
    rcases j with _ | ⟨e, k⟩
    · simp [ov, Ne.symm hv]
    · show incid e v = 0
      by_cases he : e = e0
      · subst he
        exfalso; apply hj
        rw [hj0]; congr; ext; simp; omega
      · exact hother e he (by have := k.2; omega)
  have hocc_v : ∀ B : Finset (CumIdx α), occ r α B v = if j0 ∈ B then 1 else 0 := by
    intro B
    rw [occ_eq]
    rw [Finset.sum_congr rfl (g := fun j => if j = j0 then 1 else 0) (fun j _ => by
      split_ifs with hj
      · subst hj; rw [hov_j0, hinc_v]
      · exact hov_v j hj)]
    rw [Finset.sum_ite_eq']
  set U := (Finset.univ.erase v).erase w with hU
  have hUi : ∀ i ∈ U, i ≠ v ∧ i ≠ w := by
    intro i hi
    rw [hU, Finset.mem_erase, Finset.mem_erase] at hi
    exact ⟨hi.2.1, hi.1⟩
  have hinc0 : ∀ i ∈ U, incid e0 i = 0 := by
    intro i hi
    obtain ⟨h1, h2⟩ := hUi i hi
    rw [incid_mkEdge]; simp [Ne.symm h1, Ne.symm h2]
  have hinc_w : incid e0 w = 1 := by rw [incid_mkEdge]; simp [hvw', Ne.symm hvw']
  -- the modified moments
  let mt : ℝ → Finset (CumIdx α) → ℝ := fun t A =>
    (∏ i ∈ U, muPost π s (occ r α A i) (h i)) * muPost π s (occ r α A w) t
  have hd : ∀ A ⊆ S, HasDerivAt (fun t => mt t A)
      (mt (h w) (insert j0 A) - mt (h w) {j0} * mt (h w) A) (h w) := by
    intro A hA
    have hj0A : j0 ∉ A := fun hh => hj0S (hA hh)
    have hins : ∀ i, occ r α (insert j0 A) i = occ r α A i + incid e0 i := by
      intro i
      rw [occ_eq, occ_eq, Finset.sum_insert hj0A, hov_j0, add_comm]
    have hsing : ∀ i, occ r α {j0} i = incid e0 i := by
      intro i; rw [occ_eq, Finset.sum_singleton, hov_j0]
    have e1 : mt (h w) (insert j0 A) =
        (∏ i ∈ U, muPost π s (occ r α A i) (h i)) * muPost π s (occ r α A w + 1) (h w) := by
      simp only [mt, hins, hinc_w]
      congr 1
      exact Finset.prod_congr rfl fun i hi => by rw [hinc0 i hi, add_zero]
    have e2 : mt (h w) {j0} = muPost π s 1 (h w) := by
      simp only [mt, hsing, hinc_w]
      rw [Finset.prod_congr rfl fun i hi => by rw [hinc0 i hi, mu0], Finset.prod_const_one,
        one_mul]
    rw [e1, e2]
    have := (hreg.2.2.1 (occ r α A w) (h w)).const_mul
      (∏ i ∈ U, muPost π s (occ r α A i) (h i))
    show HasDerivAt (fun t => (∏ i ∈ U, muPost π s (occ r α A i) (h i)) *
      muPost π s (occ r α A w) t) _ (h w)
    refine this.congr_deriv ?_
    show _ = _ - _ * ((∏ i ∈ U, muPost π s (occ r α A i) (h i)) * muPost π s (occ r α A w) (h w))
    ring
  have hSne : S.Nonempty := ⟨none, by rw [hS]; exact Finset.mem_map.2 ⟨none, Finset.mem_univ _, rfl⟩⟩
  have key := fcum_hasDerivAt mt (h w) j0 S hj0S hSne hd
  refine ⟨fcum (mt (h w)) (insert j0 S), ?_, ?_⟩
  · -- the derivative statement
    have hfun : (fun t : ℝ => Ccum π s r α' (Function.update h w t)) =
        fun t => fcum (mt t) S := by
      funext t
      unfold Ccum cum
      have : (∑ P : Finpartition (Finset.univ : Finset (CumIdx α')), cumCoeff P.parts.card *
          ∏ A ∈ P.parts, ∫ θ, ∏ j ∈ A, cumVars r α' j θ
            ∂(Measure.pi fun i => post π s (Function.update h w t i))) =
          fcum (fun B => ∏ i, muPost π s (occ r α B i) (Function.update h w t i))
            (Finset.univ.map (iotaE α e0)) := by
        rw [fcum_map]
        unfold fcum
        refine Finset.sum_congr rfl fun P _ => ?_
        congr 1
        refine Finset.prod_congr rfl fun A _ => ?_
        beta_reduce
        rw [← moment_eq π s hs r α (Function.update h w t) (A.map (iotaE α e0))]
        congr 1
        funext θ
        rw [Finset.prod_map]
        exact Finset.prod_congr rfl fun j _ => (congrFun (cumVars_iota r α e0 j) θ).symm
      rw [this]
      apply fcum_congr
      intro A hA
      have hj0A : j0 ∉ A := fun hh => hj0S (hA hh)
      rw [split3 v w hvw', hocc_v, if_neg hj0A, mu0, one_mul]
      simp only [mt, Function.update_self]
      rw [mul_comm]
      congr 1
      exact Finset.prod_congr rfl fun i hi => by
        rw [Function.update_of_ne (hUi i hi).2]
    rw [hfun]
    exact key
  · rw [ccum_fcum π s hs r α h, huniv]
    apply fcum_factor _ _ _ j0 (Finset.mem_insert_self _ _)
    intro B _
    rw [split3 v w hvw', hocc_v]
    simp only [mt]
    split_ifs
    · rw [← hreg.2.2.2.2.1]; ring
    · rw [mu0]; ring
