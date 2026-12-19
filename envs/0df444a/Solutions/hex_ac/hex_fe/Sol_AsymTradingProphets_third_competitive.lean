-- Prove2me | solution 1 for AsymTradingProphets.third_competitive
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:41:47.986654+00:00
-- url     : https://prove2.me/submissions/f7f3dc6d-6ad1-4671-9852-45a792fed894

import Mathlib
import Definitions.hex_5b.hex_45.Def_AsymTradingProphets_Model
set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open Classical

namespace AsymTradingProphets
namespace Third

/-! ### Runs, step by step -/

lemma runFrom_append (B : ℕ) (π : Policy) (I0 : ℕ) (l : List PriceTuple) (p : PriceTuple) :
    runFrom B π I0 (l ++ [p]) = step B π (runFrom B π I0 l) p := by
  simp [runFrom, List.foldl_append]

lemma runFrom_hist (B : ℕ) (π : Policy) (I0 : ℕ) (l : List PriceTuple) :
    (runFrom B π I0 l).hist = l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l p ih => rw [runFrom_append]; simp [step, ih]

lemma take_succ_ofFn {α : Type*} {T : ℕ} (x : Fin T → α) (k : ℕ) (hk : k < T) :
    (List.ofFn x).take (k + 1) = (List.ofFn x).take k ++ [x ⟨k, hk⟩] := by
  rw [List.take_add_one]
  congr
  simp [hk]

/-- state after the first `k` requests -/
noncomputable def st (B : ℕ) (π : Policy) (I0 : ℕ) {T : ℕ} (x : Fin T → PriceTuple) (k : ℕ) :
    RunState := runFrom B π I0 ((List.ofFn x).take k)

lemma st_zero (B : ℕ) (π : Policy) (I0 : ℕ) {T : ℕ} (x : Fin T → PriceTuple) :
    st B π I0 x 0 = ⟨[], I0, 0⟩ := by
  simp [st, runFrom]

lemma st_succ (B : ℕ) (π : Policy) (I0 : ℕ) {T : ℕ} (x : Fin T → PriceTuple) (k : ℕ)
    (hk : k < T) : st B π I0 x (k + 1) = step B π (st B π I0 x k) (x ⟨k, hk⟩) := by
  simp only [st]; rw [take_succ_ofFn x k hk, runFrom_append]

lemma st_hist (B : ℕ) (π : Policy) (I0 : ℕ) {T : ℕ} (x : Fin T → PriceTuple) (k : ℕ) :
    (st B π I0 x k).hist = (List.ofFn x).take k := runFrom_hist _ _ _ _

lemma runFrom_eq_st (B : ℕ) (π : Policy) (I0 : ℕ) {T : ℕ} (x : Fin T → PriceTuple) :
    runFrom B π I0 (List.ofFn x) = st B π I0 x T := by
  simp only [st]; congr; simp

/-- if the policy plays action `α k` at step `k`, the state evolves by `applyAction` -/
lemma st_succ_of_act (B : ℕ) (π : Policy) (I0 : ℕ) {T : ℕ} (x : Fin T → PriceTuple) (k : ℕ)
    (hk : k < T) (a : Action)
    (ha : π ((List.ofFn x).take k ++ [x ⟨k, hk⟩]) (st B π I0 x k).inv = a) :
    (st B π I0 x (k + 1)).inv =
        (applyAction B (x ⟨k, hk⟩) a (st B π I0 x k).inv (st B π I0 x k).profit).1 ∧
    (st B π I0 x (k + 1)).profit =
        (applyAction B (x ⟨k, hk⟩) a (st B π I0 x k).inv (st B π I0 x k).profit).2 := by
  rw [st_succ B π I0 x k hk]
  simp only [step, st_hist, ha]
  exact ⟨trivial, trivial⟩

lemma openLoop_apply {T : ℕ} (a : Fin T → Action) (x : Fin T → PriceTuple) (k : ℕ) (hk : k < T)
    (n : ℕ) : openLoop a ((List.ofFn x).take k ++ [x ⟨k, hk⟩]) n = a ⟨k, hk⟩ := by
  have hl : ((List.ofFn x).take k ++ [x ⟨k, hk⟩]).length - 1 = k := by
    simp; omega
  simp only [openLoop, hl, hk, dite_true]

/-! ### Measurability of `applyAction` -/

instance : MeasurableSpace Action := ⊤
instance : DiscreteMeasurableSpace Action := ⟨fun _ => trivial⟩

lemma measurableSet_ne_top : MeasurableSet {b : WithTop ℝ | b ≠ ⊤} :=
  (measurableSet_singleton ⊤).compl

lemma measurable_applyAction (B : ℕ) (a : Action) :
    Measurable (fun q : PriceTuple × ℕ × ℝ => applyAction B q.1 a q.2.1 q.2.2) := by
  cases a with
  | buy =>
    simp only [applyAction]
    refine Measurable.ite ?_ ?_ ?_
    · refine MeasurableSet.inter ?_ ?_
      · exact measurable_snd.fst (measurableSet_Iio (a := B))
      · exact measurable_fst.fst measurableSet_ne_top
    · exact (measurable_snd.fst.add_const 1).prodMk
        (measurable_snd.snd.sub ((WithTop.measurable_untopD 0).comp measurable_fst.fst))
    · exact measurable_snd.fst.prodMk measurable_snd.snd
  | sell =>
    simp only [applyAction]
    refine Measurable.ite ?_ ?_ ?_
    · exact measurable_snd.fst (measurableSet_Ioi (a := 0))
    · exact (measurable_snd.fst.sub_const 1).prodMk (measurable_snd.snd.add measurable_fst.snd)
    · exact measurable_snd.fst.prodMk measurable_snd.snd
  | skip =>
    simp only [applyAction]
    exact measurable_snd.fst.prodMk measurable_snd.snd

lemma measurable_applyAction' {Ω : Type*} [MeasurableSpace Ω] (B : ℕ) (P : Ω → PriceTuple)
    (A : Ω → Action) (N : Ω → ℕ) (R : Ω → ℝ) (hP : Measurable P) (hA : Measurable A)
    (hN : Measurable N) (hR : Measurable R) :
    Measurable (fun ω => applyAction B (P ω) (A ω) (N ω) (R ω)) := by
  have : (fun ω => applyAction B (P ω) (A ω) (N ω) (R ω)) =
      (fun q : (PriceTuple × ℕ × ℝ) × Action => applyAction B q.1.1 q.2 q.1.2.1 q.1.2.2) ∘
        (fun ω => ((P ω, N ω, R ω), A ω)) := rfl
  rw [this]
  refine Measurable.comp ?_ ((hP.prodMk (hN.prodMk hR)).prodMk hA)
  exact measurable_from_prod_countable_left (fun a => measurable_applyAction B a)


/-! ### Unit capacity runs: per-step trades -/

section Traj
variable {T : ℕ}

/-- ℕ-indexed extension of a `Fin T`-indexed real sequence by `0` -/
noncomputable def ext (f : Fin T → ℝ) (i : ℕ) : ℝ := if h : i < T then f ⟨i, h⟩ else 0

lemma sum_ext (f : Fin T → ℝ) : ∑ i ∈ Finset.range T, ext f i = ∑ i, f i := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp [ext]

/-- a generic unit-capacity step from inventory `n ≤ 1` -/
lemma applyAction_one (p : PriceTuple) (a : Action) (n : ℕ) (r : ℝ) (hn : n ≤ 1) :
    (applyAction 1 p a n r).1 ≤ 1 ∧
    ((applyAction 1 p a n r).1 : ℝ) = n - (if a = .sell ∧ 0 < n then 1 else 0) +
        (if a = .buy ∧ n < 1 ∧ p.1 ≠ ⊤ then 1 else 0) ∧
    (applyAction 1 p a n r).2 = r + (if a = .sell ∧ 0 < n then p.2 else 0) -
        (if a = .buy ∧ n < 1 ∧ p.1 ≠ ⊤ then p.1.untopD 0 else 0) := by
  cases a <;> simp only [applyAction] <;> split_ifs <;> simp_all <;> push_cast <;> (try omega) <;>
    (try ring) <;> (try (interval_cases n <;> simp_all))

end Traj

section OpenLoop
variable {T : ℕ} (a : Fin T → Action) (x : Fin T → PriceTuple)

/-- inventory of the open-loop run (unit capacity, one initial copy) after `k` requests -/
noncomputable def oinv (k : ℕ) : ℕ := (st 1 (openLoop a) 1 x k).inv
/-- profit of the open-loop run after `k` requests -/
noncomputable def oprof (k : ℕ) : ℝ := (st 1 (openLoop a) 1 x k).profit

/-- indicator that the open-loop run sells at request `k` -/
noncomputable def osI (k : Fin T) : ℝ := if a k = .sell ∧ 0 < oinv a x k then 1 else 0
/-- indicator that the open-loop run buys at request `k` -/
noncomputable def obI (k : Fin T) : ℝ :=
  if a k = .buy ∧ oinv a x k < 1 ∧ (x k).1 ≠ ⊤ then 1 else 0

lemma oinv_succ_aux (k : ℕ) (hk : k < T) :
    (oinv a x (k + 1)) = (applyAction 1 (x ⟨k, hk⟩) (a ⟨k, hk⟩) (oinv a x k) (oprof a x k)).1 ∧
    (oprof a x (k + 1)) = (applyAction 1 (x ⟨k, hk⟩) (a ⟨k, hk⟩) (oinv a x k) (oprof a x k)).2 :=
  st_succ_of_act 1 (openLoop a) 1 x k hk (a ⟨k, hk⟩) (openLoop_apply a x k hk _)

lemma oinv_zero : oinv a x 0 = 1 := by simp [oinv, st_zero]
lemma oprof_zero : oprof a x 0 = 0 := by simp [oprof, st_zero]

lemma oinv_le_one (k : ℕ) : oinv a x k ≤ 1 := by
  induction k with
  | zero => simp [oinv_zero]
  | succ k ih =>
    by_cases hk : k < T
    · rw [(oinv_succ_aux a x k hk).1]; exact (applyAction_one _ _ _ _ ih).1
    · have : oinv a x (k + 1) = oinv a x k := by
        simp only [oinv, st]; congr 2; rw [List.take_of_length_le, List.take_of_length_le] <;>
          simp <;> omega
      rw [this]; exact ih

lemma oinv_eq (k : ℕ) (hk : k ≤ T) :
    (oinv a x k : ℝ) = 1 - ∑ i ∈ Finset.range k, (ext (osI a x) i - ext (obI a x) i) := by
  induction k with
  | zero => simp [oinv_zero]
  | succ k ih =>
    have hk' : k < T := by omega
    rw [Finset.sum_range_succ, (oinv_succ_aux a x k hk').1,
      (applyAction_one _ _ _ _ (oinv_le_one a x k)).2.1, ih (by omega)]
    simp only [ext, hk', dite_true, osI, obI]
    ring

lemma oprof_eq (k : ℕ) (hk : k ≤ T) :
    oprof a x k = ∑ i ∈ Finset.range k,
      (ext (fun j => osI a x j * (x j).2) i - ext (fun j => obI a x j * (x j).1.untopD 0) i) := by
  induction k with
  | zero => simp [oprof_zero]
  | succ k ih =>
    have hk' : k < T := by omega
    rw [Finset.sum_range_succ, (oinv_succ_aux a x k hk').2,
      (applyAction_one _ _ _ _ (oinv_le_one a x k)).2.2, ih (by omega)]
    simp only [ext, hk', dite_true, osI, obI]
    split_ifs <;> ring

lemma oprof_T : oprof a x T = ∑ k, (osI a x k * (x k).2 - obI a x k * (x k).1.untopD 0) := by
  rw [oprof_eq a x T le_rfl, ← sum_ext]
  apply Finset.sum_congr rfl
  intro i _
  simp only [ext]; split_ifs <;> simp

lemma osI_nonneg (k : Fin T) : 0 ≤ osI a x k := by unfold osI; split_ifs <;> norm_num
lemma obI_nonneg (k : Fin T) : 0 ≤ obI a x k := by unfold obI; split_ifs <;> norm_num
lemma osI_le_one (k : Fin T) : osI a x k ≤ 1 := by unfold osI; split_ifs <;> norm_num
lemma obI_le_one (k : Fin T) : obI a x k ≤ 1 := by unfold obI; split_ifs <;> norm_num

/-- the running balance of sales minus purchases stays in `[0, 1]` -/
lemma balance_mem (k : ℕ) (hk : k ≤ T) :
    0 ≤ ∑ i ∈ Finset.range k, (ext (osI a x) i - ext (obI a x) i) ∧
    ∑ i ∈ Finset.range k, (ext (osI a x) i - ext (obI a x) i) ≤ 1 := by
  have h1 := oinv_eq a x k hk
  have h2 : (oinv a x k : ℝ) ≤ 1 := by exact_mod_cast oinv_le_one a x k
  have h3 : (0 : ℝ) ≤ oinv a x k := by positivity
  constructor <;> linarith

/-- measurability of the open-loop run in the realization -/
lemma measurable_ost (k : ℕ) :
    Measurable (fun x : Fin T → PriceTuple => oinv a x k) ∧
    Measurable (fun x : Fin T → PriceTuple => oprof a x k) := by
  induction k with
  | zero => simp only [oinv_zero, oprof_zero]; exact ⟨measurable_const, measurable_const⟩
  | succ k ih =>
    by_cases hk : k < T
    · have h := measurable_applyAction' 1 (fun x : Fin T → PriceTuple => x ⟨k, hk⟩)
        (fun _ => a ⟨k, hk⟩) (fun x => oinv a x k) (fun x => oprof a x k)
        (measurable_pi_apply _) measurable_const ih.1 ih.2
      simp only [fun x => (oinv_succ_aux a x k hk).1, fun x => (oinv_succ_aux a x k hk).2]
      exact ⟨h.fst, h.snd⟩
    · have e1 : ∀ x, oinv a x (k + 1) = oinv a x k := by
        intro x; simp only [oinv, st]; congr 2; rw [List.take_of_length_le, List.take_of_length_le] <;>
          simp <;> omega
      have e2 : ∀ x, oprof a x (k + 1) = oprof a x k := by
        intro x; simp only [oprof, st]; congr 2; rw [List.take_of_length_le, List.take_of_length_le] <;>
          simp <;> omega
      simp only [e1, e2]; exact ih

lemma measurable_osI (k : Fin T) : Measurable (fun x : Fin T → PriceTuple => osI a x k) := by
  unfold osI
  refine Measurable.ite ?_ measurable_const measurable_const
  refine MeasurableSet.inter (MeasurableSet.const _) ?_
  exact (measurable_ost a k).1 (measurableSet_Ioi (a := 0))

lemma measurable_obI (k : Fin T) : Measurable (fun x : Fin T → PriceTuple => obI a x k) := by
  unfold obI
  refine Measurable.ite ?_ measurable_const measurable_const
  refine MeasurableSet.inter (MeasurableSet.const _) (MeasurableSet.inter ?_ ?_)
  · exact (measurable_ost a k).1 (measurableSet_Iio (a := 1))
  · exact (measurable_pi_apply k).fst measurableSet_ne_top

end OpenLoop


/-! ### The offline optimum -/

section Opt
variable (I : Instance)

lemma offlineProfit_eq (hB : I.B = 1) (hB0 : I.B0 = 1) (x : Fin I.T → PriceTuple)
    (a : Fin I.T → Action) : I.offlineProfit x a = oprof a x I.T := by
  simp only [Instance.offlineProfit, oprof, hB, hB0, runFrom_eq_st]

/-- enumeration of action sequences -/
noncomputable def eA : Fin (Fintype.card (Fin I.T → Action)) ≃ (Fin I.T → Action) :=
  (Fintype.equivFin _).symm

/-- `j` indexes an optimal action sequence for `x` -/
def isOpt (x : Fin I.T → PriceTuple) (j : Fin (Fintype.card (Fin I.T → Action))) : Prop :=
  I.offlineProfit x (eA I j) = I.OPT x

lemma exists_isOpt (x : Fin I.T → PriceTuple) : ∃ j, isOpt I x j := by
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (I.offlineProfit x)
  refine ⟨(eA I).symm a, ?_⟩
  simp [isOpt, Instance.OPT, ha]

/-- the first optimal index -/
noncomputable def optIdx (x : Fin I.T → PriceTuple) : Fin (Fintype.card (Fin I.T → Action)) :=
  (Finset.univ.filter (isOpt I x)).min' (by
    obtain ⟨j, hj⟩ := exists_isOpt I x; exact ⟨j, by simp [hj]⟩)

/-- the canonical optimal offline action sequence -/
noncomputable def aStar (x : Fin I.T → PriceTuple) : Fin I.T → Action := eA I (optIdx I x)

lemma offlineProfit_aStar (x : Fin I.T → PriceTuple) : I.offlineProfit x (aStar I x) = I.OPT x := by
  have := Finset.min'_mem (Finset.univ.filter (isOpt I x)) (by
    obtain ⟨j, hj⟩ := exists_isOpt I x; exact ⟨j, by simp [hj]⟩)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
  exact this

lemma measurable_offlineProfit (hB : I.B = 1) (hB0 : I.B0 = 1) (a : Fin I.T → Action) :
    Measurable (fun x => I.offlineProfit x a) := by
  simp only [offlineProfit_eq I hB hB0]
  exact (measurable_ost a I.T).2

lemma measurable_OPT (hB : I.B = 1) (hB0 : I.B0 = 1) : Measurable I.OPT := by
  have : I.OPT = Finset.univ.sup' Finset.univ_nonempty (fun a x => I.offlineProfit x a) := by
    ext x; simp [Instance.OPT, Finset.sup'_apply]
  rw [this]
  exact Finset.measurable_sup' _ (fun a _ => measurable_offlineProfit I hB hB0 a)

lemma optIdx_eq_iff (x : Fin I.T → PriceTuple) (j : Fin (Fintype.card (Fin I.T → Action))) :
    optIdx I x = j ↔ isOpt I x j ∧ ∀ i < j, ¬ isOpt I x i := by
  unfold optIdx
  rw [Finset.min'_eq_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun i hi hio => absurd (h2 i hio) (not_le.mpr hi)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun i hi => ?_⟩
    by_contra hc
    exact h2 i (not_le.mp hc) hi

lemma measurable_aStar (hB : I.B = 1) (hB0 : I.B0 = 1) : Measurable (aStar I) := by
  apply measurable_to_countable'
  intro a
  have : aStar I ⁻¹' {a} = optIdx I ⁻¹' {(eA I).symm a} := by
    ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, aStar]
    constructor
    · intro h; rw [← h]; simp
    · intro h; rw [h]; simp
  rw [this]
  have hset : optIdx I ⁻¹' {(eA I).symm a} =
      {x | isOpt I x ((eA I).symm a)} ∩ ⋂ i ∈ {i | i < (eA I).symm a}, {x | ¬ isOpt I x i} := by
    ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, optIdx_eq_iff, Set.mem_inter_iff,
      Set.mem_setOf_eq, Set.mem_iInter]
  rw [hset]
  have hm : ∀ j, MeasurableSet {x | isOpt I x j} := fun j =>
    measurableSet_eq_fun (measurable_offlineProfit I hB hB0 _) (measurable_OPT I hB hB0)
  refine (hm _).inter ?_
  exact MeasurableSet.biInter (Set.to_countable _) (fun i _ => (hm i).compl)

/-- composition with the canonical optimal sequence preserves measurability -/
lemma measurable_comp_aStar (hB : I.B = 1) (hB0 : I.B0 = 1) {γ : Type*} [MeasurableSpace γ]
    (Φ : (Fin I.T → Action) → (Fin I.T → PriceTuple) → γ) (hΦ : ∀ a, Measurable (Φ a)) :
    Measurable (fun x => Φ (aStar I x) x) := by
  have : (fun x => Φ (aStar I x) x) =
      (fun q : (Fin I.T → PriceTuple) × (Fin I.T → Action) => Φ q.2 q.1) ∘
        (fun x => (x, aStar I x)) := rfl
  rw [this]
  exact (measurable_from_prod_countable_left hΦ).comp (measurable_id.prodMk (measurable_aStar I hB hB0))

/-- OPT sells at `k` (indicator) -/
noncomputable def sStar (x : Fin I.T → PriceTuple) (k : Fin I.T) : ℝ := osI (aStar I x) x k
/-- OPT buys at `k` (indicator) -/
noncomputable def bStar (x : Fin I.T → PriceTuple) (k : Fin I.T) : ℝ := obI (aStar I x) x k

lemma OPT_eq_sum (hB : I.B = 1) (hB0 : I.B0 = 1) (x : Fin I.T → PriceTuple) :
    I.OPT x = ∑ k, (sStar I x k * (x k).2 - bStar I x k * (x k).1.untopD 0) := by
  rw [← offlineProfit_aStar, offlineProfit_eq I hB hB0, oprof_T]; rfl

lemma measurable_sStar (hB : I.B = 1) (hB0 : I.B0 = 1) (k : Fin I.T) :
    Measurable (fun x => sStar I x k) :=
  measurable_comp_aStar I hB hB0 (fun a x => osI a x k) (fun a => measurable_osI a k)

lemma measurable_bStar (hB : I.B = 1) (hB0 : I.B0 = 1) (k : Fin I.T) :
    Measurable (fun x => bStar I x k) :=
  measurable_comp_aStar I hB hB0 (fun a x => obI a x k) (fun a => measurable_obI a k)

/-- OPT is at least `0` (skip everything) -/
lemma OPT_nonneg (hB : I.B = 1) (hB0 : I.B0 = 1) (x : Fin I.T → PriceTuple) : 0 ≤ I.OPT x := by
  have h := Finset.le_sup' (I.offlineProfit x) (Finset.mem_univ (fun _ => Action.skip))
  refine le_trans ?_ h
  rw [offlineProfit_eq I hB hB0, oprof_T]
  apply le_of_eq; symm
  apply Finset.sum_eq_zero; intro k _
  simp [osI, obI]

/-- OPT is at least the selling price of any single request (sell the initial copy there) -/
lemma OPT_ge_sell (hB : I.B = 1) (hB0 : I.B0 = 1) (x : Fin I.T → PriceTuple) (k : Fin I.T) :
    (x k).2 ≤ I.OPT x := by
  let a : Fin I.T → Action := fun i => if i = k then .sell else .skip
  have h := Finset.le_sup' (I.offlineProfit x) (Finset.mem_univ a)
  refine le_trans (le_of_eq ?_) h
  rw [offlineProfit_eq I hB hB0, oprof_T]
  have hb : ∀ i, obI a x i = 0 := by intro i; simp [obI, a]; split_ifs <;> simp
  have hs : ∀ i, i ≠ k → osI a x i = 0 := by intro i hi; simp [osI, a, hi]
  have hinv : oinv a x k = 1 := by
    have h1 := oinv_eq a x k (le_of_lt k.isLt)
    have h2 : ∑ i ∈ Finset.range k, (ext (osI a x) i - ext (obI a x) i) = 0 := by
      apply Finset.sum_eq_zero; intro i hi
      simp only [Finset.mem_range] at hi
      simp only [ext]
      split_ifs with h
      · rw [hb, hs ⟨i, h⟩ (by intro he; rw [← he] at hi; simp at hi)]; simp
      · simp
    rw [h2] at h1; exact_mod_cast (by linarith : (oinv a x k : ℝ) = 1)
  have hk : osI a x k = 1 := by simp [osI, a, hinv]
  rw [Finset.sum_eq_single k]
  · rw [hk, hb]; simp
  · intro i _ hi; rw [hs i hi, hb]; simp
  · simp

end Opt


/-! ### Integrability of OPT's per-step terms -/

section Integr
variable (I : Instance)

instance law_isProb : IsProbabilityMeasure I.law := by
  unfold Instance.law; infer_instance

lemma ae_nonneg_buy (hb : ∀ t : Fin I.T, ∀ᵐ p ∂(I.D t : Measure PriceTuple), (0 : WithTop ℝ) ≤ p.1) :
    ∀ᵐ x ∂I.law, ∀ k : Fin I.T, (0 : WithTop ℝ) ≤ (x k).1 := by
  rw [ae_all_iff]
  intro t
  have hmp := measurePreserving_eval (fun t : Fin I.T => (I.D t : Measure PriceTuple)) t
  refine ae_of_ae_map (p := fun y : PriceTuple => (0 : WithTop ℝ) ≤ y.1)
    (measurable_pi_apply (X := fun _ : Fin I.T => PriceTuple) t).aemeasurable ?_
  rw [show Measure.map (fun x : Fin I.T → PriceTuple => x t) I.law =
    (I.D t : Measure PriceTuple) from hmp.map_eq]
  exact hb t

lemma untopD_nonneg {b : WithTop ℝ} (h : (0 : WithTop ℝ) ≤ b) : 0 ≤ b.untopD 0 := by
  induction b with
  | top => simp
  | coe r => simpa using h

/-- pathwise domination of OPT's per-step terms -/
lemma term_bound (hB : I.B = 1) (hB0 : I.B0 = 1) (x : Fin I.T → PriceTuple)
    (hx : ∀ k : Fin I.T, (0 : WithTop ℝ) ≤ (x k).1) (k : Fin I.T) :
    |sStar I x k * (x k).2| ≤ 3 * I.T * I.OPT x ∧
    |bStar I x k * (x k).1.untopD 0| ≤ 3 * I.T * I.OPT x := by
  set σ := sStar I x
  set β := bStar I x
  set s : Fin I.T → ℝ := fun i => (x i).2
  set u : Fin I.T → ℝ := fun i => (x i).1.untopD 0
  have hu : ∀ i, 0 ≤ u i := fun i => untopD_nonneg (hx i)
  have hσ0 : ∀ i, 0 ≤ σ i := fun i => osI_nonneg _ _ i
  have hσ1 : ∀ i, σ i ≤ 1 := fun i => osI_le_one _ _ i
  have hβ0 : ∀ i, 0 ≤ β i := fun i => obI_nonneg _ _ i
  have hβ1 : ∀ i, β i ≤ 1 := fun i => obI_le_one _ _ i
  set N : Fin I.T → ℝ := fun i => σ i * max (-s i) 0 + β i * u i
  have hN0 : ∀ i, 0 ≤ N i := fun i => by
    have := hσ0 i; have := hβ0 i; have := hu i; positivity
  have hopt : I.OPT x = ∑ i, σ i * max (s i) 0 - ∑ i, N i := by
    rw [OPT_eq_sum I hB hB0, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _
    simp only [N, σ, β, s, u]
    rcases le_total 0 (x i).2 with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have hP : ∑ i, σ i * max (s i) 0 ≤ ∑ i, max (s i) 0 := by
    apply Finset.sum_le_sum; intro i _
    have := hσ1 i; have := hσ0 i
    nlinarith [le_max_right (s i) 0]
  have hS : ∑ i, max (s i) 0 ≤ I.T * I.OPT x := by
    calc ∑ i, max (s i) 0 ≤ ∑ _i : Fin I.T, I.OPT x := by
          apply Finset.sum_le_sum; intro i _
          exact max_le (OPT_ge_sell I hB hB0 x i) (OPT_nonneg I hB hB0 x)
      _ = I.T * I.OPT x := by simp
  have hopt0 := OPT_nonneg I hB hB0 x
  have hNsum : ∑ i, N i ≤ ∑ i, max (s i) 0 := by linarith
  have hNk : N k ≤ ∑ i, N i := Finset.single_le_sum (fun i _ => hN0 i) (Finset.mem_univ k)
  have hsk : max (s k) 0 ≤ ∑ i, max (s i) 0 :=
    Finset.single_le_sum (fun i _ => le_max_right (s i) 0) (Finset.mem_univ k)
  have hopt0' : 0 ≤ (I.T : ℝ) * I.OPT x := by positivity
  constructor
  · have : |σ k * s k| ≤ max (s k) 0 + N k := by
      rw [abs_mul, abs_of_nonneg (hσ0 k)]
      simp only [N]
      have := hβ0 k; have := hu k; have := hσ1 k; have := hσ0 k
      rcases le_total 0 (s k) with h | h
      · rw [abs_of_nonneg h, max_eq_left h]; nlinarith [mul_nonneg (hβ0 k) (hu k), le_max_right (-s k) 0]
      · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith)]; nlinarith [mul_nonneg (hβ0 k) (hu k)]
    show |σ k * s k| ≤ _
    nlinarith
  · have : |β k * u k| ≤ N k := by
      rw [abs_of_nonneg (mul_nonneg (hβ0 k) (hu k))]
      simp only [N]
      have := mul_nonneg (hσ0 k) (le_max_right (-s k) 0); linarith
    show |β k * u k| ≤ _
    nlinarith

lemma integrable_terms (hB : I.B = 1) (hB0 : I.B0 = 1) (hOPT : Integrable I.OPT I.law)
    (hb : ∀ t : Fin I.T, ∀ᵐ p ∂(I.D t : Measure PriceTuple), (0 : WithTop ℝ) ≤ p.1)
    (k : Fin I.T) :
    Integrable (fun x => sStar I x k * (x k).2) I.law ∧
    Integrable (fun x => bStar I x k * (x k).1.untopD 0) I.law := by
  have hg : Integrable (fun x => 3 * (I.T : ℝ) * I.OPT x) I.law := hOPT.const_mul _
  have hae := ae_nonneg_buy I hb
  constructor
  · refine Integrable.mono' hg ?_ ?_
    · exact ((measurable_sStar I hB hB0 k).mul (measurable_pi_apply k).snd).aestronglyMeasurable
    · filter_upwards [hae] with x hx
      exact (term_bound I hB hB0 x hx k).1
  · refine Integrable.mono' hg ?_ ?_
    · exact ((measurable_bStar I hB hB0 k).mul
        ((WithTop.measurable_untopD 0).comp (measurable_pi_apply k).fst)).aestronglyMeasurable
    · filter_upwards [hae] with x hx
      exact (term_bound I hB hB0 x hx k).2

lemma integrable_ind (f : (Fin I.T → PriceTuple) → ℝ) (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x)
    (h1 : ∀ x, f x ≤ 1) : Integrable f I.law := by
  refine Integrable.mono' (integrable_const (1 : ℝ)) hf.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall (fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]; exact h1 x)

/-- `E[OPT] = Σ_k (E[sold_k s_k] - E[bought_k b_k])` -/
lemma expectedOPT_eq (hB : I.B = 1) (hB0 : I.B0 = 1) (hOPT : Integrable I.OPT I.law)
    (hb : ∀ t : Fin I.T, ∀ᵐ p ∂(I.D t : Measure PriceTuple), (0 : WithTop ℝ) ≤ p.1) :
    I.expectedOPT = ∑ k, ((∫ x, sStar I x k * (x k).2 ∂I.law) -
      ∫ x, bStar I x k * (x k).1.untopD 0 ∂I.law) := by
  unfold Instance.expectedOPT
  simp_rw [OPT_eq_sum I hB hB0]
  rw [integral_finset_sum]
  · apply Finset.sum_congr rfl; intro k _
    exact integral_sub (integrable_terms I hB hB0 hOPT hb k).1 (integrable_terms I hB hB0 hOPT hb k).2
  · intro k _
    exact (integrable_terms I hB hB0 hOPT hb k).1.sub (integrable_terms I hB hB0 hOPT hb k).2

/-- OPT's selling probability at `k` -/
noncomputable def Sp (k : Fin I.T) : ℝ := ∫ x, sStar I x k ∂I.law
/-- OPT's buying probability at `k` -/
noncomputable def Bp (k : Fin I.T) : ℝ := ∫ x, bStar I x k ∂I.law

/-- the expected balance of OPT's sales minus purchases before request `k` lies in `[0, 1]` -/
lemma exp_balance_mem (hB : I.B = 1) (hB0 : I.B0 = 1) (k : ℕ) (hk : k ≤ I.T) :
    0 ≤ ∑ i ∈ Finset.range k, (ext (Sp I) i - ext (Bp I) i) ∧
    ∑ i ∈ Finset.range k, (ext (Sp I) i - ext (Bp I) i) ≤ 1 := by
  have hint : ∀ i, Integrable (fun x => ext (sStar I x) i - ext (bStar I x) i) I.law := by
    intro i
    simp only [ext]
    split_ifs with h
    · exact (integrable_ind I _ (measurable_sStar I hB hB0 _) (fun x => osI_nonneg _ _ _)
        (fun x => osI_le_one _ _ _)).sub
        (integrable_ind I _ (measurable_bStar I hB hB0 _) (fun x => obI_nonneg _ _ _)
        (fun x => obI_le_one _ _ _))
    · simp
  have heq : ∑ i ∈ Finset.range k, (ext (Sp I) i - ext (Bp I) i) =
      ∫ x, ∑ i ∈ Finset.range k, (ext (sStar I x) i - ext (bStar I x) i) ∂I.law := by
    rw [integral_finset_sum _ (fun i _ => hint i)]
    apply Finset.sum_congr rfl; intro i _
    simp only [ext, Sp, Bp]
    split_ifs with h
    · rw [integral_sub]
      · exact integrable_ind I _ (measurable_sStar I hB hB0 _) (fun x => osI_nonneg _ _ _)
          (fun x => osI_le_one _ _ _)
      · exact integrable_ind I _ (measurable_bStar I hB hB0 _) (fun x => obI_nonneg _ _ _)
          (fun x => obI_le_one _ _ _)
    · simp
  rw [heq]
  constructor
  · exact integral_nonneg (fun x => (balance_mem (aStar I x) x k hk).1)
  · calc ∫ x, ∑ i ∈ Finset.range k, (ext (sStar I x) i - ext (bStar I x) i) ∂I.law
        ≤ ∫ _x, (1 : ℝ) ∂I.law := by
          apply integral_mono_of_nonneg
          · exact Filter.Eventually.of_forall (fun x => (balance_mem (aStar I x) x k hk).1)
          · exact integrable_const _
          · exact Filter.Eventually.of_forall (fun x => (balance_mem (aStar I x) x k hk).2)
      _ = 1 := by simp

end Integr


/-! ### Resampling one coordinate preserves the product law -/

lemma update_mp (I : Instance) (k : Fin I.T) :
    MeasurePreserving (fun q : (Fin I.T → PriceTuple) × PriceTuple => Function.update q.1 k q.2)
      (I.law.prod (I.D k : Measure PriceTuple)) I.law := by
  refine ⟨measurable_update', ?_⟩
  unfold Instance.law
  symm
  refine Measure.pi_eq (fun s hs => ?_)
  rw [Measure.map_apply measurable_update' (MeasurableSet.univ_pi hs)]
  have hpre : (fun q : (Fin I.T → PriceTuple) × PriceTuple => Function.update q.1 k q.2) ⁻¹'
      Set.univ.pi s = (Set.univ.pi (Function.update s k Set.univ)) ×ˢ s k := by
    ext q
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, by simpa using h k⟩
      by_cases hi : i = k
      · subst hi; simp
      · have := h i; rw [Function.update_of_ne hi] at this; rw [Function.update_of_ne hi]; exact this
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i = k
      · subst hi; simpa using h2
      · have := h1 i; rw [Function.update_of_ne hi] at this; rw [Function.update_of_ne hi]; exact this
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  rw [← Finset.mul_prod_erase Finset.univ (fun i => (I.D i : Measure PriceTuple) (s i))
    (Finset.mem_univ k)]
  rw [← Finset.mul_prod_erase Finset.univ
    (fun i => (I.D i : Measure PriceTuple) (Function.update s k Set.univ i)) (Finset.mem_univ k)]
  simp only [Function.update_self, measure_univ, one_mul]
  rw [mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-! ### The algorithm's randomness -/

section Alg
variable (I : Instance)

/-- uniform law on `[0, 1]` -/
noncomputable def unif : Measure ℝ := volume.restrict (Set.Icc 0 1)

instance : IsProbabilityMeasure unif := ⟨by simp [unif]⟩

lemma integral_unif_ind (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    ∫ u, (if u ≤ c then (1 : ℝ) else 0) ∂unif = c := by
  have : (fun u : ℝ => if u ≤ c then (1 : ℝ) else 0) = (Set.Iic c).indicator (fun _ => 1) := by
    ext u; simp [Set.indicator, Set.mem_Iic]
  rw [this, integral_indicator measurableSet_Iic, unif, Measure.restrict_restrict measurableSet_Iic]
  simp only [integral_const, smul_eq_mul, mul_one]
  have hs : Set.Iic c ∩ Set.Icc 0 1 = Set.Icc 0 c := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]; constructor
    · rintro ⟨h, h', -⟩; exact ⟨h', h⟩
    · rintro ⟨h, h'⟩; exact ⟨h', h, h'.trans h1⟩
  rw [hs, measureReal_def, Measure.restrict_apply_univ, Real.volume_Icc]
  simp [h0]

/-- the per-step seed: a uniform number and an independent copy of all requests -/
abbrev Seed := ℝ × (Fin I.T → PriceTuple)
/-- what step `k` sees: the seed and the actual request -/
abbrev Ev := Seed I × PriceTuple

noncomputable def σ : Measure (Seed I) := unif.prod I.law
instance : IsProbabilityMeasure (σ I) := by unfold σ; infer_instance

noncomputable def ζ (k : Fin I.T) : Measure (Ev I) := (σ I).prod (I.D k : Measure PriceTuple)
instance (k : Fin I.T) : IsProbabilityMeasure (ζ I k) := by unfold ζ; infer_instance

/-- the law of all the step inputs -/
noncomputable def μZ : Measure (Fin I.T → Ev I) := Measure.pi (ζ I)
instance : IsProbabilityMeasure (μZ I) := by unfold μZ; infer_instance

/-- the resampled realization: the seed's copy with coordinate `k` replaced by the actual request -/
def xU (k : Fin I.T) (e : Ev I) : Fin I.T → PriceTuple := Function.update e.1.2 k e.2

lemma measurable_xU (k : Fin I.T) : Measurable (xU I k) :=
  measurable_update'.comp (measurable_fst.snd.prodMk measurable_snd)

lemma xU_self (k : Fin I.T) (e : Ev I) : xU I k e k = e.2 := by simp [xU]

/-- `e ↦ (u, x'')` sends `ζ k` to `unif ⊗ law` -/
lemma mp_ux (k : Fin I.T) :
    MeasurePreserving (fun e : Ev I => (e.1.1, xU I k e)) (ζ I k) (unif.prod I.law) := by
  have h1 := measurePreserving_prodAssoc unif I.law (I.D k : Measure PriceTuple)
  have h2 := (MeasurePreserving.id unif).prod (update_mp I k)
  have := h2.comp h1
  convert this using 1
  · funext e; rfl
  · rfl

/-- `e ↦ x''` sends `ζ k` to `law` -/
lemma mp_x (k : Fin I.T) : MeasurePreserving (xU I k) (ζ I k) I.law :=
  (measurePreserving_snd (μ := unif) (ν := I.law)).comp (mp_ux I k)

end Alg


/-! ### The virtual chain -/

section Chain
variable (I : Instance)

/-- expected balance of OPT before request `k` -/
noncomputable def bal (k : ℕ) : ℝ := ∑ i ∈ Finset.range k, (ext (Sp I) i - ext (Bp I) i)
/-- target holding probability before request `k` -/
noncomputable def hh (k : ℕ) : ℝ := 2 / 3 - (1 / 3) * bal I k
/-- selling acceptance probability -/
noncomputable def cc (k : ℕ) : ℝ := (1 / 3) / hh I k
/-- buying acceptance probability -/
noncomputable def dd (k : ℕ) : ℝ := (1 / 3) / (1 - hh I k)

lemma hh_mem (hB : I.B = 1) (hB0 : I.B0 = 1) (k : ℕ) (hk : k ≤ I.T) :
    1 / 3 ≤ hh I k ∧ hh I k ≤ 2 / 3 := by
  have := exp_balance_mem I hB hB0 k hk
  simp only [hh, bal]; constructor <;> linarith [this.1, this.2]

lemma cc_mem (hB : I.B = 1) (hB0 : I.B0 = 1) (k : ℕ) (hk : k ≤ I.T) :
    0 ≤ cc I k ∧ cc I k ≤ 1 := by
  have h := hh_mem I hB hB0 k hk
  simp only [cc]
  constructor
  · apply div_nonneg <;> linarith
  · rw [div_le_one (by linarith)]; linarith

lemma dd_mem (hB : I.B = 1) (hB0 : I.B0 = 1) (k : ℕ) (hk : k ≤ I.T) :
    0 ≤ dd I k ∧ dd I k ≤ 1 := by
  have h := hh_mem I hB hB0 k hk
  simp only [dd]
  constructor
  · apply div_nonneg <;> linarith
  · rw [div_le_one (by linarith)]; linarith

/-- propose to sell at step `k` -/
def sp (k : Fin I.T) (e : Ev I) : Prop := e.1.1 ≤ cc I k ∧ sStar I (xU I k e) k = 1
/-- propose to buy at step `k` -/
def bp (k : Fin I.T) (e : Ev I) : Prop := e.1.1 ≤ dd I k ∧ bStar I (xU I k e) k = 1

lemma measurableSet_sp (hB : I.B = 1) (hB0 : I.B0 = 1) (k : Fin I.T) :
    MeasurableSet {e | sp I k e} := by
  refine MeasurableSet.inter ?_ ?_
  · exact measurable_fst.fst measurableSet_Iic
  · exact measurableSet_eq_fun ((measurable_sStar I hB hB0 k).comp (measurable_xU I k))
      measurable_const

lemma measurableSet_bp (hB : I.B = 1) (hB0 : I.B0 = 1) (k : Fin I.T) :
    MeasurableSet {e | bp I k e} := by
  refine MeasurableSet.inter ?_ ?_
  · exact measurable_fst.fst measurableSet_Iic
  · exact measurableSet_eq_fun ((measurable_bStar I hB hB0 k).comp (measurable_xU I k))
      measurable_const

/-- the virtual holding state after the step -/
noncomputable def nxt (k : Fin I.T) (v : Bool) (e : Ev I) : Bool :=
  if v then (if sp I k e then false else true) else (if bp I k e then true else false)

/-- the virtual action -/
noncomputable def dec (k : Fin I.T) (v : Bool) (e : Ev I) : Action :=
  if v then (if sp I k e then .sell else .skip) else (if bp I k e then .buy else .skip)

/-- the virtual holding state before request `k` -/
noncomputable def vZ (v0 : Bool) (z : Fin I.T → Ev I) : ℕ → Bool
  | 0 => v0
  | k + 1 => if hk : k < I.T then nxt I ⟨k, hk⟩ (vZ v0 z k) (z ⟨k, hk⟩) else vZ v0 z k

lemma vZ_congr (v0 : Bool) (z z' : Fin I.T → Ev I) (k : ℕ)
    (h : ∀ i : Fin I.T, i.val < k → z i = z' i) : vZ I v0 z k = vZ I v0 z' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [vZ]
    rw [ih (fun i hi => h i (by omega))]
    split_ifs with hk
    · rw [h ⟨k, hk⟩ (by simp)]
    · rfl

lemma measurable_nxt (hB : I.B = 1) (hB0 : I.B0 = 1) (k : Fin I.T) :
    Measurable (fun q : Ev I × Bool => nxt I k q.2 q.1) := by
  apply measurable_from_prod_countable_left
  intro v
  cases v
  · simp only [nxt, Bool.false_eq_true, if_false]
    exact Measurable.ite (measurableSet_bp I hB hB0 k) measurable_const measurable_const
  · simp only [nxt, if_true]
    exact Measurable.ite (measurableSet_sp I hB hB0 k) measurable_const measurable_const

lemma measurable_vZ (hB : I.B = 1) (hB0 : I.B0 = 1) (v0 : Bool) (k : ℕ) :
    Measurable (fun z => vZ I v0 z k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    simp only [vZ]
    split_ifs with hk
    · have h1 : Measurable (fun z : Fin I.T → Ev I => z ⟨k, hk⟩) := measurable_pi_apply _
      exact (measurable_nxt I hB hB0 ⟨k, hk⟩).comp (h1.prodMk ih)
    · exact ih

/-- indicator of virtually holding before request `k` -/
noncomputable def H (v0 : Bool) (k : ℕ) (z : Fin I.T → Ev I) : ℝ := if vZ I v0 z k then 1 else 0

lemma measurable_H (hB : I.B = 1) (hB0 : I.B0 = 1) (v0 : Bool) (k : ℕ) :
    Measurable (H I v0 k) :=
  Measurable.ite ((measurable_vZ I hB hB0 v0 k) (measurableSet_singleton true)) measurable_const
    measurable_const

lemma H_nonneg (v0 : Bool) (k : ℕ) (z) : 0 ≤ H I v0 k z := by unfold H; split_ifs <;> norm_num
lemma H_le_one (v0 : Bool) (k : ℕ) (z) : H I v0 k z ≤ 1 := by unfold H; split_ifs <;> norm_num

noncomputable def SP (k : Fin I.T) (e : Ev I) : ℝ := if sp I k e then 1 else 0
noncomputable def BP (k : Fin I.T) (e : Ev I) : ℝ := if bp I k e then 1 else 0
noncomputable def SPs (k : Fin I.T) (e : Ev I) : ℝ := if sp I k e then e.2.2 else 0
noncomputable def BPb (k : Fin I.T) (e : Ev I) : ℝ := if bp I k e then e.2.1.untopD 0 else 0

/-- virtual gain at step `k` -/
noncomputable def vgain (k : Fin I.T) (v : Bool) (e : Ev I) : ℝ :=
  if v then SPs I k e else - BPb I k e

/-- total virtual profit -/
noncomputable def VP (v0 : Bool) (z : Fin I.T → Ev I) : ℝ :=
  ∑ k : Fin I.T, vgain I k (vZ I v0 z k) (z k)

lemma H_succ (v0 : Bool) (k : Fin I.T) (z : Fin I.T → Ev I) :
    H I v0 (k + 1) z = H I v0 k z * (1 - SP I k (z k)) + (1 - H I v0 k z) * BP I k (z k) := by
  simp only [H, vZ, k.isLt, dite_true, nxt, SP, BP]
  cases vZ I v0 z k <;> simp <;> split_ifs <;> simp

lemma vgain_eq (v0 : Bool) (k : Fin I.T) (z : Fin I.T → Ev I) :
    vgain I k (vZ I v0 z k) (z k) =
      H I v0 k z * SPs I k (z k) - (1 - H I v0 k z) * BPb I k (z k) := by
  simp only [vgain, H]
  cases vZ I v0 z k <;> simp

lemma sStar_01 (x : Fin I.T → PriceTuple) (k : Fin I.T) : sStar I x k = 0 ∨ sStar I x k = 1 := by
  unfold sStar osI; split_ifs <;> simp
lemma bStar_01 (x : Fin I.T → PriceTuple) (k : Fin I.T) : bStar I x k = 0 ∨ bStar I x k = 1 := by
  unfold bStar obI; split_ifs <;> simp

lemma SP_eq (k : Fin I.T) (e : Ev I) :
    SP I k e = (if e.1.1 ≤ cc I k then 1 else 0) * sStar I (xU I k e) k := by
  rcases sStar_01 I (xU I k e) k with h | h <;> by_cases hu : e.1.1 ≤ cc I k <;>
    simp [SP, sp, h, hu]
lemma BP_eq (k : Fin I.T) (e : Ev I) :
    BP I k e = (if e.1.1 ≤ dd I k then 1 else 0) * bStar I (xU I k e) k := by
  rcases bStar_01 I (xU I k e) k with h | h <;> by_cases hu : e.1.1 ≤ dd I k <;>
    simp [BP, bp, h, hu]
lemma SPs_eq (k : Fin I.T) (e : Ev I) :
    SPs I k e = (if e.1.1 ≤ cc I k then 1 else 0) *
      (sStar I (xU I k e) k * (xU I k e k).2) := by
  rcases sStar_01 I (xU I k e) k with h | h <;> by_cases hu : e.1.1 ≤ cc I k <;>
    simp [SPs, sp, h, hu, xU_self]
lemma BPb_eq (k : Fin I.T) (e : Ev I) :
    BPb I k e = (if e.1.1 ≤ dd I k then 1 else 0) *
      (bStar I (xU I k e) k * (xU I k e k).1.untopD 0) := by
  rcases bStar_01 I (xU I k e) k with h | h <;> by_cases hu : e.1.1 ≤ dd I k <;>
    simp [BPb, bp, h, hu, xU_self]

/-- integrals over one step's input of a product `g(u) f(x'')` -/
lemma integral_ζ_mul (k : Fin I.T) (g : ℝ → ℝ) (f : (Fin I.T → PriceTuple) → ℝ)
    (hg : Measurable g) (hf : Measurable f) :
    ∫ e, g e.1.1 * f (xU I k e) ∂ζ I k = (∫ u, g u ∂unif) * ∫ x, f x ∂I.law := by
  rw [← integral_prod_mul g f, ← (mp_ux I k).map_eq]
  have hm : Measurable (fun z : ℝ × (Fin I.T → PriceTuple) => g z.1 * f z.2) :=
    (hg.comp measurable_fst).mul (hf.comp measurable_snd)
  rw [integral_map (mp_ux I k).measurable.aemeasurable hm.aestronglyMeasurable]

lemma integral_SP (hB : I.B = 1) (hB0 : I.B0 = 1) (k : Fin I.T) :
    ∫ e, SP I k e ∂ζ I k = cc I k * Sp I k := by
  simp_rw [SP_eq]
  rw [integral_ζ_mul I k (fun u => if u ≤ cc I k then (1:ℝ) else 0) (fun x => sStar I x k)
    (Measurable.ite measurableSet_Iic measurable_const measurable_const) (measurable_sStar I hB hB0 k)]
  rw [integral_unif_ind _ (cc_mem I hB hB0 k k.isLt.le).1 (cc_mem I hB hB0 k k.isLt.le).2]; rfl

lemma integral_BP (hB : I.B = 1) (hB0 : I.B0 = 1) (k : Fin I.T) :
    ∫ e, BP I k e ∂ζ I k = dd I k * Bp I k := by
  simp_rw [BP_eq]
  rw [integral_ζ_mul I k (fun u => if u ≤ dd I k then (1:ℝ) else 0) (fun x => bStar I x k)
    (Measurable.ite measurableSet_Iic measurable_const measurable_const) (measurable_bStar I hB hB0 k)]
  rw [integral_unif_ind _ (dd_mem I hB hB0 k k.isLt.le).1 (dd_mem I hB hB0 k k.isLt.le).2]; rfl

/-- OPT's expected selling revenue at `k` -/
noncomputable def Av (k : Fin I.T) : ℝ := ∫ x, sStar I x k * (x k).2 ∂I.law
/-- OPT's expected buying cost at `k` -/
noncomputable def Bv (k : Fin I.T) : ℝ := ∫ x, bStar I x k * (x k).1.untopD 0 ∂I.law

lemma integral_SPs (hB : I.B = 1) (hB0 : I.B0 = 1) (k : Fin I.T) :
    ∫ e, SPs I k e ∂ζ I k = cc I k * Av I k := by
  simp_rw [SPs_eq]
  rw [integral_ζ_mul I k (fun u => if u ≤ cc I k then (1:ℝ) else 0) (fun x => sStar I x k * (x k).2)
    (Measurable.ite measurableSet_Iic measurable_const measurable_const)
    ((measurable_sStar I hB hB0 k).mul (measurable_pi_apply k).snd)]
  rw [integral_unif_ind _ (cc_mem I hB hB0 k k.isLt.le).1 (cc_mem I hB hB0 k k.isLt.le).2]; rfl

lemma integral_BPb (hB : I.B = 1) (hB0 : I.B0 = 1) (k : Fin I.T) :
    ∫ e, BPb I k e ∂ζ I k = dd I k * Bv I k := by
  simp_rw [BPb_eq]
  rw [integral_ζ_mul I k (fun u => if u ≤ dd I k then (1:ℝ) else 0)
    (fun x => bStar I x k * (x k).1.untopD 0)
    (Measurable.ite measurableSet_Iic measurable_const measurable_const)
    ((measurable_bStar I hB hB0 k).mul ((WithTop.measurable_untopD 0).comp (measurable_pi_apply k).fst))]
  rw [integral_unif_ind _ (dd_mem I hB hB0 k k.isLt.le).1 (dd_mem I hB hB0 k k.isLt.le).2]; rfl

end Chain


/-! ### Expected virtual profit -/

section Expect
variable (I : Instance)

/-- a default step input -/
noncomputable def dflt : Ev I := ((0, fun _ => ((⊤ : WithTop ℝ), (0 : ℝ))), ((⊤ : WithTop ℝ), (0 : ℝ)))

lemma integral_eval (k : Fin I.T) (F : Ev I → ℝ) (hF : Measurable F) :
    ∫ z, F (z k) ∂μZ I = ∫ e, F e ∂ζ I k := by
  have hmp := measurePreserving_eval (ζ I) k
  unfold μZ
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hF.aestronglyMeasurable]

lemma integrable_eval (k : Fin I.T) (F : Ev I → ℝ) (hF : Integrable F (ζ I k)) :
    Integrable (fun z => F (z k)) (μZ I) :=
  (measurePreserving_eval (ζ I) k).integrable_comp_of_integrable hF

lemma indep_H (hB : I.B = 1) (hB0 : I.B0 = 1) (v0 : Bool) (k : Fin I.T) (F : Ev I → ℝ)
    (hF : Measurable F) :
    ∫ z, H I v0 k z * F (z k) ∂μZ I = (∫ z, H I v0 k z ∂μZ I) * ∫ e, F e ∂ζ I k := by
  have hind : iIndepFun (fun i (z : Fin I.T → Ev I) => z i) (μZ I) :=
    iIndepFun_pi (μ := ζ I) (X := fun _ (e : Ev I) => e) (fun _ => aemeasurable_id)
  set S : Finset (Fin I.T) := Finset.univ.filter (fun i => i.val < k.val) with hS
  have hdisj : Disjoint S {k} := by
    rw [Finset.disjoint_singleton_right]; simp [S]
  have h2 := hind.indepFun_finset S {k} hdisj (fun i => measurable_pi_apply i)
  let extd : (S → Ev I) → (Fin I.T → Ev I) := fun w i => if h : i ∈ S then w ⟨i, h⟩ else dflt I
  have hext : Measurable extd := by
    apply measurable_pi_lambda; intro i
    by_cases h : i ∈ S
    · simp only [extd, h, dite_true]; exact measurable_pi_apply _
    · simp only [extd, h, dite_false]; exact measurable_const
  have hG : Measurable (fun w => H I v0 k (extd w)) := (measurable_H I hB hB0 v0 k).comp hext
  have hF' : Measurable
      (fun w : ({k} : Finset (Fin I.T)) → Ev I => F (w ⟨k, Finset.mem_singleton_self k⟩)) :=
    hF.comp (measurable_pi_apply _)
  have h3 := h2.comp hG hF'
  have e1 : (fun w => H I v0 k (extd w)) ∘ (fun z (i : S) => z i) = H I v0 k := by
    funext z; simp only [Function.comp, H]
    rw [vZ_congr I v0 _ z k]
    intro i hi
    have : i ∈ S := by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact hi
    simp [extd, this]
  rw [e1] at h3
  have := h3.integral_mul_eq_mul_integral (measurable_H I hB hB0 v0 k).aestronglyMeasurable
    (hF.comp (measurable_pi_apply k)).aestronglyMeasurable
  simp only [Function.comp_def] at this
  rw [show (fun z => H I v0 k z * F (z k)) = (H I v0 ↑k * fun z => F (z k)) from rfl, this,
    integral_eval I k F hF]

/-- virtual holding probability -/
noncomputable def mH (v0 : Bool) (k : ℕ) : ℝ := ∫ z, H I v0 k z ∂μZ I

lemma integrable_bdd01 {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (f : α → ℝ) (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) : Integrable f μ := by
  refine Integrable.mono' (integrable_const (1 : ℝ)) hf.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall (fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]; exact h1 x)

lemma measurable_SP (hB : I.B = 1) (hB0 : I.B0 = 1) (k : Fin I.T) : Measurable (SP I k) :=
  Measurable.ite (measurableSet_sp I hB hB0 k) measurable_const measurable_const
lemma measurable_BP (hB : I.B = 1) (hB0 : I.B0 = 1) (k : Fin I.T) : Measurable (BP I k) :=
  Measurable.ite (measurableSet_bp I hB hB0 k) measurable_const measurable_const
lemma measurable_SPs (hB : I.B = 1) (hB0 : I.B0 = 1) (k : Fin I.T) : Measurable (SPs I k) :=
  Measurable.ite (measurableSet_sp I hB hB0 k) measurable_snd.snd measurable_const
lemma measurable_BPb (hB : I.B = 1) (hB0 : I.B0 = 1) (k : Fin I.T) : Measurable (BPb I k) :=
  Measurable.ite (measurableSet_bp I hB hB0 k)
    ((WithTop.measurable_untopD 0).comp measurable_snd.fst) measurable_const

lemma SP_01 (k : Fin I.T) (e : Ev I) : 0 ≤ SP I k e ∧ SP I k e ≤ 1 := by
  unfold SP; split_ifs <;> norm_num
lemma BP_01 (k : Fin I.T) (e : Ev I) : 0 ≤ BP I k e ∧ BP I k e ≤ 1 := by
  unfold BP; split_ifs <;> norm_num

lemma mH_zero (v0 : Bool) : mH I v0 0 = if v0 then 1 else 0 := by
  show ∫ _z, (if v0 then (1:ℝ) else 0) ∂μZ I = _
  cases v0 <;> simp

lemma mH_succ (hB : I.B = 1) (hB0 : I.B0 = 1) (v0 : Bool) (k : Fin I.T) :
    mH I v0 (k + 1) = mH I v0 k * (1 - cc I k * Sp I k) + (1 - mH I v0 k) * (dd I k * Bp I k) := by
  have hH := measurable_H I hB hB0 v0 k
  have iH := integrable_bdd01 (μZ I) _ hH (H_nonneg I v0 k) (H_le_one I v0 k)
  have mSPk : Measurable (fun z : Fin I.T → Ev I => SP I k (z k)) :=
    (measurable_SP I hB hB0 k).comp (measurable_pi_apply k)
  have mBPk : Measurable (fun z : Fin I.T → Ev I => BP I k (z k)) :=
    (measurable_BP I hB hB0 k).comp (measurable_pi_apply k)
  have iHSP : Integrable (fun z => H I v0 k z * SP I k (z k)) (μZ I) :=
    integrable_bdd01 (μZ I) _ (hH.mul mSPk)
    (fun z => mul_nonneg (H_nonneg I v0 k z) (SP_01 I k (z k)).1)
    (fun z => mul_le_one₀ (H_le_one I v0 k z) (SP_01 I k (z k)).1 (SP_01 I k (z k)).2)
  have iHBP : Integrable (fun z => H I v0 k z * BP I k (z k)) (μZ I) :=
    integrable_bdd01 (μZ I) _ (hH.mul mBPk)
    (fun z => mul_nonneg (H_nonneg I v0 k z) (BP_01 I k (z k)).1)
    (fun z => mul_le_one₀ (H_le_one I v0 k z) (BP_01 I k (z k)).1 (BP_01 I k (z k)).2)
  have iBP : Integrable (fun z => BP I k (z k)) (μZ I) := integrable_bdd01 (μZ I) _ mBPk (fun z => (BP_01 I k (z k)).1)
    (fun z => (BP_01 I k (z k)).2)
  have e : ∀ z, H I v0 (k + 1) z =
      H I v0 k z - H I v0 k z * SP I k (z k) + (BP I k (z k) - H I v0 k z * BP I k (z k)) := by
    intro z; rw [H_succ]; ring
  simp only [mH]
  simp_rw [e]
  have iH' : Integrable (fun z => H I v0 k z) (μZ I) := iH
  have i1 : Integrable (fun z => H I v0 k z - H I v0 k z * SP I k (z k)) (μZ I) := iH'.sub iHSP
  have i2 : Integrable (fun z => BP I k (z k) - H I v0 k z * BP I k (z k)) (μZ I) := iBP.sub iHBP
  rw [integral_add i1 i2, integral_sub iH' iHSP, integral_sub iBP iHBP,
    indep_H I hB hB0 v0 k _ (measurable_SP I hB hB0 k), indep_H I hB hB0 v0 k _ (measurable_BP I hB hB0 k),
    integral_eval I k _ (measurable_BP I hB hB0 k), integral_SP I hB hB0 k, integral_BP I hB hB0 k]
  ring

lemma integrable_SPs (hB : I.B = 1) (hB0 : I.B0 = 1) (hOPT : Integrable I.OPT I.law)
    (hb : ∀ t : Fin I.T, ∀ᵐ p ∂(I.D t : Measure PriceTuple), (0 : WithTop ℝ) ≤ p.1)
    (k : Fin I.T) : Integrable (SPs I k) (ζ I k) := by
  have hf := (mp_x I k).integrable_comp_of_integrable (integrable_terms I hB hB0 hOPT hb k).1
  refine Integrable.mono' hf.norm (measurable_SPs I hB hB0 k).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall (fun e => ?_)
  rw [SPs_eq]
  simp only [Function.comp, Real.norm_eq_abs, abs_mul]
  have : |(if e.1.1 ≤ cc I k then (1:ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
  exact mul_le_of_le_one_left (by positivity) this

lemma integrable_BPb (hB : I.B = 1) (hB0 : I.B0 = 1) (hOPT : Integrable I.OPT I.law)
    (hb : ∀ t : Fin I.T, ∀ᵐ p ∂(I.D t : Measure PriceTuple), (0 : WithTop ℝ) ≤ p.1)
    (k : Fin I.T) : Integrable (BPb I k) (ζ I k) := by
  have hf := (mp_x I k).integrable_comp_of_integrable (integrable_terms I hB hB0 hOPT hb k).2
  refine Integrable.mono' hf.norm (measurable_BPb I hB hB0 k).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall (fun e => ?_)
  rw [BPb_eq]
  simp only [Function.comp, Real.norm_eq_abs, abs_mul]
  have : |(if e.1.1 ≤ dd I k then (1:ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
  exact mul_le_of_le_one_left (by positivity) this

/-- expected virtual profit from a deterministic virtual start -/
lemma integral_VP (hB : I.B = 1) (hB0 : I.B0 = 1) (hOPT : Integrable I.OPT I.law)
    (hb : ∀ t : Fin I.T, ∀ᵐ p ∂(I.D t : Measure PriceTuple), (0 : WithTop ℝ) ≤ p.1) (v0 : Bool) :
    Integrable (VP I v0) (μZ I) ∧
    ∫ z, VP I v0 z ∂μZ I = ∑ k : Fin I.T,
      (mH I v0 k * (cc I k * Av I k) - (1 - mH I v0 k) * (dd I k * Bv I k)) := by
  have hterm : ∀ k : Fin I.T, Integrable (fun z => H I v0 k z * SPs I k (z k)) (μZ I) ∧
      Integrable (fun z => H I v0 k z * BPb I k (z k)) (μZ I) ∧
      Integrable (fun z => BPb I k (z k)) (μZ I) := by
    intro k
    have hH := measurable_H I hB hB0 v0 k
    have hb1 : ∀ᵐ z ∂(μZ I), ‖H I v0 k z‖ ≤ 1 := Filter.Eventually.of_forall (fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (H_nonneg I v0 k z)]; exact H_le_one I v0 k z)
    refine ⟨?_, ?_, integrable_eval I k _ (integrable_BPb I hB hB0 hOPT hb k)⟩
    · exact (integrable_eval I k _ (integrable_SPs I hB hB0 hOPT hb k)).bdd_mul
        hH.aestronglyMeasurable hb1
    · exact (integrable_eval I k _ (integrable_BPb I hB hB0 hOPT hb k)).bdd_mul
        hH.aestronglyMeasurable hb1
  have hterm' : ∀ k : Fin I.T, Integrable (fun z => H I v0 k z * SPs I k (z k) -
      (BPb I k (z k) - H I v0 k z * BPb I k (z k))) (μZ I) :=
    fun k => (hterm k).1.sub ((hterm k).2.2.sub (hterm k).2.1)
  have e : ∀ z, VP I v0 z = ∑ k : Fin I.T,
      (H I v0 k z * SPs I k (z k) - (BPb I k (z k) - H I v0 k z * BPb I k (z k))) := by
    intro z; simp only [VP]; apply Finset.sum_congr rfl; intro k _; rw [vgain_eq]; ring
  have hint : Integrable (VP I v0) (μZ I) := by
    rw [show VP I v0 = fun z => ∑ k : Fin I.T,
      (H I v0 k z * SPs I k (z k) - (BPb I k (z k) - H I v0 k z * BPb I k (z k))) from funext e]
    exact integrable_finsetSum _ (fun k _ => hterm' k)
  refine ⟨hint, ?_⟩
  simp_rw [e]
  rw [integral_finsetSum _ (fun k _ => hterm' k)]
  apply Finset.sum_congr rfl; intro k _
  have h4 : Integrable (fun z => BPb I k (z k) - H I v0 k z * BPb I k (z k)) (μZ I) :=
    (hterm k).2.2.sub (hterm k).2.1
  rw [integral_sub (hterm k).1 h4,
    integral_sub (hterm k).2.2 (hterm k).2.1,
    indep_H I hB hB0 v0 k _ (measurable_SPs I hB hB0 k), indep_H I hB hB0 v0 k _ (measurable_BPb I hB hB0 k),
    integral_eval I k _ (measurable_BPb I hB hB0 k), integral_SPs I hB hB0 k, integral_BPb I hB hB0 k]
  simp only [mH]
  ring

end Expect


/-! ### The 2/3 - 1/3 mixture of virtual starts -/

section Mix
variable (I : Instance)

lemma bal_succ (k : Fin I.T) : bal I (k + 1) = bal I k + (Sp I k - Bp I k) := by
  simp [bal, Finset.sum_range_succ, ext, k.isLt]; ring

lemma hh_cc (hB : I.B = 1) (hB0 : I.B0 = 1) (k : ℕ) (hk : k ≤ I.T) : hh I k * cc I k = 1 / 3 := by
  have hm := hh_mem I hB hB0 k hk
  have : hh I k ≠ 0 := by linarith
  simp only [cc]; field_simp

lemma hh_dd (hB : I.B = 1) (hB0 : I.B0 = 1) (k : ℕ) (hk : k ≤ I.T) :
    (1 - hh I k) * dd I k = 1 / 3 := by
  have hm := hh_mem I hB hB0 k hk
  have : 1 - hh I k ≠ 0 := by linarith
  simp only [dd]; field_simp

lemma mixture (hB : I.B = 1) (hB0 : I.B0 = 1) (k : ℕ) (hk : k ≤ I.T) :
    (2 / 3) * mH I true k + (1 / 3) * mH I false k = hh I k := by
  induction k with
  | zero => simp [mH_zero, hh, bal]
  | succ k ih =>
    have hk' : k < I.T := by omega
    have h1 := mH_succ I hB hB0 true ⟨k, hk'⟩
    have h2 := mH_succ I hB hB0 false ⟨k, hk'⟩
    have hb := bal_succ I ⟨k, hk'⟩
    simp only at h1 h2 hb
    rw [h1, h2]
    have ih' := ih (by omega)
    have hc := hh_cc I hB hB0 k (by omega)
    have hd := hh_dd I hB hB0 k (by omega)
    have hh1 : hh I (k + 1) = hh I k - (1 / 3) * Sp I ⟨k, hk'⟩ + (1 / 3) * Bp I ⟨k, hk'⟩ := by
      simp only [hh, hb]; ring
    rw [hh1]
    linear_combination (1 - cc I k * Sp I ⟨k, hk'⟩ - dd I k * Bp I ⟨k, hk'⟩) * ih' -
      Sp I ⟨k, hk'⟩ * hc + Bp I ⟨k, hk'⟩ * hd

lemma mixture_profit (hB : I.B = 1) (hB0 : I.B0 = 1) (hOPT : Integrable I.OPT I.law)
    (hb : ∀ t : Fin I.T, ∀ᵐ p ∂(I.D t : Measure PriceTuple), (0 : WithTop ℝ) ≤ p.1) :
    (2 / 3) * ∫ z, VP I true z ∂μZ I + (1 / 3) * ∫ z, VP I false z ∂μZ I =
      (1 / 3) * I.expectedOPT := by
  rw [(integral_VP I hB hB0 hOPT hb true).2, (integral_VP I hB hB0 hOPT hb false).2,
    expectedOPT_eq I hB hB0 hOPT hb, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro k _
  have hm := mixture I hB hB0 k k.isLt.le
  have hc := hh_cc I hB hB0 k k.isLt.le
  have hd := hh_dd I hB hB0 k k.isLt.le
  simp only [Av, Bv] at *
  linear_combination (cc I k * (∫ x, sStar I x k * (x k).2 ∂I.law) +
    dd I k * ∫ x, bStar I x k * (x k).1.untopD 0 ∂I.law) * hm +
    (∫ x, sStar I x k * (x k).2 ∂I.law) * hc - (∫ x, bStar I x k * (x k).1.untopD 0 ∂I.law) * hd

end Mix


/-! ### The real algorithm -/

section Real
variable (I : Instance)

/-- default tuple -/
noncomputable def dP : PriceTuple := ((⊤ : WithTop ℝ), (0 : ℝ))

/-- step inputs reconstructed from a history -/
noncomputable def zOf (ω : Fin I.T → Seed I) (h : List PriceTuple) : Fin I.T → Ev I :=
  fun i => (ω i, h.getD i (dP))

/-- step inputs -/
def zip (ω : Fin I.T → Seed I) (x : Fin I.T → PriceTuple) : Fin I.T → Ev I := fun i => (ω i, x i)

/-- the decision rule: replay the virtual chain on the history and play the virtual action -/
noncomputable def pol (c : Bool) (ω : Fin I.T → Seed I) : Policy := fun h _ =>
  if hk : h.length - 1 < I.T then
    dec I ⟨h.length - 1, hk⟩ (vZ I c (zOf I ω h) (h.length - 1)) (zOf I ω h ⟨h.length - 1, hk⟩)
  else .skip

lemma pol_apply' (c : Bool) (ω : Fin I.T → Seed I) (x : Fin I.T → PriceTuple) (h : List PriceTuple)
    (k : ℕ) (hk : k < I.T) (hl : h.length - 1 = k)
    (hx : ∀ i : Fin I.T, i.val ≤ k → h.getD i dP = x i) (n : ℕ) :
    pol I c ω h n = dec I ⟨k, hk⟩ (vZ I c (zip I ω x) k) (zip I ω x ⟨k, hk⟩) := by
  subst hl
  simp only [pol, dif_pos hk]
  have hz : ∀ i : Fin I.T, i.val ≤ h.length - 1 → zOf I ω h i = zip I ω x i := by
    intro i hi; simp only [zOf, zip, hx i hi]
  rw [hz _ le_rfl, vZ_congr I c (zOf I ω h) (zip I ω x) _ (fun i hi => hz i hi.le)]

lemma pol_apply (c : Bool) (ω : Fin I.T → Seed I) (x : Fin I.T → PriceTuple) (k : ℕ) (hk : k < I.T)
    (n : ℕ) : pol I c ω ((List.ofFn x).take k ++ [x ⟨k, hk⟩]) n =
      dec I ⟨k, hk⟩ (vZ I c (zip I ω x) k) (zip I ω x ⟨k, hk⟩) := by
  apply pol_apply' I c ω x _ k hk
  · simp; omega
  · intro i hi
    rw [← take_succ_ofFn x k hk, List.getD_eq_getElem?_getD, List.getElem?_take,
      if_pos (by omega), List.getElem?_ofFn, dif_pos i.isLt]
    rfl

/-- the real run's state, as a recursion on the step inputs -/
noncomputable def rS (v0 : Bool) (z : Fin I.T → Ev I) : ℕ → ℕ × ℝ
  | 0 => (1, 0)
  | k + 1 => if hk : k < I.T then
      applyAction 1 (z ⟨k, hk⟩).2 (dec I ⟨k, hk⟩ (vZ I v0 z k) (z ⟨k, hk⟩)) (rS v0 z k).1
        (rS v0 z k).2
    else rS v0 z k

lemma st_eq_rS (c : Bool) (ω : Fin I.T → Seed I) (x : Fin I.T → PriceTuple) (k : ℕ)
    (hk : k ≤ I.T) : (st 1 (pol I c ω) 1 x k).inv = (rS I c (zip I ω x) k).1 ∧
      (st 1 (pol I c ω) 1 x k).profit = (rS I c (zip I ω x) k).2 := by
  induction k with
  | zero => simp [st_zero, rS]
  | succ k ih =>
    have hk' : k < I.T := by omega
    have h := st_succ_of_act 1 (pol I c ω) 1 x k hk' _ (pol_apply I c ω x k hk' _)
    rw [h.1, h.2, (ih (by omega)).1, (ih (by omega)).2]
    simp only [rS, dif_pos hk']
    exact ⟨rfl, rfl⟩

lemma dec_sell (k : Fin I.T) (v : Bool) (e : Ev I) (h : dec I k v e = .sell) : v = true ∧ sp I k e := by
  cases v <;> by_cases hs : sp I k e <;> by_cases hb : bp I k e <;> simp [dec, hs, hb] at h ⊢
lemma dec_buy (k : Fin I.T) (v : Bool) (e : Ev I) (h : dec I k v e = .buy) : v = false ∧ bp I k e := by
  cases v <;> by_cases hs : bp I k e <;> by_cases hb : sp I k e <;> simp [dec, hs, hb] at h ⊢

lemma bStar_ne_top (x : Fin I.T → PriceTuple) (k : Fin I.T) (h : bStar I x k = 1) : (x k).1 ≠ ⊤ := by
  unfold bStar obI at h; split_ifs at h with h1
  · exact h1.2.2
  · norm_num at h

lemma bp_ne_top (k : Fin I.T) (e : Ev I) (h : bp I k e) : e.2.1 ≠ ⊤ := by
  have := bStar_ne_top I _ k h.2
  rwa [xU_self] at this

/-- pathwise bound on the real profit -/
lemma rS_abs (v0 : Bool) (z : Fin I.T → Ev I) (k : ℕ) (hk : k ≤ I.T) :
    (rS I v0 z k).1 ≤ 1 ∧ |(rS I v0 z k).2| ≤
      ∑ i ∈ Finset.range k, ext (fun j => |SPs I j (z j)| + |BPb I j (z j)|) i := by
  induction k with
  | zero => simp [rS]
  | succ k ih =>
    have hk' : k < I.T := by omega
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    simp only [rS, dif_pos hk', Finset.sum_range_succ, ext, hk', dite_true]
    set e := z ⟨k, hk'⟩
    set α := dec I ⟨k, hk'⟩ (vZ I v0 z k) e
    obtain ⟨a1, -, a3⟩ := applyAction_one e.2 α (rS I v0 z k).1 (rS I v0 z k).2 ih1
    refine ⟨a1, ?_⟩
    rw [a3]
    have t1 : |(if α = .sell ∧ 0 < (rS I v0 z k).1 then e.2.2 else 0)| ≤ |SPs I ⟨k, hk'⟩ e| := by
      split_ifs with hs
      · have := (dec_sell I _ _ _ hs.1).2; simp [SPs, this]
      · simp
    have t2 : |(if α = .buy ∧ (rS I v0 z k).1 < 1 ∧ e.2.1 ≠ ⊤ then e.2.1.untopD 0 else 0)| ≤
        |BPb I ⟨k, hk'⟩ e| := by
      split_ifs with hs
      · have := (dec_buy I _ _ _ hs.1).2; simp [BPb, this]
      · simp
    have := abs_sub (((rS I v0 z k).2 + if α = .sell ∧ 0 < (rS I v0 z k).1 then e.2.2 else 0))
      (if α = .buy ∧ (rS I v0 z k).1 < 1 ∧ e.2.1 ≠ ⊤ then e.2.1.untopD 0 else 0)
    have := abs_add_le (rS I v0 z k).2 (if α = .sell ∧ 0 < (rS I v0 z k).1 then e.2.2 else 0)
    have hsum : ∑ i ∈ Finset.range k, (if h : i < I.T then
        |SPs I ⟨i, h⟩ (z ⟨i, h⟩)| + |BPb I ⟨i, h⟩ (z ⟨i, h⟩)| else 0) =
        ∑ i ∈ Finset.range k, ext (fun j => |SPs I j (z j)| + |BPb I j (z j)|) i := rfl
    rw [hsum]
    linarith

/-- pathwise: the real profit dominates the virtual profit when buying prices are nonnegative -/
lemma rS_ge (v0 : Bool) (z : Fin I.T → Ev I) (hz : ∀ k, (0 : WithTop ℝ) ≤ (z k).2.1) (k : ℕ)
    (hk : k ≤ I.T) :
    (rS I v0 z k).1 ≤ 1 ∧ (vZ I v0 z k = true → (rS I v0 z k).1 = 1) ∧
      ∑ i ∈ Finset.range k, ext (fun j => vgain I j (vZ I v0 z j) (z j)) i ≤ (rS I v0 z k).2 := by
  induction k with
  | zero => simp [rS, vZ]
  | succ k ih =>
    have hk' : k < I.T := by omega
    obtain ⟨ih1, ih2, ih3⟩ := ih (by omega)
    simp only [rS, dif_pos hk', Finset.sum_range_succ, ext, hk', dite_true, vZ]
    have hsum : ∑ i ∈ Finset.range k, (if h : i < I.T then
        vgain I ⟨i, h⟩ (vZ I v0 z i) (z ⟨i, h⟩) else 0) =
        ∑ i ∈ Finset.range k, ext (fun j => vgain I j (vZ I v0 z j) (z j)) i := rfl
    rw [hsum]
    set e := z ⟨k, hk'⟩ with he
    have hbe : 0 ≤ e.2.1.untopD 0 := untopD_nonneg (hz _)
    set n := (rS I v0 z k).1
    set r := (rS I v0 z k).2
    set S := ∑ i ∈ Finset.range k, ext (fun j => vgain I j (vZ I v0 z j) (z j)) i
    have hn : n = 0 ∨ n = 1 := by omega
    cases hv : vZ I v0 z k
    · -- virtually empty
      by_cases hbp : bp I ⟨k, hk'⟩ e
      · have hnt := bp_ne_top I _ e hbp
        have hdec : dec I ⟨k, hk'⟩ false e = .buy := by simp [dec, hbp]
        have hnx : nxt I ⟨k, hk'⟩ false e = true := by simp [nxt, hbp]
        have hg : vgain I ⟨k, hk'⟩ false e = - e.2.1.untopD 0 := by simp [vgain, BPb, hbp]
        rw [hdec, hnx, hg]
        rcases hn with h0 | h1
        · simp [applyAction, h0, hnt]; linarith
        · simp only [applyAction, h1]; simp; linarith
      · have hdec : dec I ⟨k, hk'⟩ false e = .skip := by simp [dec, hbp]
        have hnx : nxt I ⟨k, hk'⟩ false e = false := by simp [nxt, hbp]
        have hg : vgain I ⟨k, hk'⟩ false e = 0 := by simp [vgain, BPb, hbp]
        rw [hdec, hnx, hg]
        simp only [applyAction]; simp; exact ⟨ih1, ih3⟩
    · -- virtually holding
      have hn1 : n = 1 := ih2 hv
      by_cases hsp : sp I ⟨k, hk'⟩ e
      · have hdec : dec I ⟨k, hk'⟩ true e = .sell := by simp [dec, hsp]
        have hnx : nxt I ⟨k, hk'⟩ true e = false := by simp [nxt, hsp]
        have hg : vgain I ⟨k, hk'⟩ true e = e.2.2 := by simp [vgain, SPs, hsp]
        rw [hdec, hnx, hg]
        simp only [applyAction, hn1]; simp; linarith
      · have hdec : dec I ⟨k, hk'⟩ true e = .skip := by simp [dec, hsp]
        have hnx : nxt I ⟨k, hk'⟩ true e = true := by simp [nxt, hsp]
        have hg : vgain I ⟨k, hk'⟩ true e = 0 := by simp [vgain, SPs, hsp]
        rw [hdec, hnx, hg]
        simp only [applyAction]; simp; exact ⟨ih1, hn1, ih3⟩

end Real


/-! ### Assembly -/

section Main
variable (I : Instance)

/-- the initial coin: keep the copy virtually with probability `2/3` -/
noncomputable def coin : Measure Bool :=
  ENNReal.ofReal (2 / 3) • Measure.dirac true + ENNReal.ofReal (1 / 3) • Measure.dirac false

instance : IsProbabilityMeasure coin := ⟨by
  simp only [coin, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩

/-- the online algorithm -/
noncomputable def ALG : OnlineAlgorithm where
  Ω := Bool × (Fin I.T → Seed I)
  ν := coin.prod (Measure.pi fun _ => σ I)
  act := fun ω => pol I ω.1 ω.2

lemma measurable_zip : Measurable (fun w : (Fin I.T → Seed I) × (Fin I.T → PriceTuple) =>
    zip I w.1 w.2) := by
  apply measurable_pi_lambda; intro i
  exact ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)

lemma mp_unzip : MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow (Seed I) PriceTuple (Fin I.T))
    (μZ I) ((Measure.pi fun _ => σ I).prod I.law) :=
  measurePreserving_arrowProdEquivProdArrow (Seed I) PriceTuple (Fin I.T) (fun _ => σ I)
    (fun t => (I.D t : Measure PriceTuple))

lemma zip_unzip (z : Fin I.T → Ev I) :
    zip I (MeasurableEquiv.arrowProdEquivProdArrow (Seed I) PriceTuple (Fin I.T) z).1
      (MeasurableEquiv.arrowProdEquivProdArrow (Seed I) PriceTuple (Fin I.T) z).2 = z := by
  funext i; rfl

/-- integrating a function of the coin and the step inputs against the joint law -/
lemma joint_integral (F : Bool → (Fin I.T → Ev I) → ℝ) (hF : ∀ c, Measurable (F c))
    (Ψ : (Fin I.T → Ev I) → ℝ) (hΨ : Integrable Ψ (μZ I)) (hFΨ : ∀ c z, |F c z| ≤ Ψ z) :
    Integrable (fun q : (Bool × (Fin I.T → Seed I)) × (Fin I.T → PriceTuple) =>
        F q.1.1 (zip I q.1.2 q.2)) ((coin.prod (Measure.pi fun _ => σ I)).prod I.law) ∧
    ∫ q, F q.1.1 (zip I q.1.2 q.2) ∂((coin.prod (Measure.pi fun _ => σ I)).prod I.law) =
      (2 / 3) * ∫ z, F true z ∂μZ I + (1 / 3) * ∫ z, F false z ∂μZ I := by
  set P := Measure.pi fun _ : Fin I.T => σ I
  set g : Bool × ((Fin I.T → Seed I) × (Fin I.T → PriceTuple)) → ℝ :=
    fun y => F y.1 (zip I y.2.1 y.2.2)
  have hmA := measurePreserving_prodAssoc coin P I.law
  have hg_meas : Measurable g := by
    apply measurable_from_prod_countable_right
    intro c
    exact (hF c).comp (measurable_zip I)
  -- integrability of Ψ ∘ zip on P ⊗ law
  have hΨ' : Integrable (fun w : (Fin I.T → Seed I) × (Fin I.T → PriceTuple) => Ψ (zip I w.1 w.2))
      (P.prod I.law) := by
    have := (mp_unzip I).symm.integrable_comp_of_integrable hΨ
    convert this using 1
    funext w; rfl
  have hg_int : Integrable g (coin.prod (P.prod I.law)) := by
    have h1 := (measurePreserving_snd (μ := coin) (ν := P.prod I.law)).integrable_comp_of_integrable hΨ'
    refine Integrable.mono' h1 hg_meas.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall (fun y => by rw [Real.norm_eq_abs]; exact hFΨ _ _)
  have hcomp : (fun q : (Bool × (Fin I.T → Seed I)) × (Fin I.T → PriceTuple) =>
      F q.1.1 (zip I q.1.2 q.2)) = g ∘ MeasurableEquiv.prodAssoc := by
    funext q; rfl
  refine ⟨?_, ?_⟩
  · rw [hcomp]; exact hmA.integrable_comp_of_integrable hg_int
  · rw [hcomp]
    rw [show (∫ q, (g ∘ MeasurableEquiv.prodAssoc) q ∂((coin.prod P).prod I.law)) =
        ∫ y, g y ∂(coin.prod (P.prod I.law)) from hmA.integral_comp' g]
    rw [integral_prod g hg_int]
    have hsec : ∀ c, ∫ w, g (c, w) ∂(P.prod I.law) = ∫ z, F c z ∂μZ I := by
      intro c
      rw [← (mp_unzip I).integral_comp' (fun w => g (c, w))]
      simp only [g, zip_unzip]
    simp_rw [hsec]
    have hi : ∀ (b : Bool) (r : ℝ), Integrable (fun c => ∫ z, F c z ∂μZ I)
        (ENNReal.ofReal r • Measure.dirac b) :=
      fun b r => (Integrable.of_finite (μ := Measure.dirac b)).smul_measure ENNReal.ofReal_ne_top
    rw [coin, integral_add_measure (hi _ _) (hi _ _), integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]

lemma measurable_dec (hB : I.B = 1) (hB0 : I.B0 = 1) (k : Fin I.T) :
    Measurable (fun q : Ev I × Bool => dec I k q.2 q.1) := by
  apply measurable_from_prod_countable_left
  intro v
  cases v
  · simp only [dec, Bool.false_eq_true, if_false]
    exact Measurable.ite (measurableSet_bp I hB hB0 k) measurable_const measurable_const
  · simp only [dec, if_true]
    exact Measurable.ite (measurableSet_sp I hB hB0 k) measurable_const measurable_const

lemma measurable_rS (hB : I.B = 1) (hB0 : I.B0 = 1) (v0 : Bool) (k : ℕ) :
    Measurable (fun z => rS I v0 z k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    simp only [rS]
    split_ifs with hk
    · have h1 : Measurable (fun z : Fin I.T → Ev I => z ⟨k, hk⟩) := measurable_pi_apply _
      have h2 : Measurable (fun z : Fin I.T → Ev I => dec I ⟨k, hk⟩ (vZ I v0 z k) (z ⟨k, hk⟩)) :=
        (measurable_dec I hB hB0 ⟨k, hk⟩).comp (h1.prodMk (measurable_vZ I hB hB0 v0 k))
      exact measurable_applyAction' 1 _ _ _ _ h1.snd h2 ih.fst ih.snd
    · exact ih

lemma ae_buy_μZ (hb : ∀ t : Fin I.T, ∀ᵐ p ∂(I.D t : Measure PriceTuple), (0 : WithTop ℝ) ≤ p.1) :
    ∀ᵐ z ∂μZ I, ∀ k : Fin I.T, (0 : WithTop ℝ) ≤ (z k).2.1 := by
  rw [ae_all_iff]; intro k
  have h1 := measurePreserving_eval (ζ I) k
  have h2 : MeasurePreserving Prod.snd (ζ I k) (I.D k : Measure PriceTuple) := by
    unfold ζ; exact measurePreserving_snd
  have := (h2.comp h1).quasiMeasurePreserving.ae (hb k)
  exact this

theorem third_competitive (hB : I.B = 1) (hB0 : I.B0 = 1) (hOPT : Integrable I.OPT I.law)
    (hb : ∀ t : Fin I.T, ∀ᵐ p ∂(I.D t : Measure PriceTuple), (0 : WithTop ℝ) ≤ p.1) :
    ∃ A : OnlineAlgorithm, A.IntegrableFrom I I.B0 ∧
      (1 / 3 : ℝ) * I.expectedOPT ≤ A.expectedProfit I := by
  set Ψ : (Fin I.T → Ev I) → ℝ := fun z => ∑ k : Fin I.T, (|SPs I k (z k)| + |BPb I k (z k)|)
  have hΨ : Integrable Ψ (μZ I) := by
    refine integrable_finsetSum _ (fun k _ => ?_)
    exact (integrable_eval I k _ (integrable_SPs I hB hB0 hOPT hb k)).abs.add
      (integrable_eval I k _ (integrable_BPb I hB hB0 hOPT hb k)).abs
  have hbound : ∀ c z, |(rS I c z I.T).2| ≤ Ψ z := by
    intro c z
    have := (rS_abs I c z I.T le_rfl).2
    rw [sum_ext] at this
    exact this
  have hprof : (ALG I).profitFrom I I.B0 =
      fun q => (rS I q.1.1 (zip I q.1.2 q.2) I.T).2 := by
    funext q
    simp only [OnlineAlgorithm.profitFrom, ALG, hB, hB0, runFrom_eq_st]
    exact (st_eq_rS I q.1.1 q.1.2 q.2 I.T le_rfl).2
  have hJ := joint_integral I (fun c z => (rS I c z I.T).2)
    (fun c => (measurable_rS I hB hB0 c I.T).snd) Ψ hΨ hbound
  refine ⟨ALG I, ?_, ?_⟩
  · unfold OnlineAlgorithm.IntegrableFrom
    rw [hprof]
    exact hJ.1
  · unfold OnlineAlgorithm.expectedProfit OnlineAlgorithm.expectedProfitFrom
    rw [hprof]
    show (1 / 3 : ℝ) * I.expectedOPT ≤ ∫ q, (rS I q.1.1 (zip I q.1.2 q.2) I.T).2
      ∂((coin.prod (Measure.pi fun _ => σ I)).prod I.law)
    rw [hJ.2, ← mixture_profit I hB hB0 hOPT hb]
    have hae := ae_buy_μZ I hb
    have hmono : ∀ c, ∫ z, VP I c z ∂μZ I ≤ ∫ z, (rS I c z I.T).2 ∂μZ I := by
      intro c
      refine integral_mono_ae (integral_VP I hB hB0 hOPT hb c).1 ?_ ?_
      · exact hΨ.mono' (measurable_rS I hB hB0 c I.T).snd.aestronglyMeasurable
          (Filter.Eventually.of_forall (fun z => by rw [Real.norm_eq_abs]; exact hbound c z))
      · filter_upwards [hae] with z hz
        have := (rS_ge I c z hz I.T le_rfl).2.2
        rw [sum_ext] at this
        exact this
    have h1 := hmono true
    have h2 := hmono false
    linarith

end Main

end Third
end AsymTradingProphets

open AsymTradingProphets in
theorem solution (I : Instance) (hB : I.B = 1) (hB0 : I.B0 = 1)
    (hOPT : Integrable I.OPT I.law)
    (hb : ∀ t : Fin I.T, ∀ᵐ p ∂(I.D t : Measure PriceTuple), (0 : WithTop ℝ) ≤ p.1) :
    ∃ A : OnlineAlgorithm, A.IntegrableFrom I I.B0 ∧
      (1 / 3 : ℝ) * I.expectedOPT ≤ A.expectedProfit I :=
  AsymTradingProphets.Third.third_competitive I hB hB0 hOPT hb
