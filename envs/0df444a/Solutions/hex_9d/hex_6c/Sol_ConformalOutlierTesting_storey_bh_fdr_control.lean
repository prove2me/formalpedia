-- Prove2me | solution 1 for ConformalOutlierTesting.storey_bh_fdr_control
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-29T00:42:15.087699+00:00
-- url     : https://prove2.me/submissions/73c8ccb2-1500-489d-9de8-ef046e8da5fe

import Mathlib
import Definitions.hex_a3.hex_97.Def_ConformalOutlierTesting_Basic

section
open Set ConformalOutlierTesting
open scoped Classical

namespace AetherStorey
theorem order_filter {m : ℕ} (p : Fin m → ℝ) (k : Fin m) (D : ℝ → Prop)
    (hD : ∀ x y, x ≤ y → D y → D x) :
    D (orderStat p k) ↔ k.val < (Finset.univ.filter fun j => D (p j)).card := by
  classical
  have eq : (Finset.univ.filter fun j => D (orderStat p j)).map (Tuple.sort p).toEmbedding =
      Finset.univ.filter fun j => D (p j) := by
    ext i
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    · intro h
      refine Finset.mem_map.mpr ⟨(Tuple.sort p).symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,
        Equiv.apply_symm_apply _ _⟩
      simpa [orderStat] using (Finset.mem_filter.mp h).2
  rw [← eq,Finset.card_map]
  apply Iff.symm
  apply Fin.lt_card_filter_univ_iff_apply_of_imp
  intro i j hij
  exact hD _ _ (Tuple.monotone_sort p hij)

theorem order_mono {m : ℕ} {p q : Fin m → ℝ} (hpq : p ≤ q) (k : Fin m) :
    orderStat p k ≤ orderStat q k := by
  let a := orderStat q k
  have leP := fun (x y : ℝ) (h : x ≤ y) (hy : y ≤ a) => h.trans hy
  apply (order_filter p k (fun x => x ≤ a) leP).2
  have lower := (order_filter q k (fun x => x ≤ a) leP).1 le_rfl
  exact lower.trans_le (Finset.card_le_card (Finset.monotone_filter_right _ fun i _ hi => (hpq i).trans hi))

theorem threshold {m : ℕ} (hm : 0 < m) (p : Fin m → ℝ) (α lam r : ℝ) (hl : lam < 1) :
    α*r/(m*storeyPi0 lam p) = α*(1-lam)*r/(1+storeyA lam p) := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hl' : 1-lam ≠ 0 := (sub_pos.mpr hl).ne'
  unfold storeyPi0
  field_simp
  <;> ring

theorem storey_count_antitone {m : ℕ} (hm : 0 < m) {α lam : ℝ} (hα : 0 ≤ α)
    (hl : lam < 1) : Antitone (@storeyCount m α lam) := by
  intro p q hpq
  have hA : storeyA lam p ≤ storeyA lam q :=
    Finset.card_le_card (Finset.monotone_filter_right _ fun i _ hi => hi.trans (hpq i))
  unfold storeyCount
  apply Finset.sup_mono
  apply Finset.monotone_filter_right
  intro r _ hr
  obtain ⟨hle,hlt⟩ := hr
  rw [threshold hm q _ _ _ hl] at hle
  rw [threshold hm p _ _ _ hl]
  refine ⟨(order_mono hpq _).trans (hle.trans ?_), (order_mono hpq _).trans_lt hlt⟩
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact_mod_cast Nat.add_le_add_left hA 1

theorem rej_card_eq_count {m : ℕ} (p : Fin m → ℝ) {α lam : ℝ} (hα : 0 ≤ α)
    (hl : lam < 1) : (storeyRej α lam p).card = storeyCount α lam p := by
  classical
  let R := storeyCount α lam p
  let th := fun (r : ℕ) => α*(r:ℝ)/(m*storeyPi0 lam p)
  have den : 0 ≤ (m:ℝ)*storeyPi0 lam p := by unfold storeyPi0; positivity
  have mono : Monotone th := fun a b hab =>
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hab) hα) den
  let D := fun r x => x ≤ th r ∧ x < lam
  have down r : ∀ x y, x ≤ y → D r y → D r x :=
    fun x y h hy => ⟨h.trans hy.1,h.trans_lt hy.2⟩
  let valid := Finset.univ.filter fun k : Fin m => D (k.val+1) (orderStat p k)
  have sup_eq : R = valid.sup (fun k => k.val+1) := by
    unfold R storeyCount valid D th
    simp only [Nat.cast_add,Nat.cast_one]
  let A := Finset.univ.filter fun i => D R (p i)
  have ifR (k : Fin m) : D R (orderStat p k) ↔ k.val < A.card := by
    rw [order_filter p k (D R) (down R)]
    apply Iff.of_eq
    apply congrArg (fun s : Finset (Fin m) => k.val < s.card)
    ext i
    simp [A]
  change A.card = R
  apply le_antisymm
  · by_contra! h
    have hcard : A.card ≤ m := by simpa using A.card_le_univ
    let k : Fin m := ⟨A.card-1,by omega⟩
    have hk : k.val + 1 = A.card := by dsimp [k]; omega
    have kth := (ifR k).2 (by omega)
    have vk : k ∈ valid := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      kth.1.trans (mono (by omega)),kth.2⟩
    have hs := Finset.le_sup (f := fun j : Fin m => j.val+1) vk
    rw [← sup_eq,hk] at hs
    omega
  · rw [sup_eq]
    apply Finset.sup_le
    intro k hk
    have v := (Finset.mem_filter.mp hk).2
    change D (k.val+1) (orderStat p k) at v
    have small : k.val+1 ≤ R := sup_eq ▸ Finset.le_sup (f := fun j : Fin m => j.val+1) hk
    have kth : D R (orderStat p k) := ⟨v.1.trans (mono small),v.2⟩
    exact (ifR k).1 kth

end AetherStorey
end

open MeasureTheory ProbabilityTheory Filter Topology Set BoundedContinuousFunction

namespace ConformalOutlierTesting

theorem _root_.solution {n m : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (ν : Fin m → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)] (I : Finset (Fin m))
    (hI : ∀ j ∈ I, ν j = μ) (K : ℕ) (hK1 : 1 ≤ K) (hKn : K ≤ n)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    fdr (scoreLaw (n := n) μ ν) (fun ω => storeyRej α ((K : ℝ) / (n + 1)) (margPvals ω)) I ≤ α := by
  classical
  have lower (s : Fin n → ℝ) (x : ℝ) : 1 / ((n : ℝ) + 1) ≤ margPval s x := by
    unfold margPval
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact le_add_of_nonneg_right (by positivity)
  by_cases hK : K = 1
  · subst K
    have empty (ω : (Fin n → ℝ) × (Fin m → ℝ)) :
        storeyRej α ((1 : ℕ) / ((n : ℝ) + 1)) (margPvals ω) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact (not_lt_of_ge (lower ω.1 (ω.2 i))) (by simpa [storeyRej, margPvals] using (Finset.mem_filter.mp hi).2.2)
    unfold fdr
    simp_rw [empty]
    simpa [fdp] using hα0.le
  · by_cases hEmpty : I = ∅
    · simpa [hEmpty, fdr, fdp] using hα0.le
    have rankAverage (B : Finset (Fin (n+1))) (s : Fin (n+1) → ℝ)
        (R A : Fin (n+1) → ℕ) (amin : ℕ) (c : ℝ) (hc : 0 ≤ c)
        (hR : ∀ j ∈ B, 0 < R j)
        (hmono : ∀ j ∈ B, ∀ k ∈ B, s j ≤ s k → R k ≤ R j)
        (hA : ∀ j ∈ B, amin ≤ A j)
        (hcut : ∀ j ∈ B,
          (((Finset.univ.filter fun k => s k ≤ s j).card : ℝ) / (n+1)) ≤
            c * R j / (1 + A j)) :
        (∑ j ∈ B, (1 : ℝ) / R j) ≤ (n+1) * c / (1+amin) := by
      by_cases hb : B.Nonempty
      · obtain ⟨k,hk,hm⟩ := B.exists_max_image s hb
        have hr : (0 : ℝ) < R k := by exact_mod_cast hR k hk
        have hcard : B.card ≤ (Finset.univ.filter fun j => s j ≤ s k).card :=
          Finset.card_le_card fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm j hj⟩
        have ha : (1 : ℝ) + amin ≤ 1 + A k := by exact_mod_cast Nat.add_le_add_left (hA k hk) 1
        have hh := (div_le_iff₀ (by positivity : (0 : ℝ) < n+1)).mp (hcut k hk)
        have hd : c * R k / (1 + A k) ≤ c * R k / (1 + amin) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) ha
        calc
          _ ≤ ∑ _j ∈ B, (1 : ℝ) / R k := Finset.sum_le_sum fun j hj =>
            one_div_le_one_div_of_le hr (by exact_mod_cast hmono j hj k hk (hm j hj))
          _ = (B.card : ℝ) / R k := by simp [div_eq_mul_inv]
          _ ≤ _ := by
            apply (div_le_iff₀ hr).2
            calc
              (B.card : ℝ) ≤ _ := Nat.cast_le.mpr hcard
              _ ≤ _ := hh
              _ ≤ _ := mul_le_mul_of_nonneg_right hd (by positivity)
              _ = _ := by ring
      · rw [Finset.not_nonempty_iff_eq_empty.mp hb, Finset.sum_empty]
        positivity

    let lam := (K : ℝ) / (n+1)
    have hl : lam < 1 := (div_lt_one (by positivity)).2 (by exact_mod_cast (by omega : K < n+1))
    have hn : (0:ℝ) < n+1 := by positivity
    have cancel : (n+1:ℝ) * (α * (1-lam)) = α * ((n+1:ℝ)-K) := by
      dsimp [lam]
      field_simp
      <;> ring
    cases m with
    | zero => exact False.elim (hEmpty (Subsingleton.elim _ _))
    | succ m =>
      have hm : 0 < m+1 := by omega
      let A := @storeyA (m+1) lam
      let R := @storeyCount (m+1) α lam
      let c := α * (1-lam)
      have mcard (S : (Fin (m+1) → ℝ) → Finset (Fin (m+1))) (hS : Measurable S) :
          Measurable (fun z => (S z).card) := (measurable_of_countable (f := Finset.card)).comp hS
      have mA : Measurable A := by
        apply mcard (fun z => Finset.univ.filter fun j => lam ≤ z j)
        apply measurable_finset_iff.mpr
        intro j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact measurableSet_setOfPred.mp (measurableSet_le measurable_const (measurable_pi_apply j))
      have mo (k : Fin (m+1)) : Measurable (fun z : Fin (m+1) → ℝ => orderStat z k) := by
        apply measurable_of_Iic
        intro t
        let S (z : Fin (m+1) → ℝ) := Finset.univ.filter fun j => z j ≤ t
        have ms : Measurable S := by
          apply measurable_finset_iff.mpr
          intro j
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact measurableSet_setOfPred.mp (measurableSet_le (measurable_pi_apply j) measurable_const)
        convert measurableSet_lt (measurable_const (a := k.val)) (mcard S ms) using 1
        ext z
        exact AetherStorey.order_filter z k (fun v => v ≤ t) (fun _ _ h h' => h.trans h')
      have maReal : Measurable (fun z => (A z : ℝ)) := (measurable_from_nat (f := fun k : ℕ => (k : ℝ))).comp mA
      have mR : Measurable R := by
        let S (z : Fin (m+1) → ℝ) := Finset.univ.filter fun k : Fin (m+1) =>
          orderStat z k ≤ c * ((k : ℕ) + 1 : ℝ) / (1 + (A z : ℝ)) ∧ orderStat z k < lam
        have ms : Measurable S := by
          apply measurable_finset_iff.mpr
          intro k
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact measurableSet_setOfPred.mp ((measurableSet_le (mo k)
            (measurable_const.div (measurable_const.add maReal))).inter
            (measurableSet_lt (mo k) measurable_const))
        convert (measurable_of_countable (f := fun s : Finset (Fin (m+1)) => s.sup (fun k => k.val+1))).comp ms using 1
        funext z
        simp only [R, storeyCount, S, Function.comp_apply, AetherStorey.threshold hm _ _ _ _ hl, c, A]

      have mRej : Measurable (storeyRej (m := m+1) α lam) := by
        apply measurable_finset_iff.mpr
        intro j
        simp only [storeyRej, Finset.mem_filter, Finset.mem_univ, true_and,
          AetherStorey.threshold hm _ _ _ _ hl]
        apply measurableSet_setOfPred.mp
        exact (measurableSet_le (measurable_pi_apply _) ((measurable_const.mul
          ((measurable_from_nat (f := fun k : ℕ => (k:ℝ))).comp mR)).div
          (measurable_const.add maReal))).inter (measurableSet_lt (measurable_pi_apply _) measurable_const)
      let F (i : Fin (m+1)) (p : Fin (m+1) → ℝ) : ℝ :=
        if i ∈ storeyRej α lam p then 1 / max 1 ((storeyRej α lam p).card : ℝ) else 0
      have mF (i) : Measurable (F i) :=
        (measurable_of_countable (f := fun s : Finset (Fin (m+1)) =>
          if i ∈ s then 1 / max 1 (s.card : ℝ) else 0)).comp mRej
      have intF {Ω : Type} [MeasurableSpace Ω] {M : Measure Ω} [IsFiniteMeasure M]
          {g : Ω → Fin (m+1) → ℝ} (hg : Measurable g) (i) : Integrable (fun z => F i (g z)) M := by
        apply Integrable.of_bound ((mF i).comp hg).aestronglyMeasurable 1
        apply ae_of_all
        intro z
        simp only [F, Function.comp_apply]
        split
        · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact div_le_one_of_le₀ (le_max_left _ _) (by positivity)
        · simp
      have hmarg : Measurable (@margPvals n (m+1)) := by
        apply measurable_pi_lambda
        intro j
        let cnt (z : (Fin n → ℝ) × (Fin (m+1) → ℝ)) := (Finset.univ.filter fun l => z.1 l ≤ z.2 j).card
        have mc : Measurable cnt := by
          have u (l : Fin n) : Measurable (fun z : (Fin n → ℝ) × (Fin (m+1) → ℝ) =>
              if z.1 l ≤ z.2 j then 1 else 0 : _ → ℕ) := Measurable.ite
            (measurableSet_le ((measurable_pi_apply _).comp measurable_fst)
              ((measurable_pi_apply _).comp measurable_snd)) measurable_const measurable_const
          convert Finset.measurable_sum Finset.univ (fun l _ => u l) using 1
          funext z
          simp [cnt]
        exact (measurable_const.add ((measurable_from_nat (f := fun k : ℕ => (k : ℝ))).comp mc)).div_const _
      let L := scoreLaw (n := n) μ ν
      letI : IsProbabilityMeasure L := by dsimp [L,scoreLaw]; infer_instance
      let H (p : Fin (m+1) → ℝ) := I.filter fun j => lam < p j
      let G (i : Fin (m+1)) (p : Fin (m+1) → ℝ) : ℝ :=
        if i ∈ H p then 1 / max 1 ((H p).card : ℝ) else 0
      have mH : Measurable H := by
        apply measurable_finset_iff.mpr
        intro j
        by_cases hj : j ∈ I
        · simp only [H, Finset.mem_filter, hj, true_and]
          exact measurableSet_setOfPred.mp (measurableSet_lt measurable_const (measurable_pi_apply _))
        · simp [H,hj,measurable_const]
      have mG (i) : Measurable (G i) :=
        (measurable_of_countable (f := fun s : Finset (Fin (m+1)) =>
          if i ∈ s then 1 / max 1 (s.card : ℝ) else 0)).comp mH
      have intG {Ω : Type} [MeasurableSpace Ω] {M : Measure Ω} [IsFiniteMeasure M]
          {g : Ω → Fin (m+1) → ℝ} (hg : Measurable g) (i) : Integrable (fun z => G i (g z)) M := by
        apply Integrable.of_bound ((mG i).comp hg).aestronglyMeasurable 1
        apply ae_of_all
        intro z
        simp only [G, Function.comp_apply]
        split
        · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact div_le_one_of_le₀ (le_max_left _ _) (by positivity)
        · simp
      change (∫ ω, fdp (storeyRej α lam (margPvals ω)) I ∂L) ≤ _
      have dec (p : Fin (m+1) → ℝ) : fdp (storeyRej α lam p) I = ∑ i ∈ I, F i p := by
        let R := storeyRej α lam p
        have e : I.filter (· ∈ R) = R ∩ I := by ext j; simp [and_comm]
        unfold fdp
        change ((R ∩ I).card : ℝ) / _ = _
        rw [← e, ← Finset.sum_boole (R := ℝ), Finset.sum_div]
        apply Finset.sum_congr rfl
        intro j _
        change (if j ∈ R then (1 : ℝ) else 0) / _ = if j ∈ R then 1 / _ else 0
        split <;> simp
      simp_rw [dec]
      rw [integral_finsetSum I (fun i _ => intF hmarg i)]
      calc
        _ ≤ ∑ i ∈ I, α * ∫ ω, G i (margPvals ω) ∂L := Finset.sum_le_sum fun i hi => ?_
        _ ≤ α := by
          rw [← Finset.mul_sum, ← integral_finsetSum I (fun i _ => intG hmarg i)]
          apply mul_le_of_le_one_right hα0.le
          calc
            _ ≤ ∫ _ω, (1:ℝ) ∂L := by
              apply integral_mono (integrable_finsetSum _ (fun i _ => intG hmarg i)) (integrable_const _)
              intro ω
              let p := margPvals ω
              change (∑ i ∈ I, if i ∈ H p then 1 / max 1 ((H p).card : ℝ) else 0) ≤ 1
              rw [← Finset.sum_filter]
              have he : I.filter (· ∈ H p) = H p := by ext j; simp [H,and_left_comm]
              rw [he,Finset.sum_const,nsmul_eq_mul, mul_one_div]
              exact div_le_one_of_le₀ (le_max_right _ _) (by positivity)
            _ = 1 := by simp
      let P := Measure.pi fun _ : Fin (n+1) => μ
      let T := Measure.pi fun j => ν (i.succAbove j)
      let Z := (Fin (n+1) → ℝ) × (Fin m → ℝ)
      let obs (a : Fin (n+1)) (z : Z) : (Fin n → ℝ) × (Fin (m+1) → ℝ) :=
        (z.1 ∘ a.succAbove, i.insertNth (z.1 a) z.2)
      have mp (a) : MeasurePreserving (obs a) (P.prod T) L := by
        have hν := measurePreserving_piFinSuccAbove ν i
        rw [hI i hi] at hν
        have hs := Measure.measurePreserving_swap.comp
          (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) a)
        exact ((MeasurePreserving.id _).prod hν.symm).comp
          ((measurePreserving_prodAssoc _ _ _).comp (hs.prod (MeasurePreserving.id T)))
      let W (a : Fin (n+1)) (z : Z) := margPvals (obs a z)
      have mw (a) : Measurable (W a) := hmarg.comp (mp a).measurable
      let cnt (x : Fin (n+1) → ℝ) (t : ℝ) := (Finset.univ.filter fun l => x l ≤ t).card
      let remc (x : Fin (n+1) → ℝ) (a : Fin (n+1)) (t : ℝ) :=
        (Finset.univ.filter fun l => x (a.succAbove l) ≤ t).card
      have cntEq (x) (a) (t) : cnt x t = (if x a ≤ t then 1 else 0) + remc x a t := by
        calc
          _ = ∑ j, (if x j ≤ t then 1 else 0 : ℕ) := by simp [cnt]
          _ = _ := by rw [Fin.sum_univ_succAbove _ a]; simp [remc]
      have wi (a) (z : Z) : W a z i = (cnt z.1 (z.1 a) : ℝ) / (n+1) := by
        rw [cntEq z.1 a]
        simp [W,obs,margPvals,margPval,remc]
      have monoW (z : Z) (a b) (hab : z.1 a ≤ z.1 b) : W a z ≤ W b z := by
        intro j
        induction j using Fin.succAboveCases i
        · rw [wi,wi]
          apply div_le_div_of_nonneg_right _ (by positivity)
          apply Nat.cast_le.mpr
          exact Finset.card_le_card (show
            (Finset.univ.filter fun l => z.1 l ≤ z.1 a) ⊆
            (Finset.univ.filter fun l => z.1 l ≤ z.1 b) by
              intro l hl
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hl).2.trans hab⟩)
        · rename_i j
          have ea := cntEq z.1 a (z.2 j)
          have eb := cntEq z.1 b (z.2 j)
          have le : remc z.1 a (z.2 j) ≤ remc z.1 b (z.2 j) := by
            by_cases hb : z.1 b ≤ z.2 j
            · simp [hb,hab.trans hb] at ea eb
              omega
            · simp [hb] at eb
              split at ea <;> omega
          simp only [W,obs,margPvals,Fin.insertNth_apply_succAbove,margPval,Function.comp_apply]
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact add_le_add_right (Nat.cast_le.mpr le) _

      have pt (z : Z) : (∑ a, F i (W a z)) ≤ α * ∑ a, G i (W a z) := by
        let B := Finset.univ.filter fun a => i ∈ storeyRej α lam (W a z)
        let D := (I.erase i).filter fun j => K ≤ cnt z.1 ((obs (0 : Fin (n+1)) z).2 j)
        have same (a : Fin (n+1)) (j : Fin (m+1)) (hj : j ≠ i) :
            (obs a z).2 j = (obs 0 z).2 j := by
          induction j using Fin.succAboveCases i
          · contradiction
          · simp [obs]
        have pv (a : Fin (n+1)) (j : Fin (m+1)) :
            W a z j = (1 + (remc z.1 a ((obs a z).2 j) : ℝ)) / (n+1) := rfl
        have amin (a) : D.card ≤ A (W a z) := by
          apply Finset.card_le_card
          intro j hj
          obtain ⟨hj,hk⟩ := Finset.mem_filter.mp hj
          have ne := (Finset.mem_erase.mp hj).1
          rw [← same a j ne] at hk
          have eq := cntEq z.1 a ((obs a z).2 j)
          have hn' : K ≤ 1 + remc z.1 a ((obs a z).2 j) := by split at eq <;> omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [pv]; apply div_le_div_of_nonneg_right _ hn.le; exact_mod_cast hn'⟩
        have rb := rankAverage B z.1 (fun a => R (W a z)) (fun a => A (W a z)) D.card c
          (mul_nonneg hα0.le (sub_nonneg.mpr hl.le))
          (fun a ha => by
            change 0 < storeyCount α lam (W a z)
            rw [← AetherStorey.rej_card_eq_count _ hα0.le hl]
            exact Finset.card_pos.mpr ⟨i,(Finset.mem_filter.mp ha).2⟩)
          (fun a _ b _ hab => AetherStorey.storey_count_antitone hm hα0.le hl (monoW z a b hab))
          (fun a _ => amin a)
          (by
            intro a ha
            have h := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).2).2.1
            rw [AetherStorey.threshold hm _ _ _ _ hl,wi] at h
            exact h)
        have fb : (∑ a, F i (W a z)) ≤ ∑ a ∈ B, 1 / (R (W a z) : ℝ) := by
          rw [Finset.sum_filter]
          apply Finset.sum_le_sum
          intro a _
          simp only [F]
          split
          · rename_i h
            have pos := Finset.card_pos.mpr ⟨i,h⟩
            rw [AetherStorey.rej_card_eq_count _ hα0.le hl] at pos ⊢
            exact one_div_le_one_div_of_le (by exact_mod_cast pos) (le_max_right _ _)
          · exact le_rfl
        let E := Finset.univ.filter fun a => K < cnt z.1 (z.1 a)
        have countE : n+1-K ≤ E.card := by
          let k : Fin (n+1) := ⟨K,by omega⟩
          have small : (Finset.univ.filter fun a => z.1 a < orderStat z.1 k).card ≤ K := by
            by_contra! h
            exact (lt_irrefl _) ((AetherStorey.order_filter z.1 k (· < orderStat z.1 k)
              (fun _ _ h₁ h₂ => h₁.trans_lt h₂)).2 h)
          have sub : (Finset.univ.filter fun a => ¬ K < cnt z.1 (z.1 a)) ⊆
              (Finset.univ.filter fun a => z.1 a < orderStat z.1 k) := by
            intro a ha
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_not_ge fun h =>
              (Finset.mem_filter.mp ha).2 ((AetherStorey.order_filter z.1 k (· ≤ z.1 a)
                (fun _ _ h₁ h₂ => h₁.trans h₂)).1 h)⟩
          have sum := Finset.card_filter_add_card_filter_not (s := Finset.univ)
            (fun a => K < cnt z.1 (z.1 a))
          simp only [Finset.card_univ,Fintype.card_fin] at sum
          change n+1-K ≤ (Finset.univ.filter fun a => K < cnt z.1 (z.1 a)).card
          have := (Finset.card_le_card sub).trans small
          omega
        have share (a) (ha : a ∈ E) : 1 / (1 + (D.card : ℝ)) ≤ G i (W a z) := by
          have hh : i ∈ H (W a z) := Finset.mem_filter.mpr ⟨hi, by
            rw [wi]; apply (div_lt_div_iff_of_pos_right hn).2; exact_mod_cast (Finset.mem_filter.mp ha).2⟩
          have sub : H (W a z) ⊆ insert i D := by
            intro j hj
            by_cases ne : j = i
            · simp [ne]
            apply Finset.mem_insert_of_mem
            obtain ⟨hj,ht⟩ := Finset.mem_filter.mp hj
            apply Finset.mem_filter.mpr
            refine ⟨Finset.mem_erase.mpr ⟨ne,hj⟩,?_⟩
            rw [pv] at ht
            have lt := (div_lt_div_iff_of_pos_right hn).1 ht
            have kk : K < 1 + remc z.1 a ((obs a z).2 j) := by exact_mod_cast lt
            rw [← same a j ne]
            have eq := cntEq z.1 a ((obs a z).2 j)
            omega
          have sz := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
          simp only [G,if_pos hh]
          apply one_div_le_one_div_of_le (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
          apply max_le (by linarith [Nat.cast_nonneg (α := ℝ) D.card])
          exact_mod_cast (by omega : (H (W a z)).card ≤ 1+D.card)
        calc
          _ ≤ _ := fb.trans rb
          _ = α * (((n+1:ℝ)-K) / (1+(D.card:ℝ))) := by rw [show (n+1:ℝ)*c = _ from cancel]; ring
          _ ≤ _ := by
            apply mul_le_mul_of_nonneg_left _ hα0.le
            calc
              _ ≤ (E.card:ℝ) / (1+(D.card:ℝ)) := by
                apply div_le_div_of_nonneg_right _ (by positivity)
                have hnat : n+1 ≤ E.card + K := by omega
                exact sub_le_iff_le_add.mpr (by exact_mod_cast hnat)
              _ = ∑ _a ∈ E, 1 / (1+(D.card:ℝ)) := by simp [div_eq_mul_inv]
              _ ≤ _ := Finset.sum_le_sum share
              _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
                intro a _ _; simp only [G]; split <;> positivity)
      have eqint (a) (J : (Fin (m+1) → ℝ) → ℝ) (hJ : Measurable J) :
          (∫ z, J (W a z) ∂P.prod T) = ∫ ω, J (margPvals ω) ∂L := by
        rw [← (mp a).map_eq]
        exact (integral_map (mp a).measurable.aemeasurable (hJ.comp hmarg).aestronglyMeasurable).symm
      have v := integral_mono (integrable_finsetSum _ (fun a _ => intF (M := P.prod T) (mw a) i))
        ((integrable_finsetSum _ (fun a _ => intG (M := P.prod T) (mw a) i)).const_mul α) pt
      rw [integral_const_mul, integral_finsetSum _ (fun a _ => intG (M := P.prod T) (mw a) i),
        integral_finsetSum _ (fun a _ => intF (M := P.prod T) (mw a) i)] at v
      simp only [eqint _ _ (mF i),eqint _ _ (mG i),Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ] at v
      rw [mul_left_comm α] at v
      exact le_of_mul_le_mul_left v hn

end ConformalOutlierTesting
