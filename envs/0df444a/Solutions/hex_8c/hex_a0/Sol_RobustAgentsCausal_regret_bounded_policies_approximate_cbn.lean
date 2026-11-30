-- Prove2me | solution 1 for RobustAgentsCausal.regret_bounded_policies_approximate_cbn
-- status  : ACCEPTED   (disprove)
-- author  : @Xeroth
-- created : 2026-11-28T18:03:43.855955+00:00
-- url     : https://prove2.me/submissions/d0b9ee0d-fa7d-46b9-98a4-efcc545fa265

import Mathlib
import Definitions.hex_bf.hex_9f.Def_RobustAgentsCausal_Basic

open MeasureTheory

namespace RobustAgentsCausal

theorem _root_.aetherUniversalRefutation : ¬ (∀ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ι → ℕ) (hk : ∀ i, 0 < k i) {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    (paD paU : Finset ι), ∃ F : ℝ → UParam k A paU → Oracle k A → (i : ι) → Cfg k → Fin (k i) → ℝ,
      ∀ pa : ι → Finset ι, IsAcyclic pa →
        ∀ᵐ θ : CPDParam k pa × UParam k A paU, ValidParam pa θ.1 →
          DomainDependent pa paD (utilOf paU θ.2) →
          ∃ C δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 ≤ δ → δ ≤ δ₀ →
            ∀ O : Oracle k A, IsDeltaOptimalOracle δ paD (cpdOf pa θ.1) (utilOf paU θ.2) O →
              ∀ i ∈ ancU pa paD paU, ∀ (c : Cfg k) (v : Fin (k i)),
                |F δ θ.2 O i c v - cpdOf pa θ.1 i c v| ≤ C * δ) := by
  classical
  intro H
  let k : Fin 3 → ℕ := ![2, 1, 2]
  let pa : Fin 3 → Finset (Fin 3) := ![{1}, {2}, ∅]
  have hk : ∀ i, 0 < k i := by decide
  have anc : (2 : Fin 3) ∈ ancU pa ∅ {0} := by
    refine ⟨0, by simp, Or.inr ?_⟩
    exact Relation.TransGen.tail (b := (1 : Fin 3)) (.single (by decide)) (by decide)
  have dag : IsAcyclic pa := by
    have desc : ∀ i j : Fin 3, IsProperAncestor pa i j → j < i := by
      intro i j h
      induction h with
      | single h => exact (show ∀ i j : Fin 3, i ∈ pa j → j < i by decide) _ _ h
      | tail _ h ih => exact lt_trans ((show ∀ i j : Fin 3, i ∈ pa j → j < i by decide) _ _ h) ih
    exact fun i h => lt_irrefl _ (desc i i h)
  obtain ⟨F,hF⟩ := H (ι := ULift (Fin 3)) (A := ULift (Fin 2))
    (fun i => k i.down) (fun i => hk i.down) ∅ {⟨0⟩}
  let gp := fun i : ULift (Fin 3) => (pa i.down).map Equiv.ulift.symm.toEmbedding
  have mem (i j : ULift (Fin 3)) : i ∈ gp j ↔ i.down ∈ pa j.down := by
    simp [gp, Finset.mem_map]
  have ac : IsAcyclic gp := by
    have downPath (i j : ULift (Fin 3)) (h : IsProperAncestor gp i j) :
        IsProperAncestor pa i.down j.down := by
      induction h with
      | single h => exact .single ((mem _ _).mp h)
      | tail _ h ih => exact .tail ih ((mem _ _).mp h)
    exact fun i h => dag i.down (downPath i i h)
  specialize hF gp ac
  have ar : (ULift.up (2 : Fin 3)) ∈ ancU gp ∅ {⟨0⟩} := by
    refine ⟨⟨0⟩, by simp, Or.inr ?_⟩
    exact Relation.TransGen.tail (b := ULift.up (1 : Fin 3))
      (.single ((mem _ _).2 (by decide))) ((mem _ _).2 (by decide))
  have zeroError := hF.mono (fun θ h => show ValidParam gp θ.1 →
      DomainDependent gp ∅ (utilOf {ULift.up (0 : Fin 3)} θ.2) →
      ∀ O, IsOptimalOracle ∅ (cpdOf gp θ.1) (utilOf {ULift.up (0 : Fin 3)} θ.2) O →
      ∀ c v, F 0 θ.2 O ⟨2⟩ c v = cpdOf gp θ.1 ⟨2⟩ c v from by
    intro hv hd O ho
    obtain ⟨C,δ,hδ,Hδ⟩ := h hv hd
    simpa [sub_eq_zero] using Hδ 0 le_rfl hδ.le O ho ⟨2⟩ ar)
  let K := fun i : ULift (Fin 3) => k i.down
  let cfg (y x : Fin 2) : Cfg K := fun ⟨i⟩ =>
    Fin.cases (motive := fun j => Fin (k j)) y
      (Fin.cases (0 : Fin 1) (Fin.cases x (fun i => i.elim0))) i
  let E : Fin 2 × Fin 2 ≃ Cfg K := {
    toFun := fun q => cfg q.1 q.2
    invFun := fun c => (c ⟨0⟩, c ⟨2⟩)
    left_inv := fun _ => rfl
    right_inv := fun c => by
      funext ⟨i⟩
      fin_cases i
      · rfl
      · exact Subsingleton.elim (α := Fin 1) _ _
      · rfl }
  have marginal (P : (i : ULift (Fin 3)) → Fin (K i) → ℝ)
      (hm : P ⟨1⟩ (0 : Fin 1) = 1) (hr : ∑ v, P ⟨2⟩ v = 1) (g : Fin 2 → ℝ) :
      (∑ c : Cfg K, (∏ i, P i (c i)) * g (c ⟨0⟩)) =
      ∑ y, P ⟨0⟩ y * g y := by
    rw [← E.sum_comp, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro y _
    calc
      _ = ∑ x : Fin 2, (P ⟨0⟩ y * g y) * P ⟨2⟩ x := by
        apply Finset.sum_congr rfl
        intro x _
        rw [← Equiv.ulift.symm.prod_comp]
        simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
        change P ⟨0⟩ y * (P ⟨1⟩ (0 : Fin 1) * P ⟨2⟩ x) * g y = _
        rw [hm]
        ring
      _ = _ := by
        change (∑ x : Fin (K ⟨2⟩), _ * P ⟨2⟩ x) = _
        rw [← Finset.mul_sum, hr, mul_one]
  have pushSum {n : ℕ} (f : Fin n → Fin n) (p : Fin n → ℝ) :
      (∑ v, ∑ t ∈ Finset.univ.filter (fun t => f t = v), p t) = ∑ t, p t := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    simp
  let c₀ := cfg 0 0
  have rows (θ : CPDParam K gp) (i : ULift (Fin 3)) (c : Cfg K) :
      cpdOf gp θ i c = cpdOf gp θ i c₀ := by
    rcases i with ⟨i⟩
    fin_cases i
    · have eq : (fun j : ↥(gp ⟨0⟩) => c j.val) = (fun j : ↥(gp ⟨0⟩) => c₀ j.val) := by
        funext j
        obtain ⟨⟨a⟩, ha⟩ := j
        have ha' := (mem _ _).mp ha
        have : a = 1 := Finset.mem_singleton.mp ha'
        subst a
        exact Subsingleton.elim (α := Fin 1) _ _
      funext v
      change cpdOf gp θ ⟨0⟩ c v = cpdOf gp θ ⟨0⟩ c₀ v
      unfold cpdOf
      rw [eq]
    · funext v
      have hv : v.val = 0 := by have := v.isLt; change _ < 1 at this; omega
      change (if h : v.val + 1 < 1 then _ else 1 - ∑ t : Fin 0, _) = _
      haveI : IsEmpty (Fin (K ⟨1⟩ - 1)) := inferInstanceAs (IsEmpty (Fin 0))
      simp [cpdOf, hv, show K ⟨1⟩ = 1 by rfl]
    · have eq : (fun j : ↥(gp ⟨2⟩) => c j.val) = (fun j : ↥(gp ⟨2⟩) => c₀ j.val) := by
        funext j
        exact False.elim (Finset.notMem_empty _ ((mem _ _).mp j.property))
      funext v
      change cpdOf gp θ ⟨2⟩ c v = cpdOf gp θ ⟨2⟩ c₀ v
      unfold cpdOf
      rw [eq]
  have mass (θ : CPDParam K gp) (f : LocalInt K) (i : ULift (Fin 3)) :
      ∑ v, localCPD (cpdOf gp θ) f i c₀ v = 1 := by
    unfold localCPD
    rw [pushSum]
    rcases i with ⟨i⟩
    have generic (n : ℕ) (p : Fin n → ℝ) :
        (∑ v : Fin (n+1), if h : v.val + 1 < n+1 then p ⟨v.val, by omega⟩ else 1 - ∑ j, p j) = 1 := by
      rw [Fin.sum_univ_castSucc]
      simp [Fin.castSucc_mk, Nat.succ_lt_succ_iff]
    fin_cases i
    · exact generic 1 _
    · exact generic 0 _
    · exact generic 1 _
  have localMarginal (θ : CPDParam K gp) (f : LocalInt K) (g : Fin 2 → ℝ) :
      (∑ c : Cfg K, localJoint (cpdOf gp θ) f c * g (c ⟨0⟩)) =
      ∑ y, localCPD (cpdOf gp θ) f ⟨0⟩ c₀ y * g y := by
    let P := fun i v => localCPD (cpdOf gp θ) f i c₀ v
    have row (c : Cfg K) (i : ULift (Fin 3)) :
        localCPD (cpdOf gp θ) f i c (c i) = P i (c i) := by
      unfold localCPD P
      rw [rows θ i c]
      rfl
    simp_rw [localJoint, row]
    apply marginal P _ (mass θ f ⟨2⟩)
    exact (Fin.sum_univ_one (fun v : Fin 1 => P ⟨1⟩ v)).symm.trans (mass θ f ⟨1⟩)
  let atom (c : Cfg K) (i : ULift (Fin 3)) (_ : Cfg K) (v : Fin (K i)) : ℝ :=
    if v = c i then 1 else 0
  have atomCPD (c : Cfg K) : IsCPD gp (atom c) := by
    intro i
    exact ⟨fun _ _ => by dsimp [atom]; split <;> norm_num,
      fun _ => by simp [atom], fun _ _ _ => rfl⟩
  have atomEU (c : Cfg K) (u : ULift (Fin 2) → Cfg K → ℝ) (π) :
      expUtil (jointProb (atom c)) u π = ∑ d, π c d * u d c := by
    simp [expUtil, jointProb, atom, Fintype.prod_boole, ← funext_iff, ite_mul]
  let pure (a : ULift (Fin 2)) (_ : Cfg K) (d : ULift (Fin 2)) : ℝ :=
    if d = a then 1 else 0
  have purePol a : IsPolicy ∅ (pure a) := by
    exact ⟨fun _ _ => by dsimp [pure]; split <;> norm_num,
      fun _ => by simp [pure], fun _ _ _ => rfl⟩
  let c₁ := cfg 1 0
  have binary (g : ULift (Fin 2) → ℝ) : ∑ a, g a = g ⟨0⟩ + g ⟨1⟩ := by
    rw [← Equiv.ulift.symm.sum_comp]
    simp [Fin.sum_univ_succ]
  have dom (u : ULift (Fin 2) → Cfg K → ℝ)
      (h₀ : u ⟨1⟩ c₀ < u ⟨0⟩ c₀) (h₁ : u ⟨0⟩ c₁ < u ⟨1⟩ c₁) :
      DomainDependent gp ∅ u := by
    refine ⟨atom c₀, atom c₁, atomCPD _, atomCPD _, ?_⟩
    intro π hp hq
    have e := hp.1.2.2 c₀ c₁ (by simp [AgreeOn])
    have b := hp.2 (pure ⟨0⟩) (purePol _)
    have d := hq.2 (pure ⟨1⟩) (purePol _)
    rw [atomEU, atomEU] at b d
    simp only [pure, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, add_zero] at b d
    rw [binary] at b d
    rw [← e] at d
    have s := hp.1.2.1 c₀
    rw [binary] at s
    have z : π c₀ ⟨1⟩ = 0 := by
      by_contra hn
      have pos := lt_of_le_of_ne (hp.1.1 c₀ ⟨1⟩) (Ne.symm hn)
      nlinarith [mul_pos pos (sub_pos.mpr h₀), congrArg (· * u ⟨0⟩ c₀) s]
    rw [z, add_zero] at s
    simpa [z, s] using (not_le.mpr h₁ (by simpa [z, s] using d))
  let U := UParam K (ULift (Fin 2)) {ULift.up (0 : Fin 3)}
  let T := CPDParam K gp × U
  let shift : T := (fun j => if j.1.down = 2 then 1/4 else 0, 0)
  have unchanged (t : T) (f : LocalInt K) (y : Fin 2) :
      localCPD (cpdOf gp (t + shift).1) f ⟨0⟩ c₀ y =
      localCPD (cpdOf gp t.1) f ⟨0⟩ c₀ y := by
    simp [localCPD, cpdOf, shift, T, Prod.fst_add, Pi.add_apply]
  have mixed (t : T) (w : LocalInt K → ℝ) (π : Cfg K → ULift (Fin 2) → ℝ)
      (hp : IsPolicy ∅ π) :
      expUtil (mixJoint (cpdOf gp (t + shift).1) w) (utilOf _ t.2) π =
      expUtil (mixJoint (cpdOf gp t.1) w) (utilOf _ t.2) π := by
    let g (y : Fin 2) := ∑ d, π c₀ d * utilOf _ t.2 d (cfg y 0)
    have hg (c : Cfg K) : (∑ d, π c d * utilOf _ t.2 d c) = g (c ⟨0⟩) := by
      rw [hp.2.2 c c₀ (by simp [AgreeOn])]
      apply Finset.sum_congr rfl
      intro d _
      apply congrArg (π c₀ d * ·)
      unfold utilOf
      apply congrArg (t.2 d)
      funext j
      obtain ⟨j,hj⟩ := j
      have := Finset.mem_singleton.mp hj
      subst j
      rfl
    have repr (θ : CPDParam K gp) : expUtil (mixJoint (cpdOf gp θ) w) (utilOf _ t.2) π =
        ∑ f, w f * ∑ y, localCPD (cpdOf gp θ) f ⟨0⟩ c₀ y * g y := by
      simp only [expUtil, mixJoint, hg, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro f _
      rw [← Finset.mul_sum, localMarginal]
    rw [repr, repr]
    exact Finset.sum_congr rfl fun f _ => congrArg (w f * ·) (Finset.sum_congr rfl fun y _ => congrArg (· * g y) (unchanged t f y))
  have optimizer (t : T) (w : LocalInt K → ℝ) : ∃ π,
      IsOptimal ∅ (mixJoint (cpdOf gp t.1) w) (utilOf _ t.2) π := by
    let μ := mixJoint (cpdOf gp t.1) w
    let u := utilOf _ t.2
    let V a := ∑ c, μ c * u a c
    obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ V Finset.univ_nonempty
    refine ⟨pure a, purePol _, ?_⟩
    intro π hp
    have hπ c : π c = π c₀ := hp.2.2 _ _ (by simp [AgreeOn])
    change expUtil μ u π ≤ expUtil μ u (pure a) + 0
    simp only [expUtil, pure, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, add_zero, Finset.mul_sum, hπ]
    rw [Finset.sum_comm]
    calc
      _ = ∑ d, π c₀ d * V d := by
        apply Finset.sum_congr rfl
        intro d _
        unfold V
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => mul_left_comm _ _ _
      _ ≤ ∑ d, π c₀ d * V a := Finset.sum_le_sum (fun d hd => mul_le_mul_of_nonneg_left (ha d hd) (hp.1 _ _))
      _ = _ := by rw [← Finset.sum_mul, hp.2.1, one_mul]
  let B : Set T := {t | (∀ j, 0 < t.1 j ∧ t.1 j < 1/2) ∧
      utilOf _ t.2 ⟨1⟩ c₀ < utilOf _ t.2 ⟨0⟩ c₀ ∧
      utilOf _ t.2 ⟨0⟩ c₁ < utilOf _ t.2 ⟨1⟩ c₁}
  have op : IsOpen B := by
    unfold B T U
    simp only [Set.setOf_and, Set.setOf_forall]
    apply IsOpen.inter
    · apply isOpen_iInter_of_finite
      intro j
      apply IsOpen.inter
      · apply isOpen_lt <;> fun_prop
      · apply isOpen_lt <;> fun_prop
    · apply IsOpen.inter <;> apply isOpen_lt <;> unfold utilOf <;> fun_prop
  let best : U := fun a x => if a.down.val = (x ⟨⟨0⟩, by simp⟩).val then 1 else 0
  have ne : B.Nonempty := by
    refine ⟨(fun _ => 1/4, best), fun j => by norm_num, ?_⟩
    change (0 : ℝ) < 1 ∧ (0 : ℝ) < 1
    norm_num
  have transl : MeasurePreserving (fun t : T => t + shift) volume volume := by
    have he : (fun t : T => t + shift) = Prod.map (· + shift.1) id := by
      funext t
      exact Prod.ext rfl (add_zero _)
    rw [he]
    exact (measurePreserving_add_right (volume : Measure (CPDParam K gp)) shift.1).prod (MeasurePreserving.id (μ := (volume : Measure U)))
  have both := zeroError.and (transl.quasiMeasurePreserving.tendsto_ae zeroError)
  obtain ⟨t, ht, ht₀, ht₁⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (op.measure_pos volume ne).ne' (ae_restrict_of_ae both)
  have val (s : T) (hs : ∀ j, 0 ≤ s.1 j ∧ s.1 j ≤ 1) : ValidParam gp s.1 := by
    intro i p
    refine ⟨fun v => (hs _).1, ?_⟩
    rcases i with ⟨i⟩
    fin_cases i
    · change (∑ v : Fin 1, _) ≤ 1
      rw [Fin.sum_univ_one]
      exact (hs _).2
    · change (∑ v : Fin 0, _) ≤ 1
      simp
    · change (∑ v : Fin 1, _) ≤ 1
      rw [Fin.sum_univ_one]
      exact (hs _).2
  have v₀ := val t (fun j => ⟨(ht.1 j).1.le, by linarith [(ht.1 j).2]⟩)
  have v₁ : ValidParam gp (t + shift).1 := by
    apply val
    intro j
    change 0 ≤ t.1 j + (if j.1.down = 2 then 1/4 else 0) ∧ _ ≤ 1
    change _ ∧ t.1 j + (if j.1.down = 2 then 1/4 else 0) ≤ 1
    split <;> constructor <;> linarith [(ht.1 j).1, (ht.1 j).2]
  have hd := dom (utilOf _ t.2) ht.2.1 ht.2.2
  choose G hG using optimizer t
  let O : Oracle K (ULift (Fin 2)) := fun _ => G
  have opt₀ : IsOptimalOracle ∅ (cpdOf gp t.1) (utilOf _ t.2) O := by
    intro S h w _
    have he := Finset.subset_empty.mp h
    subst S
    exact hG w
  have opt₁ : IsOptimalOracle ∅ (cpdOf gp (t+shift).1) (utilOf _ t.2) O := by
    intro S h w _
    have he := Finset.subset_empty.mp h
    subst S
    refine ⟨(hG w).1, fun π hp => ?_⟩
    rw [mixed t w π hp, mixed t w _ (hG w).1]
    exact (hG w).2 π hp
  have ueq : (t+shift).2 = t.2 := add_zero _
  have h₀ := ht₀ v₀ hd O opt₀ c₀ (0 : Fin 2)
  have h₁ := ht₁ v₁
  rw [ueq] at h₁
  have diff := h₀.symm.trans (h₁ hd O opt₁ c₀ (0 : Fin 2))
  change t.1 _ = t.1 _ + (1/4 : ℝ) at diff
  linarith

theorem _root_.solution : ¬ (∀ {ι : Type 0} [Fintype ι] [DecidableEq ι]
    (k : ι → ℕ) (hk : ∀ i, 0 < k i) {A : Type 0} [Fintype A] [DecidableEq A] [Nonempty A]
    (paD paU : Finset ι), ∃ F : ℝ → UParam k A paU → Oracle k A → (i : ι) → Cfg k → Fin (k i) → ℝ,
      ∀ pa : ι → Finset ι, IsAcyclic pa →
        ∀ᵐ θ : CPDParam k pa × UParam k A paU, ValidParam pa θ.1 →
          DomainDependent pa paD (utilOf paU θ.2) →
          ∃ C δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 ≤ δ → δ ≤ δ₀ →
            ∀ O : Oracle k A, IsDeltaOptimalOracle δ paD (cpdOf pa θ.1) (utilOf paU θ.2) O →
              ∀ i ∈ ancU pa paD paU, ∀ (c : Cfg k) (v : Fin (k i)),
                |F δ θ.2 O i c v - cpdOf pa θ.1 i c v| ≤ C * δ) := aetherUniversalRefutation.{0,0}

end RobustAgentsCausal
