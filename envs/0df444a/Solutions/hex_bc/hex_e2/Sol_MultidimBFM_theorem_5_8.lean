-- Prove2me | solution 1 for MultidimBFM.theorem_5_8
-- status  : ACCEPTED   (disprove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:19:28.134428+00:00
-- url     : https://prove2.me/submissions/5f96582e-9c21-4494-ad75-c9693ca380f1

import Mathlib
import Definitions.hex_89.hex_f4.Def_MultidimBFM_OracleMechs
open MultidimBFM
open SantaClausNSW.MaxMin

open Finset
set_option maxHeartbeats 1000000
variable {n : ℕ} (a b d : Fin n)

private def seller (e : Fin n) : Fin 2 := if e = b then 1 else 0
private noncomputable def worth (e : Fin n) : ℝ :=
  if e = a then 8 else if e = b then 1 else if e = d then 2 / n else 1 / (n : ℝ)^2
private noncomputable def value5 (S : Finset (Fin n)) : ℝ := ∑ e ∈ S, worth a b d e
private def small5 : Finset (Fin n) := (univ.erase a).erase b
private def mark (i : Fin 2) := if i = 0 then a else b
private noncomputable def ask : Profile n 2 := fun i S => if mark a b i ∈ S then 1 / 2 else 0
private noncomputable def menu (i : Fin 2) := ({ask a b i} : Set (CostFn n))
private noncomputable def app5 := optOf (seller b) (value5 a b d) 1

private theorem g0 : G (seller b) 0 = univ.erase b := by
  ext e
  by_cases h : e = b <;> simp [G, seller, h]

private theorem g1 : G (seller b) 1 = {b} := by
  ext e
  by_cases h : e = b <;> simp [G, seller, h]

private theorem unique5 {c} (hc : InClass (menu a b) c) : c = ask a b := by
  funext i
  exact hc i

private theorem valid5 (hab : a ≠ b) (i) : menu a b i ⊆ additiveCostClass (seller b) i := by
  intro f hf
  obtain rfl : f = ask a b i := hf
  have hm : mark a b i ∈ G (seller b) i := by
    rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
    · simp [mark, g0, hab]
    · simp [mark, g1]
  refine ⟨fun e => if e = mark a b i then 1 / 2 else 0, fun e => by dsimp only; split <;> norm_num, ?_⟩
  intro S
  simp [ask, hm]

private theorem total5 (hab : a ≠ b) (S : Finset (Fin n)) :
    totalCost (seller b) (ask a b) S = (if a ∈ S then (1 : ℝ) / 2 else 0) +
      (if b ∈ S then (1 : ℝ) / 2 else 0) := by
  rw [totalCost, show (univ : Finset (Fin 2)) = {0,1} by decide]
  simp [ask, mark, g0, g1, hab]

private theorem nn5 (e : Fin n) : 0 ≤ worth a b d e := by
  unfold worth
  split_ifs <;> positivity

private theorem valuation5 : IsValuation (value5 a b d) :=
  ⟨by simp [value5], fun _ => sum_nonneg fun i _ => nn5 a b d i⟩

private theorem mono5 : IsMonotone (value5 a b d) :=
  fun _ _ h => sum_le_sum_of_subset_of_nonneg h (fun i _ _ => nn5 a b d i)

private theorem smallValue (hn : 5 < n) (hda : d ≠ a) (hdb : d ≠ b) :
    value5 a b d (small5 a b) ≤ 3 / n := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hd : d ∈ small5 a b := by simp [small5, hda, hdb]
  rw [value5, ← add_sum_erase _ _ hd]
  have hh (e) (he : e ∈ (small5 a b).erase d) : worth a b d e = 1 / (n : ℝ)^2 := by
    simp only [small5, mem_erase, mem_univ] at he
    simp [worth, he.1, he.2.1, he.2.2.1]
  rw [sum_congr rfl hh, sum_const, nsmul_eq_mul, show worth a b d d = 2 / n by simp [worth, hda, hdb]]
  have hc : (((small5 a b).erase d).card : ℝ) ≤ n := by
    exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin _)
  refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_right hc (by positivity)) _) ?_
  field_simp
  linarith

private theorem member5 (hab : a ≠ b) (hn : 5 < n) (hda : d ≠ a) (hdb : d ≠ b) :
    small5 a b ∈ polyFamily (seller b) (value5 a b d) 1 0 := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hd : d ∈ small5 a b := by simp [small5, hda, hdb]
  apply mem_filter.mpr
  refine ⟨mem_powerset.mpr ?_, ?_⟩
  · rw [g0]
    exact fun e he => mem_erase.mpr ⟨(mem_erase.mp he).1, mem_univ _⟩
  have hw (e : Fin n) : 1 ≤ polyWt (value5 a b d) 1 e := by
    have hw' : 0 < value5 a b d {e} := by
      rw [value5, sum_singleton, worth]; split_ifs <;> positivity
    unfold polyWt
    exact_mod_cast Int.add_one_le_of_lt (Int.ceil_pos.mpr (by positivity :
      (0 : ℝ) < 2 * n * value5 a b d {e} / 1))
  have hwd : 4 ≤ polyWt (value5 a b d) 1 d := by
    apply le_trans _ (Int.le_ceil _)
    simp [value5, worth, hda, hdb]
    field_simp
    linarith
  rw [← add_sum_erase _ _ hd]
  have hc : ((small5 a b).erase d).card = n - 3 := by
    rw [card_erase_of_mem hd, small5, card_erase_of_mem (by simp [Ne.symm hab]),
      card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    omega
  have hs := sum_le_sum (s := (small5 a b).erase d) (fun e _ => hw e)
  rw [sum_const, hc, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega : 3 ≤ n)] at hs
  push_cast at hs
  linarith

private theorem approx5 : IsOptApprox (seller b) (menu a b) (value5 a b d) 1 1 (app5 a b d) := by
  intro i ci _
  simp [app5]

private theorem appBig (hab : a ≠ b) : 8 ≤ app5 a b d 0 (ask a b 0) := by
  let F := (G (seller b) 0).powerset.filter (fun S => ask a b 0 S ≤ 1)
  have hm : ({a} : Finset (Fin n)) ∈ F := by norm_num [F, g0, hab, ask, mark]
  rw [app5, optOf, fmax, dif_pos (show F.Nonempty from ⟨_, hm⟩)]
  exact (show (8 : ℝ) = value5 a b d {a} by simp [value5, worth]).trans_le (le_sup' _ hm)

private theorem appSmall (hab : a ≠ b) : app5 a b d 1 (ask a b 1) = 1 := by
  let F := (G (seller b) 1).powerset.filter (fun S => ask a b 1 S ≤ 1)
  have hm : ({b} : Finset (Fin n)) ∈ F := by norm_num [F, g1, ask, mark]
  have hb : value5 a b d {b} = 1 := by simp [value5, worth, Ne.symm hab]
  rw [app5, optOf, fmax, dif_pos (show F.Nonempty from ⟨_, hm⟩)]
  refine le_antisymm ?_ (hb.symm.trans_le (le_sup' _ hm))
  apply sup'_le
  intro S hS
  have he := mem_powerset.mp (mem_filter.mp hS).1
  rw [g1] at he
  exact (mono5 a b d _ _ he).trans_eq hb

private theorem polyExists : ∃ ts, IsPolyTSel (seller b) (menu a b) (value5 a b d) (app5 a b d) ts := by
  classical
  let F := fun w c i => polyFamily (seller b) (value5 a b d) (targetVal (app5 a b d) w c) i
  have get (w c i) : ∃ S, (F w c i).Nonempty → S ∈ F w c i ∧
      ∀ T ∈ F w c i, c i S ≤ c i T := by
    by_cases h : (F w c i).Nonempty
    · obtain ⟨S, hS, hs⟩ := exists_min_image (F w c i) (c i) h
      exact ⟨S, fun _ => ⟨hS, hs⟩⟩
    · exact ⟨∅, fun hn => (h hn).elim⟩
  choose ts ht using get
  exact ⟨ts, fun w c i _ _ => ht w c i⟩

private theorem weightLow (hn : 5 < n) (hab : a ≠ b) {z : ℝ} (hz : 8 ≤ z) :
    polyWt (value5 a b d) z b < n := by
  have hp : (5 : ℝ) < n := by exact_mod_cast hn
  have hb : value5 a b d {b} = 1 := by simp [value5, worth, Ne.symm hab]
  unfold polyWt
  refine lt_trans (Int.ceil_lt_add_one _) ?_
  rw [hb, mul_one]
  rw [← lt_sub_iff_add_lt, div_lt_iff₀ (by linarith : 0 < z)]
  nlinarith

private theorem polyBound (hn : 5 < n) (hab : a ≠ b) (hda : d ≠ a) (hdb : d ≠ b)
    (ts) (ht : IsPolyTSel (seller b) (menu a b) (value5 a b d) (app5 a b d) ts) (w) :
    value5 a b d ((polyMech (seller b) (value5 a b d) 1 (app5 a b d) ts w).alloc (ask a b)) ≤
      3 / n := by
  let z := targetVal (app5 a b d) w (ask a b)
  let W := univ.filter fun i => w i = true ∧
    (polyFamily (seller b) (value5 a b d) z i).Nonempty ∧ ask a b i (ts w (ask a b) i) ≤ 1
  have hp : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hcase (i : Fin 2) (hi : i ∈ W) (hz : 0 < z) :
      value5 a b d (ts w (ask a b) i) ≤ 3 / n := by
    have him := (mem_filter.mp hi).2
    have htarget : ∃ j, w j = false ∧ z = app5 a b d j (ask a b j) := by
      let D := univ.filter (fun j => w j = false)
      have hD : D.Nonempty := by
        by_contra hno
        have hzero : z = 0 := by unfold z targetVal fmax; exact dif_neg hno
        exact hz.ne' hzero
      obtain ⟨j, hj, he⟩ := exists_mem_eq_sup' hD (fun j => app5 a b d j (ask a b j))
      exact ⟨j, (mem_filter.mp hj).2, (dif_pos hD).trans he⟩
    obtain ⟨j, hj, hjz⟩ := htarget
    have hne : i ≠ j := by intro h; rw [← h, him.1] at hj; contradiction
    have ht' := ht w (ask a b) i (fun _ => rfl) him.1 him.2.1
    change ts w (ask a b) i ∈ polyFamily (seller b) (value5 a b d) z i ∧
      ∀ S ∈ polyFamily (seller b) (value5 a b d) z i, _ at ht'
    obtain ⟨hs, hw⟩ := mem_filter.mp ht'.1
    have hsub := mem_powerset.mp hs
    rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
    · have hj1 : j = 1 := by omega
      rw [hj1, appSmall a b d hab] at hjz
      have hm : small5 a b ∈ polyFamily (seller b) (value5 a b d) z 0 := by
        rw [hjz]; exact member5 a b d hab hn hda hdb
      have hmin := ht'.2 _ hm
      have hnot : a ∉ ts w (ask a b) 0 := by
        intro ha
        norm_num [ask, mark, ha, small5] at hmin
      rw [g0] at hsub
      refine (mono5 a b d _ (small5 a b) ?_).trans (smallValue a b d hn hda hdb)
      intro e he
      exact mem_erase.mpr ⟨(mem_erase.mp (hsub he)).1, mem_erase.mpr
        ⟨fun heq => hnot (heq ▸ he), mem_univ _⟩⟩
    · have hj0 : j = 0 := by omega
      have hbig : 8 ≤ z := by rw [hjz, hj0]; exact appBig a b d hab
      rw [g1] at hsub
      rcases subset_singleton_iff.mp hsub with h | h
      · rw [h, sum_empty] at hw; linarith
      · rw [h, sum_singleton] at hw
        exact ((weightLow a b d hn hab hbig).not_ge hw).elim
  by_cases h : 0 < z ∧ W.Nonempty
  · have he : polyWinner (seller b) (value5 a b d) 1 (app5 a b d) ts w (ask a b) = some (W.min' h.2) := dif_pos h
    simp only [polyMech, he]
    exact hcase _ (W.min'_mem h.2) h.1
  · have he : polyWinner (seller b) (value5 a b d) 1 (app5 a b d) ts w (ask a b) = none := dif_neg h
    simp only [polyMech, he, (valuation5 a b d).1]
    positivity

private noncomputable def train5 (w : Split 2) (_ : Profile n 2) :=
  xosGenV1 (seller b) (value5 a b d) 1 (ask a b) w

private theorem trainOK : IsKnapApprox (seller b) (menu a b) (value5 a b d) 1 1 (train5 a b d) := by
  refine ⟨?_, fun _ _ _ _ => rfl⟩
  intro w c hc
  rw [unique5 a b hc]
  simp [train5]

private theorem additiveExists : ∃ sel,
    IsAdditiveSel (seller b) (menu a b) (value5 a b d) 1 (1 / 8) (train5 a b d) sel := by
  classical
  let W := fun w => addWt (value5 a b d) (1 / 8) (train5 a b d w (ask a b))
  let F := fun w => (U2 (seller b) w).powerset.filter fun S => ∑ e ∈ S, W w e ≤ 4 * n
  let objective (w : Split 2) (S : Finset (Fin n)) :=
    ∑ e ∈ S, (W w e - 4 * n / 1 * totalCost (seller b) (ask a b) {e})
  have ex (w : Split 2) : ∃ S ∈ F w, ∀ T ∈ F w, objective w T ≤ objective w S :=
    exists_max_image (F w) (objective w) ⟨∅, by simp [F]⟩
  choose get hg hh using ex
  refine ⟨fun w _ => get w, ?_⟩
  intro w c hc _
  rw [unique5 a b hc]
  have h := mem_filter.mp (hg w)
  exact ⟨mem_powerset.mp h.1, h.2, fun T ht ht' =>
    hh w T (mem_filter.mpr ⟨mem_powerset.mpr ht, ht'⟩)⟩

private theorem additiveSmall (hn : 5 < n) (hab : a ≠ b) (hda : d ≠ a) (hdb : d ≠ b)
    (sel) (hs : IsAdditiveSel (seller b) (menu a b) (value5 a b d) 1 (1 / 8) (train5 a b d) sel)
    (w : Split 2) (hz : 0 < train5 a b d w (ask a b)) : value5 a b d (sel w (ask a b)) ≤ 3 / n := by
  have hp : (5 : ℝ) < n := by exact_mod_cast hn
  let z := train5 a b d w (ask a b)
  let W := addWt (value5 a b d) (1 / 8) z
  let S := sel w (ask a b)
  obtain ⟨hsub, hw, hopt⟩ := hs w (ask a b) (fun _ => rfl) hz
  have hpos : 0 < z := hz
  have hnn (e) : 0 ≤ W e := by
    apply le_trans _ (Int.le_ceil _)
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg n) ((valuation5 a b d).2 _)) (by positivity)
  have forbid (e) (he : e ∈ S) : W e ≤ 4 * n :=
    le_trans (single_le_sum (fun i _ => hnn i) he) hw
  by_cases ha : w 0 = true
  · have hu : U1 (seller b) w ⊆ {b} := by
      intro e he
      by_contra hne
      have h := (mem_filter.mp he).2
      simp [seller, mem_singleton.not.mp hne, ha] at h
    have hz1 : z ≤ 1 := by
      unfold z train5 xosGenV1 vStar fmax
      split
      · apply sup'_le
        intro T hT
        exact (mono5 a b d T {b} ((mem_powerset.mp (mem_filter.mp hT).1).trans hu)).trans_eq
          (by simp [value5, worth, Ne.symm hab])
      · exact zero_le_one
    have hnot : a ∉ S := by
      intro he
      have h := (Int.le_ceil _).trans (forbid a he)
      rw [show value5 a b d {a} = 8 by simp [value5, worth], div_le_iff₀ (by positivity)] at h
      nlinarith
    have hb : w 1 = false := by
      by_contra! hb'
      have hu' : U1 (seller b) w = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        have hh := (mem_filter.mp he).2
        by_cases h : e = b <;> simp [seller, h, ha, hb'] at hh
      have hle : z ≤ 0 := by
        unfold z train5 xosGenV1 vStar fmax
        rw [hu']
        split
        · apply sup'_le
          intro T hT
          have hh := mem_powerset.mp (mem_filter.mp hT).1
          have he : T = ∅ := Subset.antisymm hh (empty_subset _)
          rw [he, (valuation5 a b d).1]
        · exact le_rfl
      linarith
    refine (mono5 a b d _ _ ?_).trans (smallValue a b d hn hda hdb)
    intro e he
    refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨fun h => hnot (h ▸ he), mem_univ _⟩⟩
    intro heq
    subst e
    have h := (mem_filter.mp (hsub he)).2
    simp [seller, hb] at h
  · have hu : S ⊆ {b} := by
      intro e he
      by_contra hne
      have h := (mem_filter.mp (hsub he)).2
      simp [seller, mem_singleton.not.mp hne, ha] at h
    rcases subset_singleton_iff.mp hu with he | he
    · change value5 a b d S ≤ _
      rw [he, (valuation5 a b d).1]; positivity
    have hz8 : 8 ≤ z := by
      let F := (U1 (seller b) w).powerset.filter fun T => totalCost (seller b) (ask a b) T ≤ 1
      have hm : ({a} : Finset (Fin n)) ∈ F := by
        have hfa : w 0 = false := by simpa using ha
        refine mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr
          (mem_filter.mpr ⟨mem_univ _, by simp [seller, hab, hfa]⟩)), ?_⟩
        norm_num [total5 a b hab, Ne.symm hab]
      unfold z train5 xosGenV1 vStar
      rw [fmax, dif_pos (show F.Nonempty from ⟨_, hm⟩)]
      exact (show (8 : ℝ) = value5 a b d {a} by simp [value5, worth]).trans_le (le_sup' _ hm)
    have hsmall : W b < 2 * n := by
      unfold W addWt
      refine lt_trans (Int.ceil_lt_add_one _) ?_
      rw [show value5 a b d {b} = 1 by simp [value5, worth, Ne.symm hab], mul_one,
        ← lt_sub_iff_add_lt, div_lt_iff₀ (by positivity)]
      nlinarith
    specialize hopt ∅ (empty_subset _) (by simp)
    change sel w (ask a b) = {b} at he
    rw [he, sum_empty, sum_singleton, total5 a b hab, if_neg (by simpa using hab),
      if_pos (mem_singleton_self _)] at hopt
    change 0 ≤ W b - 4 * n / 1 * (0 + 1 / 2) at hopt
    linarith

theorem solution : ¬ ((∀ β γ : ℝ, 1 ≤ β → 1 ≤ γ → ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ ∃ α : ℝ, 0 < α ∧
      ∀ {n k : ℕ}, 0 < k → ∀ (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n)),
      (∀ i, C i ⊆ additiveCostClass owner i) →
      ∀ (v : Finset (Fin n) → ℝ), IsValuation v → IsAdditive v →
      ∀ (B : ℝ), 0 < B →
      ∀ (knap : Split k → Profile n k → ℝ), IsKnapApprox owner C v B β knap →
      ∀ (sel : Split k → Profile n k → Finset (Fin n)), IsAdditiveSel owner C v B (1 / 8) knap sel →
      ∀ (apx : Fin k → CostFn n → ℝ), IsOptApprox owner C v B γ apx →
      ∀ (tsel : Split k → Profile n k → Fin k → Finset (Fin n)), IsPolyTSel owner C v apx tsel →
      ∃ pay : Split k × Bool × Split k → Profile n k → Fin k → ℝ,
        (FinMixMech.ofRules (additiveProb p) (additiveAlloc owner v B knap sel apx tsel)
            pay).IsUniversallyBF owner C B ∧
        ∀ c, InClass C c →
          α * optBench owner v B c ≤
            (FinMixMech.ofRules (additiveProb p) (additiveAlloc owner v B knap sel apx tsel)
              pay).expValue v c) ∧
    (∀ β γ : ℝ, 1 < β → 1 < γ → ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ ∃ α : ℝ, 0 < α ∧
      ∃ P : Program, ∃ p' : Polynomial ℕ,
      ∀ {n k : ℕ}, 0 < k → ∀ (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n)),
      (∀ i, C i ⊆ additiveCostClass owner i) →
      ∀ (a : Fin n → ℚ), (∀ e, 0 ≤ a e) → ∀ (B : ℚ), 0 < B →
      ∃ knap : Split k → Profile n k → ℝ, IsKnapApprox owner C (addVal a) (B : ℝ) β knap ∧
      ∃ sel : Split k → Profile n k → Finset (Fin n),
        IsAdditiveSel owner C (addVal a) (B : ℝ) (1 / 8) knap sel ∧
      ∃ apx : Fin k → CostFn n → ℝ, IsOptApprox owner C (addVal a) (B : ℝ) γ apx ∧
      ∃ tsel : Split k → Profile n k → Fin k → Finset (Fin n),
        IsPolyTSel owner C (addVal a) apx tsel ∧
      ∃ pay : Split k × Bool × Split k → Profile n k → Fin k → ℝ,
        (FinMixMech.ofRules (additiveProb p) (additiveAlloc owner (addVal a) (B : ℝ) knap sel apx tsel)
            pay).IsUniversallyBF owner C (B : ℝ) ∧
        (∀ c, InClass C c →
          α * optBench owner (addVal a) (B : ℝ) c ≤
            (FinMixMech.ofRules (additiveProb p)
              (additiveAlloc owner (addVal a) (B : ℝ) knap sel apx tsel) pay).expValue (addVal a) c) ∧
        ∀ c, InClass C c → ∀ b : Fin n → ℚ, IsAddProfile owner b c →
          RealizesMix P noOracle (additiveInput owner B a b)
            (p'.eval (listBits (additiveInput owner B a b)))
            (FinMixMech.ofRules (additiveProb p)
              (additiveAlloc owner (addVal a) (B : ℝ) knap sel apx tsel) pay) c)) := by
  classical
  intro h
  obtain ⟨p, _, _, α, hα, halg⟩ := h.1 1 1 le_rfl le_rfl
  obtain ⟨n, hn⟩ := exists_nat_gt (max (3 / α) 5)
  have hn' : 5 < (n : ℝ) := (le_max_right _ _).trans_lt hn
  have hn5 : 5 < n := by exact_mod_cast hn'
  have hsmall : 3 / (n : ℝ) < α := by
    rw [div_lt_iff₀ (by linarith : (0 : ℝ) < n), mul_comm]
    exact (div_lt_iff₀ hα).mp ((le_max_left _ _).trans_lt hn)
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let d : Fin n := ⟨2, by omega⟩
  have hab : a ≠ b := by simp [a,b]
  have hda : d ≠ a := by simp [d,a]
  have hdb : d ≠ b := by simp [d,b]
  obtain ⟨ts, ht⟩ := polyExists a b d
  obtain ⟨sel, hs⟩ := additiveExists a b d
  obtain ⟨pay, hfeas, hlow⟩ := halg (by decide : 0 < 2) (seller b) (menu a b) (valid5 a b hab)
    (value5 a b d) (valuation5 a b d) ⟨worth a b d, fun _ => rfl⟩ 1 one_pos
    (train5 a b d) (trainOK a b d) sel hs (app5 a b d) (approx5 a b d) ts ht
  have hbench : 1 ≤ optBench (seller b) (value5 a b d) 1 (ask a b) := by
    let F := univ.filter (fun S => totalCost (seller b) (ask a b) S ≤ 1)
    have hm : ({a,b} : Finset (Fin n)) ∈ F := by norm_num [F, total5 a b hab]
    rw [optBench, fmax, dif_pos (show F.Nonempty from ⟨_, hm⟩)]
    refine le_trans ?_ (le_sup' _ hm)
    rw [vMinusOne, fmin, dif_pos univ_nonempty]
    apply le_inf'
    intro i _
    rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
    · refine le_trans (show 1 ≤ value5 a b d {b} by simp [value5, worth, Ne.symm hab])
        (mono5 a b d _ _ ?_)
      simp [g0]
    · refine le_trans (show 1 ≤ value5 a b d {a} by norm_num [value5, worth])
        (mono5 a b d _ _ ?_)
      simp [g1, hab]
  let M := FinMixMech.ofRules (additiveProb p)
    (additiveAlloc (seller b) (value5 a b d) 1 (train5 a b d) sel (app5 a b d) ts) pay
  have upper (x) : value5 a b d ((M.mech x).alloc (ask a b)) ≤ 3 / n := by
    simp only [M, FinMixMech.ofRules, additiveAlloc]
    split
    · split
      · rename_i hx
        exact additiveSmall a b d hn5 hab hda hdb sel hs _ hx
      · rw [(valuation5 a b d).1]; positivity
    · exact polyBound a b d hn5 hab hda hdb ts ht _
  have prob : IsDistribution M.prob := hfeas.1
  have hi : M.expValue (value5 a b d) (ask a b) ≤ 3 / n := by
    unfold FinMixMech.expValue
    refine le_trans (sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (upper x) (prob.1 x))) ?_
    rw [← sum_mul, prob.2, one_mul]
  have hle := (hlow (ask a b) (fun _ => rfl)).trans hi
  nlinarith
