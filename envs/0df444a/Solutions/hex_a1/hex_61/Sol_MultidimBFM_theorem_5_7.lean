-- Prove2me | solution 1 for MultidimBFM.theorem_5_7
-- status  : ACCEPTED   (disprove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:19:27.65937+00:00
-- url     : https://prove2.me/submissions/255f691d-b03f-449d-bbf3-b5c701b0cd7f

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

theorem solution : ¬ ((∀ {n k : ℕ}, 0 < k → ∀ (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n)),
      (∀ i, C i ⊆ additiveCostClass owner i) →
      ∀ (v : Finset (Fin n) → ℝ), IsValuation v → IsAdditive v →
      ∀ (B : ℝ), 0 < B → ∀ (γ : ℝ), 1 ≤ γ →
      ∀ (apx : Fin k → CostFn n → ℝ), IsOptApprox owner C v B γ apx →
      ∀ (tsel : Split k → Profile n k → Fin k → Finset (Fin n)), IsPolyTSel owner C v apx tsel →
      (FinMixMech.mk uniformSplit (polyMech owner v B apx tsel)).IsUniversallyBF owner C B ∧
        ∀ c, InClass C c → 1 / 4 ≤ splitProb (fun ω =>
          optSecond owner v B c / (2 * γ) ≤ v ((polyMech owner v B apx tsel ω).alloc c))) ∧
    (∀ γ : ℝ, 1 < γ → ∃ P : Program, ∃ p : Polynomial ℕ,
      ∀ {n k : ℕ}, 0 < k → ∀ (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n)),
      (∀ i, C i ⊆ additiveCostClass owner i) →
      ∀ (a : Fin n → ℚ), (∀ e, 0 ≤ a e) → ∀ (B : ℚ), 0 < B →
      ∃ apx : Fin k → CostFn n → ℝ, IsOptApprox owner C (addVal a) (B : ℝ) γ apx ∧
      ∃ tsel : Split k → Profile n k → Fin k → Finset (Fin n),
        IsPolyTSel owner C (addVal a) apx tsel ∧
        ∀ c, InClass C c → ∀ b : Fin n → ℚ, IsAddProfile owner b c →
          RealizesMix P noOracle (additiveInput owner B a b)
            (p.eval (listBits (additiveInput owner B a b)))
            (FinMixMech.mk uniformSplit (polyMech owner (addVal a) (B : ℝ) apx tsel)) c)) := by
  intro h
  let a : Fin 10 := 0
  let b : Fin 10 := 1
  let d : Fin 10 := 2
  have hab : a ≠ b := by decide
  have hda : d ≠ a := by decide
  have hdb : d ≠ b := by decide
  obtain ⟨ts, ht⟩ := polyExists a b d
  have hp := (h.1 (by decide : 0 < 2) (seller b) (menu a b) (valid5 a b hab) (value5 a b d)
    (valuation5 a b d) ⟨worth a b d, fun _ => rfl⟩ 1 one_pos 1 le_rfl (app5 a b d)
    (approx5 a b d) ts ht).2 (ask a b) (fun _ => rfl)
  have hs : 1 ≤ optSecond (seller b) (value5 a b d) 1 (ask a b) := by
    have hm : ((0,1) : Fin 2 × Fin 2) ∈ (univ : Finset (Fin 2)).offDiag := by decide
    rw [optSecond, fmax, dif_pos (show (univ : Finset (Fin 2)).offDiag.Nonempty from ⟨_, hm⟩)]
    refine le_trans ?_ (le_sup' _ hm)
    apply le_min
    · let D := (G (seller b) 0).powerset.filter fun S => totalCost (seller b) (ask a b) S ≤ 1
      have hm' : ({a} : Finset (Fin 10)) ∈ D := by
        norm_num [D, total5 a b hab, g0, hab, Ne.symm hab]
      change 1 ≤ optI (seller b) (value5 a b d) 1 (ask a b) 0
      rw [optI, fmax, dif_pos (show D.Nonempty from ⟨_, hm'⟩)]
      exact le_trans (by norm_num [value5, worth] : 1 ≤ value5 a b d {a}) (le_sup' _ hm')
    · let D := (G (seller b) 1).powerset.filter fun S => totalCost (seller b) (ask a b) S ≤ 1
      have hm' : ({b} : Finset (Fin 10)) ∈ D := by
        norm_num [D, total5 a b hab, g1, hab]
      change 1 ≤ optI (seller b) (value5 a b d) 1 (ask a b) 1
      rw [optI, fmax, dif_pos (show D.Nonempty from ⟨_, hm'⟩)]
      exact le_trans (by simp [value5, worth, Ne.symm hab] : 1 ≤ value5 a b d {b}) (le_sup' _ hm')
  unfold splitProb at hp
  have he : ∀ w, ¬ optSecond (seller b) (value5 a b d) 1 (ask a b) / (2 * 1) ≤
      value5 a b d ((polyMech (seller b) (value5 a b d) 1 (app5 a b d) ts w).alloc (ask a b)) := by
    intro w
    have hw := polyBound a b d (by decide) hab hda hdb ts ht w
    norm_num at hw
    linarith
  simp only [he, filter_false] at hp
  norm_num at hp
