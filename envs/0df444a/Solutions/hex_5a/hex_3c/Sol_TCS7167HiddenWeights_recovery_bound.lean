-- Prove2me | solution 1 for TCS7167HiddenWeights.recovery_bound
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T07:22:56.014501+00:00
-- url     : https://prove2.me/submissions/39837b3f-2eac-48f4-bce3-c5897780108e

import Definitions.hex_69.hex_11.Def_TCS7167_PlantedSubsetSum

namespace TCS7167HiddenWeights
open Atlas500.B TCS7167PackedSubsetSum
variable {n : ℕ} {R L : Type} [AddCommGroup R] [Fintype R] [DecidableEq R] [Fintype L]

private def mask (H : Finset (Fin n)) (a : Fin n → R) : Fin n → R :=
  fun i => if i ∈ H then 0 else a i

private def active (H : Finset (Fin n)) (x : Cube n) := ∃ i ∈ H, x i = true
private noncomputable def pivot (H : Finset (Fin n)) (x : Cube n) (hx : active H x) : Fin n :=
  Classical.choose hx

omit [Fintype R] [DecidableEq R] in
private theorem mask_update (H : Finset (Fin n)) {i : Fin n} (hi : i ∈ H)
    (a : Fin n → R) (u : R) : mask H (Function.update a i u) = mask H a := by
  funext j
  by_cases hj : j ∈ H
  · simp [mask, hj]
  · simp [mask, hj, Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]

omit [Fintype R] [DecidableEq R] in
private theorem unique_weight (x : Cube n) (a b : Fin n → R) (i : Fin n) (hi : x i = true)
    (hs : value a x = value b x) (hrest : ∀ j, j ≠ i → a j = b j) : a i = b i := by
  let rest := fun c : Fin n → R => ∑ j ∈ Finset.univ.erase i, if x j then c j else 0
  have parts (c : Fin n → R) : value c x = rest c + c i := by
    simpa only [value, rest, hi, if_true] using
      (Finset.sum_erase_add Finset.univ (fun j => if x j then c j else 0) (Finset.mem_univ i)).symm
  have same : rest a = rest b :=
    Finset.sum_congr rfl fun j hj => by rw [hrest j (Finset.mem_erase.mp hj).1]
  rw [parts, parts, same] at hs
  exact add_left_cancel hs

/-- Revealing all weights outside H and an arbitrary finite hint still gives
a statistical recovery bound. Both the selector and weights are uniform.
The hint may even depend on the complete selector as well as all weights. -/
theorem recovery_with_hidden_weights (H : Finset (Fin n))
    (hint : Cube n → (Fin n → R) → L)
    (decode : (Fin n → R) → R → L → Cube n) :
    frac (fun p : Cube n × (Fin n → R) =>
      decode (fun i => if i ∈ H then 0 else p.2 i) (value p.2 p.1) (hint p.1 p.2) = p.1) ≤
    1 / (2 : ℝ)^H.card + Fintype.card L / (2 : ℝ)^n := by
  classical
  let W := Fin n → R
  let succeeds := fun p : Cube n × W => decode (mask H p.2) (value p.2 p.1) (hint p.1 p.2) = p.1
  let good := Finset.univ.filter (fun p : Cube n × W => succeeds p ∧ active H p.1)
  let zeroCase := Finset.univ.filter (fun p : Cube n × W => ¬active H p.1)
  have zeroCount : zeroCase.card ≤ 2^(n-H.card) * Fintype.card W := by
    let project (p : zeroCase) : (↥Hᶜ → Bool) × W := (fun i => p.val.1 i.val, p.val.2)
    have hinj : Function.Injective project := by
      rintro ⟨⟨x,a⟩,hx⟩ ⟨⟨y,b⟩,hy⟩ eq
      have hw : a = b := congrArg Prod.snd eq
      have hxy : x = y := by
        funext i
        by_cases hi : i ∈ H
        · have h₁ := (Finset.mem_filter.mp hx).2
          have h₂ := (Finset.mem_filter.mp hy).2
          have nx : x i ≠ true := fun h => h₁ ⟨i,hi,h⟩
          have ny : y i ≠ true := fun h => h₂ ⟨i,hi,h⟩
          simp_all
        · exact congrFun (congrArg Prod.fst eq) ⟨i,Finset.mem_compl.mpr hi⟩
      exact Subtype.ext (Prod.ext hxy hw)
    simpa [project] using Fintype.card_le_of_injective project hinj
  have goodCount : good.card ≤ Fintype.card L * Fintype.card W := by
    let encode (v : good × R) : R × L × W :=
      let x := v.1.val.1
      let a := v.1.val.2
      let i := pivot H x (Finset.mem_filter.mp v.1.property).2.2
      (value a x, hint x a, Function.update a i v.2)
    have inj : Function.Injective encode := by
      rintro ⟨⟨⟨x,a⟩,hx⟩,u⟩ ⟨⟨⟨y,b⟩,hy⟩,v⟩ eq
      obtain ⟨hsx,hax⟩ := (Finset.mem_filter.mp hx).2
      obtain ⟨hsy,hay⟩ := (Finset.mem_filter.mp hy).2
      let i := pivot H x hax
      let j := pivot H y hay
      have hi : i ∈ H ∧ x i = true := Classical.choose_spec hax
      have hj : j ∈ H ∧ y j = true := Classical.choose_spec hay
      have hs : value a x = value b y := congrArg Prod.fst eq
      have hh : hint x a = hint y b := congrArg (fun z => z.2.1) eq
      have hu : Function.update a i u = Function.update b j v := congrArg (fun z => z.2.2) eq
      have hmask : mask H a = mask H b := by
        simpa only [mask_update H hi.1, mask_update H hj.1] using congrArg (mask H) hu
      change decode (mask H a) (value a x) (hint x a) = x at hsx
      change decode (mask H b) (value b y) (hint y b) = y at hsy
      rw [hmask, hs, hh, hsy] at hsx
      subst y
      change Function.update a i u = Function.update b i v at hu
      have uv : u = v := by simpa only [Function.update_self] using congrFun hu i
      have rest (d : Fin n) (hd : d ≠ i) : a d = b d := by
        simpa only [Function.update_of_ne hd] using congrFun hu d
      have ab : a = b := by
        funext d
        by_cases hd : d = i
        · subst d; exact unique_weight x a b i hi.2 hs rest
        · exact rest d hd
      exact Prod.ext (Subtype.ext (Prod.ext rfl ab)) uv
    have h := Fintype.card_le_of_injective encode inj
    simp only [Fintype.card_prod, Fintype.card_coe] at h
    exact Nat.le_of_mul_le_mul_right (by simpa only [Nat.mul_comm (Fintype.card R)] using h) Fintype.card_pos
  have cover : Finset.univ.filter succeeds ⊆ zeroCase ∪ good := by
    intro p hp
    by_cases ha : active H p.1
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hp).2,ha⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩)
  have bound := (Finset.card_le_card cover).trans ((Finset.card_union_le ..).trans (Nat.add_le_add zeroCount goodCount))
  let C := (Fintype.card W : ℝ)
  have hC : 0 < C := by dsimp [C]; exact_mod_cast Fintype.card_pos (α := W)
  have cardX : Fintype.card (Cube n) = 2^n := by simp [Cube]
  have denom : (Fintype.card (Cube n × W) : ℝ) = 2^n*C := by simp [C, Fintype.card_prod, cardX]
  have hH : H.card ≤ n := by simpa using H.card_le_univ
  have hp : (2:ℝ)^(n-H.card) * 2^H.card = 2^n := by rw [← pow_add,Nat.sub_add_cancel hH]
  change frac succeeds ≤ _
  unfold frac
  rw [show (@Finset.filter _ succeeds (fun _ => Classical.propDecidable _) Finset.univ) = Finset.univ.filter succeeds by ext z; simp]
  rw [denom]
  calc
    _ ≤ ((2:ℝ)^(n-H.card)*C + (Fintype.card L:ℝ)*C) / (2^n*C) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      dsimp [C]
      exact_mod_cast bound
    _ = _ := by field_simp; nlinarith [congrArg (fun v : ℝ => v*C) hp]

/-- At level k, hiding k fixed weights and allowing at most n-k hint bits
gives a bound of twice the ambiguity loss in the existing all-length proof. -/
theorem packed_bound (N b : ℕ) (H : Finset (Fin (items (level N))))
    (hr : level N ≤ H.card) (hb : b + level N ≤ items (level N))
    (hint : Plant (level N) → Weights (level N) → Cube b)
    (D : Weights (level N) → Residue (level N) → Cube b → Plant (level N)) :
    frac (fun z : Plant (level N) × Weights (level N) =>
      D (fun i => if i ∈ H then 0 else z.2 i) (value z.2 z.1) (hint z.1 z.2) = z.1) ≤
    2 / (2:ℝ)^level N := by
  have h := recovery_with_hidden_weights H hint D
  have hc : Fintype.card (Cube b) = 2^b := by simp [Cube]
  rw [hc] at h
  push_cast at h
  refine h.trans ?_
  have h₁ : 1 / (2:ℝ)^H.card ≤ 1 / 2^(level N) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hr)
  have h₂ : (2:ℝ)^b / 2^(items (level N)) ≤ 1 / 2^(level N) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [← pow_add,one_mul]
    exact pow_le_pow_right₀ (by norm_num) hb
  exact (add_le_add h₁ h₂).trans_eq (by ring)

end TCS7167HiddenWeights

open Atlas500.B TCS7167PackedSubsetSum

theorem solution {n : ℕ} {R L : Type} [AddCommGroup R] [Fintype R] [DecidableEq R] [Fintype L]
    (H : Finset (Fin n)) (hint : Cube n → (Fin n → R) → L)
    (decode : (Fin n → R) → R → L → Cube n) :
    frac (fun p : Cube n × (Fin n → R) =>
      decode (fun i => if i ∈ H then 0 else p.2 i)
        (value p.2 p.1) (hint p.1 p.2) = p.1) ≤
      1 / (2 : ℝ)^H.card + Fintype.card L / (2 : ℝ)^n :=
  TCS7167HiddenWeights.recovery_with_hidden_weights H hint decode
