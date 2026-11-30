-- Prove2me | solution 1 for CEPolytopeHard.pcp_decoding
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:36:53.153648+00:00
-- url     : https://prove2.me/submissions/8ddf36b6-6ca7-4ff2-8bf8-71370c7df6a9

import Mathlib
import Theorems.hex_7f.hex_58.Thm_CEPolytopeHard_claim_4_1
import Definitions.hex_21.hex_e3.Def_CEPolytopeHard_GCircuit
import Definitions.hex_fb.hex_7a.Def_CEPolytopeHard_gateMap
import Definitions.hex_2c.hex_dd.Def_CEPolytopeHard_circuitMap
import Definitions.hex_23.hex_28.Def_CEPolytopeHard_nnorm
set_option autoImplicit false
open CEPolytopeHard
namespace CEPHE_pm
theorem clip01_mem (x : ℝ) : 0 ≤ clip01 x ∧ clip01 x ≤ 1 := by
  unfold clip01
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
theorem clip01_lip (x y : ℝ) : |clip01 x - clip01 y| ≤ |x - y| := by
  unfold clip01
  rw [max_comm 0 (min x 1), max_comm 0 (min y 1)]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  simp
theorem clip01_id (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : clip01 x = x := by
  unfold clip01; rw [min_eq_left h1, max_eq_right h0]
theorem lam_ge1 (τ : ℝ) : 1 ≤ lam τ := le_max_left _ _
theorem lam_ge (τ : ℝ) : 1 / (2 * τ) ≤ lam τ := le_max_right _ _
theorem gate_range (τ : ℝ) (g : GGate) (a b : ℝ) : gateMap τ g a b ∈ Set.Icc (0 : ℝ) 1 := by
  cases g <;> simp only [gateMap] <;> exact clip01_mem _
theorem gate_lip (τ : ℝ) (hτ : 0 < τ) (g : GGate) (hβ : ∀ β ∈ g.param, 0 ≤ β ∧ β ≤ 1)
    (a b a' b' : ℝ) : |gateMap τ g a b - gateMap τ g a' b'| ≤ lam τ * (|a - a'| + |b - b'|) := by
  have hl := lam_ge1 τ
  have hl2 := lam_ge τ
  have hA : 0 ≤ |a - a'| := abs_nonneg _
  have hB : 0 ≤ |b - b'| := abs_nonneg _
  have base : |a - a'| + |b - b'| ≤ lam τ * (|a - a'| + |b - b'|) := by nlinarith
  cases g with
  | const β => simp only [gateMap, sub_self, abs_zero]; positivity
  | scale β x =>
    simp only [gateMap]
    have hb := hβ β (by simp [GGate.param])
    have hb0 : (0:ℝ) ≤ β := by exact_mod_cast hb.1
    have hb1 : (β:ℝ) ≤ 1 := by exact_mod_cast hb.2
    refine (clip01_lip _ _).trans ?_
    rw [← mul_sub, abs_mul, abs_of_nonneg hb0]
    nlinarith
  | copy x => simp only [gateMap]; refine (clip01_lip _ _).trans ?_; linarith
  | add x y =>
    simp only [gateMap]; refine (clip01_lip _ _).trans ?_
    have : |a + b - (a' + b')| ≤ |a - a'| + |b - b'| := by
      rw [show a + b - (a' + b') = (a - a') + (b - b') by ring]; exact abs_add_le _ _
    linarith
  | sub x y =>
    simp only [gateMap]; refine (clip01_lip _ _).trans ?_
    have : |a - b - (a' - b')| ≤ |a - a'| + |b - b'| := by
      rw [show a - b - (a' - b') = (a - a') - (b - b') by ring]; exact abs_sub _ _
    linarith
  | cmp x y =>
    simp only [gateMap]; refine (clip01_lip _ _).trans ?_
    have e : 1 / 2 + (b - a) / (2 * τ) - (1 / 2 + (b' - a') / (2 * τ))
        = 1 / (2 * τ) * ((b - b') - (a - a')) := by field_simp; ring
    rw [e, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / (2 * τ))]
    have : |(b - b') - (a - a')| ≤ |a - a'| + |b - b'| := by
      refine (abs_sub _ _).trans ?_; linarith
    calc 1 / (2 * τ) * |(b - b') - (a - a')| ≤ 1 / (2 * τ) * (|a - a'| + |b - b'|) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ ≤ lam τ * (|a - a'| + |b - b'|) := mul_le_mul_of_nonneg_right hl2 (by positivity)
theorem val_mem (C : GCircuit) (x : Fin C.d → ℝ) (hx : x ∈ Set.Icc (0 : Fin C.d → ℝ) 1) (a : ℕ) :
    C.val x a ∈ Set.Icc (0 : ℝ) 1 := by
  unfold GCircuit.val
  split_ifs with h
  · exact ⟨hx.1 ⟨a, h⟩, hx.2 ⟨a, h⟩⟩
  · exact ⟨le_refl _, by norm_num⟩
theorem valO_mem (C : GCircuit) (x : Fin C.d → ℝ) (hx : x ∈ Set.Icc (0 : Fin C.d → ℝ) 1)
    (o : Option ℕ) : C.valO x o ∈ Set.Icc (0 : ℝ) 1 := by
  cases o with
  | none => exact ⟨le_refl _, by norm_num [GCircuit.valO]⟩
  | some a => exact val_mem C x hx a
theorem gate_wf (C : GCircuit) (hwf : C.WellFormed) (i : Fin C.d) :
    ∀ β ∈ (C.gates.get i).param, 0 ≤ β ∧ β ≤ 1 :=
  (hwf _ (List.get_mem _ _)).2
theorem p_pos (τ : ℝ) (hτ0 : 0 < τ) (p : ℕ) (hp : (4 * lam τ / τ) ^ 2 ≤ (p : ℝ)) : 1 ≤ p := by
  have h1 := lam_ge1 τ
  have : (4:ℝ) * lam τ / τ > 0 := by positivity
  have : (0:ℝ) < p := lt_of_lt_of_le (by positivity) hp
  exact_mod_cast this
theorem lam_sqrt (τ : ℝ) (hτ0 : 0 < τ) (p : ℕ) (hp : (4 * lam τ / τ) ^ 2 ≤ (p : ℝ)) :
    lam τ / Real.sqrt p ≤ τ / 4 := by
  have h1 := lam_ge1 τ
  have hq : 4 * lam τ / τ ≤ Real.sqrt p := Real.le_sqrt_of_sq_le hp
  have hpos : 0 < 4 * lam τ / τ := by positivity
  rw [div_le_iff₀ (lt_of_lt_of_le hpos hq)]
  calc lam τ = τ / 4 * (4 * lam τ / τ) := by field_simp
    _ ≤ τ / 4 * Real.sqrt p := mul_le_mul_of_nonneg_left hq (by positivity)
theorem bern_spec (C : GCircuit) (hwf : C.WellFormed) (τ : ℝ) (hτ0 : 0 < τ) (p : ℕ)
    (hp : (4 * lam τ / τ) ^ 2 ≤ (p : ℝ)) (i : Fin C.d) :
    (∃ c : ℕ → ℕ → ℝ, ∀ a b : ℝ, bern p (gateMap τ (C.gates.get i)) a b =
      ∑ u ∈ Finset.range (p + 1), ∑ v ∈ Finset.range (p + 1), c u v * a ^ u * b ^ v) ∧
    ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ bern p (gateMap τ (C.gates.get i)) a b ∧ bern p (gateMap τ (C.gates.get i)) a b ≤ 1 ∧
      |bern p (gateMap τ (C.gates.get i)) a b - gateMap τ (C.gates.get i) a b| ≤ lam τ / Real.sqrt p ∧
      |deriv (fun a' => bern p (gateMap τ (C.gates.get i)) a' b) a| ≤ lam τ ∧
      |deriv (fun b' => bern p (gateMap τ (C.gates.get i)) a b') b| ≤ lam τ :=
  claim_4_1 (gateMap τ (C.gates.get i)) (lam τ)
    (fun a _ b _ => gate_range τ _ a b)
    (fun a _ b _ a' _ b' _ => gate_lip τ hτ0 _ (gate_wf C hwf i) a b a' b') p (p_pos τ hτ0 p hp)
theorem bern_diff1 (p : ℕ) (h : ℝ → ℝ → ℝ) (b : ℝ) :
    Differentiable ℝ (fun a => bern p h a b) := by
  unfold bern; fun_prop
theorem bern_diff2 (p : ℕ) (h : ℝ → ℝ → ℝ) (a : ℝ) :
    Differentiable ℝ (fun b => bern p h a b) := by
  unfold bern; fun_prop
theorem bern_lip (C : GCircuit) (hwf : C.WellFormed) (τ : ℝ) (hτ0 : 0 < τ) (p : ℕ)
    (hp : (4 * lam τ / τ) ^ 2 ≤ (p : ℝ)) (i : Fin C.d) (a b a' b' : ℝ)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (ha' : a' ∈ Set.Icc (0:ℝ) 1) (hb' : b' ∈ Set.Icc (0:ℝ) 1) :
    |bern p (gateMap τ (C.gates.get i)) a b - bern p (gateMap τ (C.gates.get i)) a' b'| ≤
      lam τ * (|a - a'| + |b - b'|) := by
  have hs := (bern_spec C hwf τ hτ0 p hp i).2
  set B := bern p (gateMap τ (C.gates.get i))
  have h1 : |B a b - B a' b| ≤ lam τ * |a - a'| := by
    have := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun t => B t b) (s := Set.Icc (0:ℝ) 1)
      (C := lam τ) (fun t _ => (bern_diff1 p _ b) t) (fun t ht => by
        simpa [Real.norm_eq_abs] using (hs t ht b hb).2.2.2.1) (convex_Icc 0 1) ha' ha
    simpa [Real.norm_eq_abs] using this
  have h2 : |B a' b - B a' b'| ≤ lam τ * |b - b'| := by
    have := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun t => B a' t) (s := Set.Icc (0:ℝ) 1)
      (C := lam τ) (fun t _ => (bern_diff2 p _ a') t) (fun t ht => by
        simpa [Real.norm_eq_abs] using (hs a' ha' t ht).2.2.2.2) (convex_Icc 0 1) hb' hb
    simpa [Real.norm_eq_abs] using this
  calc |B a b - B a' b'| = |(B a b - B a' b) + (B a' b - B a' b')| := by ring_nf
    _ ≤ |B a b - B a' b| + |B a' b - B a' b'| := abs_add_le _ _
    _ ≤ lam τ * |a - a'| + lam τ * |b - b'| := add_le_add h1 h2
    _ = lam τ * (|a - a'| + |b - b'|) := by ring
theorem bern_close (C : GCircuit) (hwf : C.WellFormed) (τ : ℝ) (hτ0 : 0 < τ) (p : ℕ)
    (hp : (4 * lam τ / τ) ^ 2 ≤ (p : ℝ)) (i : Fin C.d) (x : Fin C.d → ℝ)
    (hx : x ∈ Set.Icc (0 : Fin C.d → ℝ) 1) :
    |circuitMap τ p C x i - gateMap τ (C.gates.get i) (C.valO x (C.gates.get i).argA)
        (C.valO x (C.gates.get i).argB)| ≤ τ / 4 :=
  ((bern_spec C hwf τ hτ0 p hp i).2 _ (valO_mem C x hx _) _ (valO_mem C x hx _)).2.2.1.trans
    (lam_sqrt τ hτ0 p hp)
theorem gate_ok (C : GCircuit) (hwf : C.WellFormed) (τ : ℝ) (hτ0 : 0 < τ) (p : ℕ)
    (hp : (4 * lam τ / τ) ^ 2 ≤ (p : ℝ)) (x : Fin C.d → ℝ)
    (hx : x ∈ Set.Icc (0 : Fin C.d → ℝ) 1) (i : Fin C.d)
    (hi : |circuitMap τ p C x i - x i| ≤ τ / 4) :
    |gateMap τ (C.gates.get i) (C.valO x (C.gates.get i).argA) (C.valO x (C.gates.get i).argB) -
        x i| ≤ τ / 2 ∧ GateSat τ C x i := by
  have hc := bern_close C hwf τ hτ0 p hp i x hx
  have h2 : |gateMap τ (C.gates.get i) (C.valO x (C.gates.get i).argA)
      (C.valO x (C.gates.get i).argB) - x i| ≤ τ / 2 := by
    rw [abs_le] at hc hi ⊢; constructor <;> linarith
  refine ⟨h2, ?_⟩
  have hβ := gate_wf C hwf i
  have hv := val_mem C x hx
  unfold GateSat
  revert h2 hβ
  cases hg : C.gates.get i with
  | const β =>
    intro h2 hβ
    dsimp only
    have hb := hβ β (by simp [GGate.param])
    have hb0 : (0:ℝ) ≤ β := by exact_mod_cast hb.1
    have hb1 : (β:ℝ) ≤ 1 := by exact_mod_cast hb.2
    simp only [gateMap, clip01_id _ hb0 hb1] at h2
    rw [abs_sub_comm]; linarith
  | scale β a =>
    intro h2 hβ
    dsimp only
    have hb := hβ β (by simp [GGate.param])
    have hb0 : (0:ℝ) ≤ β := by exact_mod_cast hb.1
    have hb1 : (β:ℝ) ≤ 1 := by exact_mod_cast hb.2
    have ha := hv a
    simp only [gateMap, GGate.argA, GCircuit.valO] at h2
    rw [clip01_id _ (mul_nonneg hb0 ha.1) (by nlinarith [ha.2, ha.1])] at h2
    rw [abs_sub_comm]; linarith
  | copy a =>
    intro h2 _
    dsimp only
    have ha := hv a
    simp only [gateMap, GGate.argA, GCircuit.valO] at h2
    rw [clip01_id _ ha.1 ha.2] at h2
    rw [abs_sub_comm]; linarith
  | add a b =>
    intro h2 _
    dsimp only
    have ha := hv a; have hb := hv b
    simp only [gateMap, GGate.argA, GGate.argB, GCircuit.valO] at h2
    have : clip01 (C.val x a + C.val x b) = min (C.val x a + C.val x b) 1 := by
      unfold clip01; rw [max_eq_right]; exact le_min (by linarith [ha.1, hb.1]) (by norm_num)
    rw [this] at h2; rw [abs_sub_comm]; linarith
  | sub a b =>
    intro h2 _
    dsimp only
    have ha := hv a; have hb := hv b
    simp only [gateMap, GGate.argA, GGate.argB, GCircuit.valO] at h2
    have : clip01 (C.val x a - C.val x b) = max (C.val x a - C.val x b) 0 := by
      unfold clip01; rw [min_eq_left (by linarith [ha.2, hb.1]), max_comm]
    rw [this] at h2; rw [abs_sub_comm]; linarith
  | cmp a b =>
    intro h2 _
    dsimp only
    simp only [gateMap, GGate.argA, GGate.argB, GCircuit.valO] at h2
    rw [abs_le] at h2
    constructor
    · intro hlt
      have : 1 ≤ 1 / 2 + (C.val x b - C.val x a) / (2 * τ) := by
        have : (1:ℝ) / 2 ≤ (C.val x b - C.val x a) / (2 * τ) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        linarith
      have hcl : clip01 (1 / 2 + (C.val x b - C.val x a) / (2 * τ)) = 1 := by
        unfold clip01; rw [min_eq_right this, max_eq_right (by norm_num)]
      rw [hcl] at h2; linarith
    · intro hlt
      have : 1 / 2 + (C.val x b - C.val x a) / (2 * τ) ≤ 0 := by
        have : (C.val x b - C.val x a) / (2 * τ) ≤ -(1/2) := by
          rw [div_le_iff₀ (by positivity)]; linarith
        linarith
      have hcl : clip01 (1 / 2 + (C.val x b - C.val x a) / (2 * τ)) = 0 := by
        unfold clip01; rw [min_eq_left (by linarith), max_eq_left this]
      rw [hcl] at h2; linarith
theorem sum_get {α : Type*} (l : List α) (F : α → ℝ) :
    ∑ i : Fin l.length, F (l.get i) = (l.map F).sum := by
  have : List.ofFn (fun i => F (l.get i)) = l.map F := by
    show List.ofFn (F ∘ l.get) = _
    rw [← List.map_ofFn, List.ofFn_get]
  rw [← List.sum_ofFn, this]
theorem sum_flatMap (l : List GGate) (φ : ℕ → ℝ) :
    ((l.flatMap GGate.inputs).map φ).sum = (l.map fun g => (g.inputs.map φ).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]
theorem fanout_bound (C : GCircuit) (hwf : C.WellFormed) (hfo : C.FanOutTwo) (φ : ℕ → ℝ)
    (hφ : ∀ a, 0 ≤ φ a) :
    ((C.gates.flatMap GGate.inputs).map φ).sum ≤ 2 * ∑ j ∈ Finset.range C.d, φ j := by
  classical
  set L := C.gates.flatMap GGate.inputs
  rw [Finset.sum_list_map_count]
  have hsub : L.toFinset ⊆ Finset.range C.d := by
    intro a ha
    rw [List.mem_toFinset, List.mem_flatMap] at ha
    obtain ⟨g, hg, hag⟩ := ha
    exact Finset.mem_range.mpr ((hwf g hg).1 a hag)
  calc ∑ m ∈ L.toFinset, L.count m • φ m ≤ ∑ m ∈ L.toFinset, 2 * φ m := by
        apply Finset.sum_le_sum; intro m _
        rw [nsmul_eq_mul]
        have : (L.count m : ℝ) ≤ 2 := by exact_mod_cast hfo m
        exact mul_le_mul_of_nonneg_right this (hφ m)
    _ ≤ ∑ m ∈ Finset.range C.d, 2 * φ m :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => by linarith [hφ m])
    _ = 2 * ∑ j ∈ Finset.range C.d, φ j := by rw [Finset.mul_sum]
theorem valO_sq (C : GCircuit) (x y : Fin C.d → ℝ) (o : Option ℕ) :
    (C.valO x o - C.valO y o) ^ 2 = (o.toList.map fun a => (C.val x a - C.val y a) ^ 2).sum := by
  cases o <;> simp [GCircuit.valO]
theorem sumsq_lip (C : GCircuit) (hwf : C.WellFormed) (hfo : C.FanOutTwo) (τ : ℝ) (hτ0 : 0 < τ)
    (p : ℕ) (hp : (4 * lam τ / τ) ^ 2 ≤ (p : ℝ)) (x y : Fin C.d → ℝ)
    (hx : x ∈ Set.Icc (0 : Fin C.d → ℝ) 1) (hy : y ∈ Set.Icc (0 : Fin C.d → ℝ) 1) :
    ∑ i, (circuitMap τ p C x i - circuitMap τ p C y i) ^ 2 ≤
      4 * lam τ ^ 2 * ∑ j, (x j - y j) ^ 2 := by
  set φ : ℕ → ℝ := fun a => (C.val x a - C.val y a) ^ 2
  have hφ : ∀ a, 0 ≤ φ a := fun a => sq_nonneg _
  have step : ∀ i : Fin C.d, (circuitMap τ p C x i - circuitMap τ p C y i) ^ 2 ≤
      2 * lam τ ^ 2 * (((C.gates.get i).inputs).map φ).sum := by
    intro i
    have hl := bern_lip C hwf τ hτ0 p hp i _ _ _ _ (valO_mem C x hx (C.gates.get i).argA)
      (valO_mem C x hx (C.gates.get i).argB) (valO_mem C y hy (C.gates.get i).argA)
      (valO_mem C y hy (C.gates.get i).argB)
    set u := C.valO x (C.gates.get i).argA - C.valO y (C.gates.get i).argA
    set v := C.valO x (C.gates.get i).argB - C.valO y (C.gates.get i).argB
    have hin : (((C.gates.get i).inputs).map φ).sum = u ^ 2 + v ^ 2 := by
      simp only [GGate.inputs, List.map_append, List.sum_append, u, v, valO_sq]; rfl
    rw [hin]
    have hd : |circuitMap τ p C x i - circuitMap τ p C y i| ≤ lam τ * (|u| + |v|) := hl
    have h0 : 0 ≤ lam τ * (|u| + |v|) := by
      have := lam_ge1 τ; positivity
    have hsq : (circuitMap τ p C x i - circuitMap τ p C y i) ^ 2 ≤ (lam τ * (|u| + |v|)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd 2
    have : (lam τ * (|u| + |v|)) ^ 2 ≤ 2 * lam τ ^ 2 * (u ^ 2 + v ^ 2) := by
      have hk : (|u| + |v|) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by
        nlinarith [sq_nonneg (|u| - |v|), sq_abs u, sq_abs v]
      calc (lam τ * (|u| + |v|)) ^ 2 = lam τ ^ 2 * (|u| + |v|) ^ 2 := by ring
        _ ≤ lam τ ^ 2 * (2 * (u ^ 2 + v ^ 2)) := mul_le_mul_of_nonneg_left hk (sq_nonneg _)
        _ = _ := by ring
    linarith
  have hsum : ∑ i : Fin C.d, (((C.gates.get i).inputs).map φ).sum ≤ 2 * ∑ j, (x j - y j) ^ 2 := by
    rw [sum_get C.gates (fun g => (g.inputs.map φ).sum), ← sum_flatMap]
    refine (fanout_bound C hwf hfo φ hφ).trans (le_of_eq ?_)
    congr 1
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl; intro j _
    simp [φ, GCircuit.val]
  calc ∑ i, (circuitMap τ p C x i - circuitMap τ p C y i) ^ 2
      ≤ ∑ i : Fin C.d, 2 * lam τ ^ 2 * (((C.gates.get i).inputs).map φ).sum := Finset.sum_le_sum (fun i _ => step i)
    _ = 2 * lam τ ^ 2 * ∑ i : Fin C.d, (((C.gates.get i).inputs).map φ).sum := by rw [Finset.mul_sum]
    _ ≤ 2 * lam τ ^ 2 * (2 * ∑ j, (x j - y j) ^ 2) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 4 * lam τ ^ 2 * ∑ j, (x j - y j) ^ 2 := by ring
theorem nnorm_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    nnorm v ^ 2 = (1 / (Fintype.card ι : ℝ)) * ∑ i, v i ^ 2 := by
  unfold nnorm; rw [Real.sq_sqrt]; positivity
theorem coord_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) (i : ι) :
    v i ^ 2 ≤ (Fintype.card ι : ℝ) * nnorm v ^ 2 := by
  rw [nnorm_sq]
  have hc : (0:ℝ) < Fintype.card ι := by
    have : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
    exact_mod_cast this
  rw [← mul_assoc, mul_one_div_cancel hc.ne', one_mul]
  exact Finset.single_le_sum (f := fun j => v j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
end CEPHE_pm
open CEPHE_pm
theorem solution (C : GCircuit) (hwf : C.WellFormed) (hfo : C.FanOutTwo) (τ γ : ℝ)
    (hτ0 : 0 < τ) (hτ1 : τ < 1 / 4) (hγ0 : 0 < γ) (hγ1 : γ < 1) (p : ℕ)
    (hp : (4 * lam τ / τ) ^ 2 ≤ (p : ℝ)) (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ ^ 2 ≤ γ * τ ^ 2 / 64)
    (x : Fin C.d → ℝ) (hx : x ∈ Set.Icc (0 : Fin C.d → ℝ) 1)
    (hfix : nnorm (circuitMap τ p C x - x) ≤ δ) :
    1 / (C.d : ℝ) * ({i : Fin C.d | τ / 4 < |circuitMap τ p C x i - x i|}.ncard : ℝ) ≤
      16 * δ ^ 2 / τ ^ 2 ∧
    16 * δ ^ 2 / τ ^ 2 ≤ γ / 4 ∧
    (∀ i : Fin C.d, |circuitMap τ p C x i - x i| ≤ τ / 4 →
      |gateMap τ (C.gates.get i) (C.valO x (C.gates.get i).argA) (C.valO x (C.gates.get i).argB) -
        x i| ≤ τ / 2 ∧ GateSat τ C x i) ∧
    (1 - γ) * (C.d : ℝ) ≤ ({i : Fin C.d | GateSat τ C x i}.ncard : ℝ) := by
  classical
  set r : Fin C.d → ℝ := fun i => circuitMap τ p C x i - x i with hr
  set S := Finset.univ.filter (fun i : Fin C.d => τ / 4 < |r i|) with hS
  set G := Finset.univ.filter (fun i : Fin C.d => GateSat τ C x i) with hG
  have hSn : ({i : Fin C.d | τ / 4 < |circuitMap τ p C x i - x i|}.ncard) = S.card := by
    rw [Set.ncard_eq_toFinset_card']; congr 1; ext i; simp [S, r]
  have hGn : ({i : Fin C.d | GateSat τ C x i}.ncard) = G.card := by
    rw [Set.ncard_eq_toFinset_card']; congr 1; ext i; simp [G]
  rw [hSn, hGn]
  have hsum : ∑ i, r i ^ 2 = (C.d : ℝ) * nnorm (circuitMap τ p C x - x) ^ 2 := by
    rw [nnorm_sq]; simp only [Fintype.card_fin, Pi.sub_apply, r]
    rcases Nat.eq_zero_or_pos C.d with h | h
    · have : IsEmpty (Fin C.d) := by rw [h]; infer_instance
      simp
    · have : (C.d : ℝ) ≠ 0 := by exact_mod_cast h.ne'
      field_simp
  have hn0 : 0 ≤ nnorm (circuitMap τ p C x - x) := Real.sqrt_nonneg _
  have hsq : nnorm (circuitMap τ p C x - x) ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ hn0 hfix 2
  have hcard : (S.card : ℝ) * (τ / 4) ^ 2 ≤ (C.d : ℝ) * δ ^ 2 := by
    have h1 : (S.card : ℝ) * (τ / 4) ^ 2 ≤ ∑ i ∈ S, r i ^ 2 := by
      have := Finset.card_nsmul_le_sum S (fun i => r i ^ 2) ((τ / 4) ^ 2) (by
        intro i hi
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have h0 : 0 ≤ τ / 4 := by positivity
        rw [← sq_abs (r i)]
        exact pow_le_pow_left₀ h0 hi.le 2)
      simpa [nsmul_eq_mul] using this
    have h2 : ∑ i ∈ S, r i ^ 2 ≤ ∑ i, r i ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => sq_nonneg _)
    rw [hsum] at h2
    calc (S.card : ℝ) * (τ / 4) ^ 2 ≤ C.d * nnorm (circuitMap τ p C x - x) ^ 2 := h1.trans h2
      _ ≤ C.d * δ ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
  have hτ2 : 0 < (τ / 4) ^ 2 := by positivity
  have c1 : 1 / (C.d : ℝ) * (S.card : ℝ) ≤ 16 * δ ^ 2 / τ ^ 2 := by
    rcases Nat.eq_zero_or_pos C.d with h | h
    · simp [h]; positivity
    · have hd : (0:ℝ) < C.d := by exact_mod_cast h
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hd (by positivity)]
      have e : 16 * δ ^ 2 * (C.d : ℝ) = (C.d * δ ^ 2) * 16 := by ring
      rw [e]
      have e2 : (S.card : ℝ) * τ ^ 2 = (S.card * (τ / 4) ^ 2) * 16 := by ring
      rw [e2]; linarith
  have c2 : 16 * δ ^ 2 / τ ^ 2 ≤ γ / 4 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have c3 := fun i (hi : |circuitMap τ p C x i - x i| ≤ τ / 4) => gate_ok C hwf τ hτ0 p hp x hx i hi
  refine ⟨c1, c2, c3, ?_⟩
  have hsub : Finset.univ.filter (fun i : Fin C.d => ¬ (τ / 4 < |r i|)) ⊆ G := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (c3 i hi).2
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin C.d))) (fun i : Fin C.d => τ / 4 < |r i|)
  rw [Finset.card_univ, Fintype.card_fin] at hsplit
  have hle := Finset.card_le_card hsub
  have hSb : (S.card : ℝ) ≤ γ / 4 * C.d := by
    have : (S.card : ℝ) * τ ^ 2 ≤ C.d * (16 * δ ^ 2) := by nlinarith
    have h16 : (C.d : ℝ) * (16 * δ ^ 2) ≤ C.d * (γ / 4 * τ ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity); nlinarith
    have : (S.card : ℝ) * τ ^ 2 ≤ (γ / 4 * C.d) * τ ^ 2 := by nlinarith
    exact le_of_mul_le_mul_right this (by positivity)
  have hGc : (C.d : ℝ) - S.card ≤ G.card := by
    have : (S.card : ℝ) + (Finset.univ.filter (fun i : Fin C.d => ¬ (τ / 4 < |r i|))).card = C.d := by
      exact_mod_cast hsplit
    have h2 : ((Finset.univ.filter (fun i : Fin C.d => ¬ (τ / 4 < |r i|))).card : ℝ) ≤ G.card := by
      exact_mod_cast hle
    linarith
  have hd0 : (0:ℝ) ≤ C.d := by positivity
  nlinarith
