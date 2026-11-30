-- Prove2me | solution 1 for BramsonQueueing.Classical.PF.mass_tsum
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:12:24.147998+00:00
-- url     : https://prove2.me/submissions/2bccba59-94df-40c1-a155-bc3d00806edb

import Definitions.hex_cd.hex_d3.Def_BramsonQueueing_Classical_Stations

open scoped NNReal ENNReal

namespace BramsonQueueing.Classical

theorem PFmt_pi_fin_tsum {T : Type*} : ∀ (n : ℕ) (f : Fin n → T → ℝ≥0∞),
    ∑' v : Fin n → T, ∏ i, f i (v i) = ∏ i, ∑' a, f i a
  | 0, f => by simp
  | n + 1, f => by
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => T)).tsum_eq]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [ENNReal.tsum_prod']
    simp_rw [ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_mul_right, PFmt_pi_fin_tsum n (fun i => f i.succ)]

theorem PFmt_F_ofFn {A : Type*} (G : A → ℕ → ℝ≥0∞) {n : ℕ} (w : Fin n → A) :
    ∏ i : Fin (List.ofFn w).length, G ((List.ofFn w).get i) i.val = ∏ i : Fin n, G (w i) i.val := by
  rw [← Fin.prod_congr' _ (List.length_ofFn (f := w)).symm]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp

theorem PFmt_F_ofFn_map {A B : Type*} (G : A → ℕ → ℝ≥0∞) (φ : B → A) {n : ℕ} (w : Fin n → B) :
    ∏ i : Fin ((List.ofFn w).map φ).length, G (((List.ofFn w).map φ).get i) i.val =
      ∏ i : Fin n, G (φ (w i)) i.val := by
  have hl : n = ((List.ofFn w).map φ).length := by simp
  rw [← Fin.prod_congr' _ hl]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp

theorem PFmt_state_tsum {C : Type*} (D : Station C) (F : List (C × ℕ × ℕ) → ℝ≥0∞) :
    ∑' x : D.State, F x.val = ∑' L : List {a : C × ℕ × ℕ // D.jobValid a}, F (L.map Subtype.val) := by
  let e : List {a : C × ℕ × ℕ // D.jobValid a} → D.State := fun L => ⟨L.map Subtype.val, by
    intro a ha
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
    exact b.property⟩
  have he : Function.Bijective e := by
    constructor
    · intro L1 L2 h12
      have := congrArg Subtype.val h12
      exact (List.map_injective_iff.2 Subtype.val_injective) this
    · intro x
      refine ⟨x.val.pmap Subtype.mk x.property, ?_⟩
      apply Subtype.ext
      show List.map Subtype.val (x.val.pmap Subtype.mk x.property) = x.val
      simp [List.map_pmap]
  exact ((Equiv.ofBijective e he).tsum_eq (fun x => F x.val)).symm

end BramsonQueueing.Classical

open BramsonQueueing.Classical

theorem solution {C : Type*} [Fintype C] (D : Station C) (hD : D.Valid)
    (α : C → ℝ≥0∞) (hα : ∀ k, α k ≠ ⊤) (hB : D.normalizer α ≠ ⊤) :
    ∑' x, D.mass α x = 1 := by
  classical
  set g : C × ℕ × ℕ → ℝ≥0∞ := fun a => D.prob a.1 a.2.1 * D.meanStage a.1 a.2.1 * α a.1 with hg
  set G : ℝ≥0∞ := ∑' a : {a : C × ℕ × ℕ // D.jobValid a}, g a.val with hG

  have hGload : G = D.load α := by
    rw [hG]
    change ∑' a : ({a | D.jobValid a} : Set (C × ℕ × ℕ)), g a.val = _
    rw [tsum_subtype (s := {a | D.jobValid a}) g]
    rw [ENNReal.tsum_prod', tsum_fintype]
    simp only [Station.load]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => k ∈ D.classes)]
    have hz : ∑ k ∈ Finset.univ.filter (fun k => k ∉ D.classes),
        ∑' p : ℕ × ℕ, {a | D.jobValid a}.indicator g (k, p) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      simp only [Finset.mem_filter] at hk
      refine ENNReal.tsum_eq_zero.2 fun p => ?_
      simp [Set.indicator, Station.jobValid, hk.2]
    rw [hz, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [ENNReal.tsum_prod']
    simp only [Station.mean]
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun s => ?_
    have hv : ∀ v : ℕ, {a | D.jobValid a}.indicator g (k, s, v) =
        if v ∈ Finset.Icc 1 s then D.prob k s * D.meanStage k s * α k else 0 := by
      intro v
      by_cases hp : 0 < D.prob k s
      · simp [Set.indicator, Station.jobValid, hk, hp, hg]
      · have : D.prob k s = 0 := by simpa using hp
        simp [Set.indicator, hg, this]
    simp_rw [hv]
    rw [tsum_eq_sum (s := Finset.Icc 1 s) (by intro v hv; simp [hv]), Finset.sum_ite_mem,
      Finset.inter_self, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    simp only [add_tsub_cancel_right]
    ring

  set h : ℕ → ℝ≥0∞ := fun n => ∏ i ∈ Finset.range n, ((D.phi (i+1) : ℝ≥0∞))⁻¹ with hh
  have hphi : ∀ i, (D.phi (i+1) : ℝ≥0∞) ≠ 0 := fun i => by
    have := hD.2.1 (i+1) (Nat.succ_pos i)
    exact_mod_cast this.ne'
  have hmassF : ∀ x : D.State, D.mass α x = (D.normalizer α)⁻¹ *
      ∏ i : Fin x.val.length, (fun (a : C × ℕ × ℕ) (j : ℕ) => g a / (D.phi (j+1) : ℝ≥0∞))
        (x.val.get i) i.val := fun x => rfl
  have hsum : ∑' x, D.mass α x = (D.normalizer α)⁻¹ * ∑' n : ℕ, G ^ n * h n := by
    simp_rw [hmassF]
    rw [ENNReal.tsum_mul_left]
    congr 1
    rw [PFmt_state_tsum D (fun L => ∏ i : Fin L.length,
        (fun (a : C × ℕ × ℕ) (j : ℕ) => g a / (D.phi (j+1) : ℝ≥0∞)) (L.get i) i.val),
      ← (List.equivSigmaTuple (α := {a : C × ℕ × ℕ // D.jobValid a})).symm.tsum_eq,
      ENNReal.tsum_sigma']
    refine tsum_congr fun n => ?_
    show ∑' v : Fin n → {a : C × ℕ × ℕ // D.jobValid a},
      (∏ i : Fin (List.map Subtype.val (List.ofFn v)).length,
        g ((List.map Subtype.val (List.ofFn v)).get i) / (D.phi (i.val+1) : ℝ≥0∞)) = _
    simp_rw [PFmt_F_ofFn_map (fun (a : C × ℕ × ℕ) (j : ℕ) => g a / (D.phi (j+1) : ℝ≥0∞))
      Subtype.val]
    rw [PFmt_pi_fin_tsum n (fun i (a : {a : C × ℕ × ℕ // D.jobValid a}) => g a.val / (D.phi (i.val+1) : ℝ≥0∞))]
    simp_rw [div_eq_mul_inv, ENNReal.tsum_mul_right]
    rw [Finset.prod_mul_distrib, Fin.prod_const, ← hG, hh,
      Fin.prod_univ_eq_prod_range (fun i => ((D.phi (i+1) : ℝ≥0∞))⁻¹) n]
  have hnorm : D.normalizer α = ∑' n : ℕ, G ^ n * h n := by
    simp only [Station.normalizer, hGload, hh]
    refine tsum_congr fun n => ?_
    rw [div_eq_mul_inv]
    congr 1
    have : ∀ i ∈ Finset.range n, ((D.phi (i+1) : ℝ≥0∞))⁻¹ = (((D.phi (i+1))⁻¹ : ℝ≥0) : ℝ≥0∞) :=
      fun i _ => (ENNReal.coe_inv (by exact_mod_cast hphi i)).symm
    rw [Finset.prod_congr rfl this]
    have hne : (∏ i ∈ Finset.range n, D.phi (i+1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => by exact_mod_cast hphi i
    rw [← ENNReal.coe_finset_prod, ← ENNReal.coe_inv hne, ← Finset.prod_inv_distrib,
      ENNReal.coe_finset_prod]
  have hB0 : D.normalizer α ≠ 0 := by
    intro h0
    have : (1 : ℝ≥0∞) ≤ D.normalizer α := by
      simp only [Station.normalizer]
      refine le_trans ?_ (ENNReal.le_tsum 0)
      simp
    rw [h0] at this
    exact absurd this (by simp)
  rw [hsum, ← hnorm, ENNReal.inv_mul_cancel hB0 hB]
