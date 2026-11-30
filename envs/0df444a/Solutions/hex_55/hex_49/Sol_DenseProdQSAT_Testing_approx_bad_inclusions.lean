-- Prove2me | solution 1 for DenseProdQSAT.Testing.approx_bad_inclusions
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:30:14.428854+00:00
-- url     : https://prove2.me/submissions/d88d685f-092d-4e88-ac64-9dfeafec24cf

import Definitions.hex_5a.hex_94.Def_DenseProdQSAT_Testing_Approximation
set_option autoImplicit false

open DenseProdQSAT.Testing

namespace ABI

lemma tau_J_gt {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : ε / 32 < Tau (ScaleCount ε) := by
  unfold Tau ScaleCount
  set x := Real.log (16 / ε) / Real.log 2 with hx
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h16 : 1 < 16 / ε := by rw [lt_div_iff₀ hε]; linarith
  have hxpos : 0 ≤ x := div_nonneg (Real.log_pos h16).le hl2.le
  have hJ : ((⌈x⌉₊ : ℕ) : ℝ) < x + 1 := Nat.ceil_lt_add_one hxpos
  have h2J : (2:ℝ) ^ ⌈x⌉₊ < 32 / ε := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
    have : Real.log 2 * (⌈x⌉₊ : ℝ) < Real.log 2 * (x + 1) := mul_lt_mul_of_pos_left hJ hl2
    calc Real.exp (Real.log 2 * (⌈x⌉₊ : ℝ)) < Real.exp (Real.log 2 * (x + 1)) :=
          Real.exp_lt_exp.mpr this
      _ = 32 / ε := by
        rw [mul_add, hx, mul_div_cancel₀ _ hl2.ne', mul_one, Real.exp_add,
          Real.exp_log (by positivity), Real.exp_log (by norm_num)]
        ring
  rw [inv_pow]
  have hpos : (0:ℝ) < 2 ^ ⌈x⌉₊ := by positivity
  rw [lt_inv_comm₀ (by positivity) hpos, inv_div]
  exact h2J

lemma tau_anti {i j : ℕ} (h : i ≤ j) : Tau j ≤ Tau i :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

lemma satisfiesOn_mono {n k d : ℕ} (Φ : Instance n k d) {C D : Finset (Fin n)} (h : C ⊆ D)
    {ψ : States n d} (hs : SatisfiesOn Φ D ψ) : SatisfiesOn Φ C ψ :=
  ⟨fun x hx => hs.1 x (h hx), fun S hS => hs.2 S (hS.trans h)⟩

lemma isLocal_take {n k d : ℕ} (Φ : Instance n k d) {F : List (Fin n)} {ψ : States n d}
    (hA : IsLocal Φ F ψ) (t : ℕ) : IsLocal Φ (F.take t) ψ :=
  ⟨hA.1.sublist (List.take_sublist _ _),
    satisfiesOn_mono Φ (fun x hx => by
      rw [List.mem_toFinset] at hx ⊢; exact List.mem_of_mem_take hx) hA.2⟩

/-- The mixed tensor of the single-site vector `v` at `y ∈ S` with the assigned states equals the
product vector of the updated assignment. -/
lemma mixedTensor_singleton_eq {n d : ℕ} (S : Finset (Fin n)) (y : Fin n) (hyS : y ∈ S)
    (hXS : ({y} : Finset (Fin n)) ⊆ S) (ψ : States n d) (v : Fin d → ℂ) :
    MixedTensor {y} S hXS ψ (fun a : Config d {y} => v (a ⟨y, Finset.mem_singleton_self y⟩)) =
      ProductVector S (Function.update ψ y v) := by
  funext a
  simp only [MixedTensor, LinearMap.coe_mk, AddHom.coe_mk, ProductVector]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨y, hyS⟩ : S))]
  congr 1
  · simp [Function.update_self]
  · refine Finset.prod_bij (fun z _ => ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩) ?_ ?_ ?_ ?_
    · intro z _
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq]
      intro h
      have := (Finset.mem_sdiff.mp z.2).2
      apply this
      rw [Finset.mem_singleton]
      exact congrArg Subtype.val h
    · intro z₁ _ z₂ _ h
      have h' := congrArg Subtype.val h
      exact Subtype.ext h'
    · intro w hw
      refine ⟨⟨w.1, Finset.mem_sdiff.mpr ⟨w.2, ?_⟩⟩, Finset.mem_univ _, rfl⟩
      rw [Finset.mem_singleton]
      intro h
      apply (Finset.mem_erase.mp hw).1
      exact Subtype.ext h
    · intro z _
      have hz : (z : Fin n) ≠ y := by
        have := (Finset.mem_sdiff.mp z.2).2
        rw [Finset.mem_singleton] at this
        exact this
      simp [Function.update_of_ne hz]

lemma isLocal_extend {n k d : ℕ} (Φ : Instance n k d) {F : List (Fin n)} {ψ : States n d}
    (hA : IsLocal Φ F ψ) {y : Fin n} (hy : y ∉ F) {v : Fin d → ℂ}
    (hc : Compatible Φ F ψ y v) : IsLocal Φ (F ++ [y]) (Function.update ψ y v) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [List.nodup_append_comm]
    exact List.nodup_cons.mpr ⟨hy, hA.1⟩
  · intro x hx
    by_cases hxy : x = y
    · subst hxy; rw [Function.update_self]; exact hc.1
    · rw [Function.update_of_ne hxy]
      apply hA.2.1
      rw [List.mem_toFinset] at hx ⊢
      rcases List.mem_append.mp hx with h | h
      · exact h
      · exact absurd (List.mem_singleton.mp h) hxy
  · intro S hS
    by_cases hyS : y ∈ S.val
    · have hmem := hc.2
      unfold ExtensionSpace at hmem
      have hXS : ({y} : Finset (Fin n)) ⊆ S.val := Finset.singleton_subset_iff.mpr hyS
      have hSF : S.val ⊆ F.toFinset ∪ {y} := by
        intro z hz
        have := hS hz
        rw [List.mem_toFinset, List.mem_append] at this
        rw [Finset.mem_union, List.mem_toFinset, Finset.mem_singleton]
        rcases this with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_singleton.mp h)
      rw [Submodule.mem_iInf] at hmem
      have h1 := hmem S
      rw [Submodule.mem_iInf] at h1
      have h2 := h1 hXS
      rw [Submodule.mem_iInf] at h2
      have h3 := h2 hSF
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Matrix.toLin'_apply,
        mixedTensor_singleton_eq S.val y hyS hXS ψ v] at h3
      exact h3
    · have hPV : ProductVector S.val (Function.update ψ y v) = ProductVector S.val ψ := by
        funext a
        unfold ProductVector
        refine Finset.prod_congr rfl (fun z _ => ?_)
        have hz : (z : Fin n) ≠ y := fun h => hyS (h ▸ z.2)
        rw [Function.update_of_ne hz]
      rw [hPV]
      apply hA.2.2
      intro z hz
      have := hS hz
      rw [List.mem_toFinset, List.mem_append] at this
      rw [List.mem_toFinset]
      rcases this with h | h
      · exact h
      · exact absurd (List.mem_singleton.mp h ▸ hz) hyS

lemma drop_close {n k d L : ℕ} (Φ : Instance n k d) (ε : ℝ) (Q : CollectionFamily n k L)
    (hQ : AccurateFamily Φ ε Q) (F : List (Fin n)) (ψ : States n d) (hA : IsLocal Φ F ψ)
    (hF : (F.length : ℝ) ≤ 4 * Real.exp d / Tau (ScaleCount ε)) (y : Fin n) (hy : y ∉ F)
    (v : Fin d → ℂ) (hc : Compatible Φ F ψ y v) :
    |ExactDrop Φ F ψ y v - ApproxDrop Φ Q F ψ y v| ≤ ε / 128 * (n : ℝ) ^ (k - 1) := by
  have h1 := hQ F ψ hA (by linarith)
  have h2 := hQ (F ++ [y]) (Function.update ψ y v) (isLocal_extend Φ hA hy hc)
    (by simp only [List.length_append, List.length_singleton]; push_cast; linarith)
  unfold ExactDrop ApproxDrop
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end ABI

theorem solution {n k d L : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) (hd : 1 ≤ d)
    (hL : 1 ≤ L) (Φ : Instance n k d) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (Q : CollectionFamily n k L) (hQ : AccurateFamily Φ ε Q)
    (F : List (Fin n)) (ψ : States n d) (hA : IsLocal Φ F ψ)
    (hF : (F.length : ℝ) ≤ 4 * Real.exp d / Tau (ScaleCount ε))
    (i : ℕ) (hi : i ∈ Finset.Icc 1 (ScaleCount ε)) :
    BadSet Φ F ψ i ⊆ ApproxBadSet Φ Q F ψ i ∧
      ApproxBadSet Φ Q F ψ i ⊆ BadSet Φ F ψ (i + 1) := by
  classical
  have hτ : ε / 32 < Tau i :=
    lt_of_lt_of_le (ABI.tau_J_gt hε hε1) (ABI.tau_anti (Finset.mem_Icc.mp hi).2)
  have hnk : (0:ℝ) ≤ (n:ℝ) ^ (k - 1) := by positivity
  have hgap : 0 ≤ (Tau i / 4 - ε / 128) * (n:ℝ) ^ (k - 1) :=
    mul_nonneg (by linarith) hnk
  have key : ∀ t ≤ F.length, ∀ y, y ∉ F → ∀ v, Compatible Φ (F.take t) ψ y v →
      |ExactDrop Φ (F.take t) ψ y v - ApproxDrop Φ Q (F.take t) ψ y v| ≤
        ε / 128 * (n:ℝ) ^ (k - 1) := by
    intro t _ y hy v hc
    refine ABI.drop_close Φ ε Q hQ _ ψ (ABI.isLocal_take Φ hA t) ?_ y
      (fun h => hy (List.mem_of_mem_take h)) v hc
    have : ((F.take t).length : ℝ) ≤ F.length := by
      rw [List.length_take]; exact_mod_cast min_le_right _ _
    linarith
  have hy_notin : ∀ y, y ∈ Finset.univ \ F.toFinset → y ∉ F := by
    intro y hy; simpa using hy
  have htau2 : Tau (i + 1) = Tau i / 2 := by unfold Tau; rw [pow_succ]; ring
  constructor
  · intro y hy
    unfold BadSet at hy; unfold ApproxBadSet
    rw [Finset.mem_filter] at hy ⊢
    refine ⟨hy.1, fun t ht v hc => ?_⟩
    have h1 := hy.2 t ht v hc
    have h2 := key t ht y (hy_notin y hy.1) v hc
    rw [abs_le] at h2
    linarith [h2.1, h2.2]
  · intro y hy
    unfold ApproxBadSet at hy; unfold BadSet
    rw [Finset.mem_filter] at hy ⊢
    refine ⟨hy.1, fun t ht v hc => ?_⟩
    have h1 := hy.2 t ht v hc
    have h2 := key t ht y (hy_notin y hy.1) v hc
    rw [abs_le] at h2
    rw [htau2]
    linarith [h2.1, h2.2]
