-- Prove2me | solution 1 for AdaptiveRefresh.Main.RAMImplementation.ram_exact_execution
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-11T21:11:08.90239+00:00
-- url     : https://prove2.me/submissions/af8d1fe4-994e-4931-8ac0-6c7d0ee151df

import Definitions.hex_6c.hex_02.Def_AdaptiveRefresh_Main_RAMExecutionBounds
import Theorems.hex_07.hex_d9.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_exact_trace
open VehicleRoutingSurvey.Routing MeasureTheory AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation
namespace ExactOutputBounds

theorem capacity_bits_le_log (m : ℕ) :
    (1 : ℝ) + ((max 2 m).log2 : ℝ) ≤ 2 * logCapacity m := by
  let M := max 2 m
  have hM : 2 ≤ M := le_max_left _ _
  have hpow : (2:ℝ)^M.log2 ≤ (M:ℝ) := by
    exact_mod_cast Nat.log2_self_le (show M ≠ 0 by omega)
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  have hhalf : (1/2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hx := mul_le_mul_of_nonneg_left hhalf (show 0 ≤ (M.log2 : ℝ) by positivity)
  change 1 + (M.log2 : ℝ) ≤ 2*(1+Real.log (M:ℝ))
  linarith

def exactFrontFirstWorkBound (n m g : ℕ) : ℕ :=
  47+25*g+(12*n+15*g+8+
    (6*((max 2 m).log2+1)+((max 2 m).log2+1)*(5*(max 2 m).log2+10)+32))+11+22*g

private theorem one_le_accuracy {η : ℝ} (hp : 0 < η) (hs : η < 1/2) : 1 ≤ η⁻¹ := by
  rw [inv_eq_one_div]
  exact (le_div_iff₀ hp).mpr (by linarith)

private theorem one_le_capacity (m : ℕ) : 1 ≤ logCapacity m := by
  unfold logCapacity
  have : (1:ℝ) ≤ (max 2 m : ℕ) := by exact_mod_cast (show 1 ≤ max 2 m by omega)
  linarith [Real.log_nonneg this]

theorem exactFront_firstWork_le (B : ResourceBounds) (n m g : ℕ) (η : ℝ) (hg : g ≤ m)
    (hp : 0 < η) (hs : η < 1/2) (hc : 800 ≤ B.initConstant) (he : 2 ≤ B.initLogExponent) :
    (exactFrontFirstWorkBound n m g : ℝ) ≤ initBudget B n m η := by
  let N : ℝ := n+m+1
  let bits : ℝ := ((max 2 m).log2:ℝ)+1
  have hN : 1 ≤ N := by dsimp [N]; linarith [(show 0 ≤ (n:ℝ) by positivity),(show 0 ≤ (m:ℝ) by positivity)]
  have hbits : 1 ≤ bits := by dsimp [bits]; linarith [(show 0 ≤ (((max 2 m).log2:ℕ):ℝ) by positivity)]
  have hn : (n:ℝ) ≤ N := by dsimp [N]; linarith [(show 0 ≤ (m:ℝ) by positivity)]
  have hg' : (g:ℝ) ≤ N := by
    have h' : (g:ℝ) ≤ m := by exact_mod_cast hg
    dsimp [N]; linarith [(show 0 ≤ (n:ℝ) by positivity)]
  have ha : 1 ≤ bits^2 := by nlinarith [sq_nonneg (bits-1)]
  have hb : bits ≤ bits^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hbits) (show 0 ≤ bits by linarith)]
  have hNb := mul_le_mul_of_nonneg_left ha (show 0 ≤ N by linarith)
  have hNb' := mul_le_mul_of_nonneg_right hN (show 0 ≤ bits^2 by positivity)
  have hcost : (exactFrontFirstWorkBound n m g : ℝ) ≤ 200*N*bits^2 := by
    unfold exactFrontFirstWorkBound
    push_cast
    change 47+25*(g:ℝ)+(12*(n:ℝ)+15*g+8+(6*bits+bits*(5*(((max 2 m).log2:ℕ):ℝ)+10)+32))+11+22*g ≤ _
    have hx : (((max 2 m).log2:ℕ):ℝ) = bits-1 := by dsimp [bits]; ring
    rw [hx]
    nlinarith only [hn,hg',hN,hb,hNb,hNb',ha]
  have hcap := one_le_capacity m
  have hscale : bits^2 ≤ (2*logCapacity m)^2 := by
    have h := capacity_bits_le_log m
    have h' : bits ≤ 2*logCapacity m := by simpa [bits,add_comm] using h
    gcongr
  have hlog : logCapacity m ^ 2 ≤ logCapacity m ^ B.initLogExponent :=
    pow_le_pow_right₀ hcap he
  calc
    _ ≤ 200*N*bits^2 := hcost
    _ ≤ 200*N*(2*logCapacity m)^2 := by gcongr
    _ = 800*N*logCapacity m^2 := by ring
    _ ≤ B.initConstant*N*logCapacity m^B.initLogExponent := by gcongr
    _ ≤ initBudget B n m η := by
      change _ ≤ _ * η⁻¹ ^ B.initAccuracyExponent
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (one_le_accuracy hp hs))

theorem exactFront_size_of_few_edges (B : ResourceBounds) (n m : ℕ) (η : ℝ)
    (g : ℕ) (hg : g ≤ n) (hc : 1 ≤ B.sizeConstant) (hp : 0 < η) (hs : η < 1/2) :
    (g : ℝ) ≤ sizeBudget B n m η := by
  have hn : (g:ℝ) ≤ n := by exact_mod_cast hg
  have hB : 0 ≤ B.sizeConstant := by linarith
  have hL : 0 ≤ logCapacity m := (by linarith [one_le_capacity m])
  refine hn.trans ?_
  unfold sizeBudget
  calc
    (n:ℝ) ≤ B.sizeConstant*n := le_mul_of_one_le_left (by positivity) hc
    _ ≤ _ * logCapacity m ^ B.sizeLogExponent :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ (one_le_capacity m))
    _ ≤ _ * η⁻¹ ^ B.sizeAccuracyExponent :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ (one_le_accuracy hp hs))

private lemma le_foldl_max (l : List ℝ) (a : ℝ) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons x xs ih => exact (le_max_left a x).trans (ih _)

private lemma mem_le_foldl_max {l : List ℝ} {x a : ℝ} (hx : x ∈ l) : x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact (le_max_right a _).trans (le_foldl_max ys _)
    · exact ih hx

private theorem exactBranch_delta_pos (n : ℕ) (G : Graph) (hG : ValidGraph n G)
    (hw : ∀ e ∈ G, e.weight = 1) (hne : G ≠ []) :
    0 < initialMaxDegree n G := by
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil G hne
  obtain ⟨hu, hv, huv, _⟩ := hG.2 e he
  let eu : Fin n := ⟨e.u, hu⟩
  let ev : Fin n := ⟨e.v, hv⟩
  have h1 : (0 : ℝ) < pairWeights n G eu ev := by
    have hgen : ∀ (L : Graph), (∀ f ∈ L, f.weight = 1) → e ∈ L → 0 < pairWeights n L eu ev := by
      intro L hLw heL
      induction L with
      | nil => cases heL
      | cons x xs ih =>
        unfold pairWeights at ih ⊢
        simp only [List.map_cons, List.sum_cons]
        have hx0 : 0 ≤ if (x.u = eu.val ∧ x.v = ev.val) ∨ (x.v = eu.val ∧ x.u = ev.val)
            then x.weight else 0 := by
          split
          · rw [hLw x List.mem_cons_self]; norm_num
          · exact le_rfl
        rcases List.mem_cons.mp heL with rfl | hxs
        · have hxnonneg : 0 ≤ (xs.map fun f =>
              if (f.u = eu.val ∧ f.v = ev.val) ∨ (f.v = eu.val ∧ f.u = ev.val)
              then f.weight else 0).sum := by
            apply List.sum_nonneg
            intro y hy
            obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hy
            split
            · rw [hLw f (List.mem_cons_of_mem e hf)]; norm_num
            · exact le_rfl
          have hc : (e.u = eu.val ∧ e.v = ev.val) ∨ (e.v = eu.val ∧ e.u = ev.val) :=
            Or.inl ⟨rfl, rfl⟩
          rw [if_pos hc, hLw e List.mem_cons_self]
          linarith
        · have hxs_pos := ih (fun f hf => hLw f (List.mem_cons_of_mem x hf)) hxs
          linarith
    exact hgen G hw he
  have hpw_nonneg : ∀ v : Fin n, 0 ≤ pairWeights n G eu v := by
    intro v
    apply List.sum_nonneg
    intro y hy
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hy
    split
    · rw [hw f hf]; norm_num
    · exact le_rfl
  have hdeg : 0 < degree n G eu := by
    change 0 < ∑ v : Fin n, pairWeights n G eu v
    exact lt_of_lt_of_le h1 (Finset.single_le_sum (fun v _ => hpw_nonneg v) (Finset.mem_univ ev))
  exact lt_of_lt_of_le hdeg (mem_le_foldl_max (List.mem_ofFn.mpr ⟨eu, rfl⟩))

private lemma pairWeights_sublist_le {n : ℕ} {H G : Graph}
    (hw : ∀ e ∈ G, 0 ≤ e.weight) (hsub : H.Sublist G) (u v : Fin n) :
    pairWeights n H u v ≤ pairWeights n G u v := by
  induction hsub with
  | slnil => exact le_rfl
  | cons e h ih =>
    have hw' := ih (fun f hf => hw f (List.mem_cons_of_mem e hf))
    unfold pairWeights at hw' ⊢
    simp only [List.map_cons, List.sum_cons]
    have hnonneg : 0 ≤ if (e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val)
        then e.weight else 0 := by split <;> [exact hw e List.mem_cons_self; exact le_rfl]
    linarith
  | cons_cons e h ih =>
    have hw' := ih (fun f hf => hw f (List.mem_cons_of_mem e hf))
    unfold pairWeights at hw' ⊢
    simp only [List.map_cons, List.sum_cons]
    linarith

private theorem exactBranch_degree_le_initial (n : ℕ) (G H : Graph) (u : Fin n)
    (hw : ∀ e ∈ G, e.weight = 1) (hsub : H.Sublist G) :
    degree n H u ≤ initialMaxDegree n G := by
  have hle : degree n H u ≤ degree n G u := by
    change (∑ v : Fin n, pairWeights n H u v) ≤ ∑ v : Fin n, pairWeights n G u v
    exact Finset.sum_le_sum fun v _ =>
      pairWeights_sublist_le (fun e he => by rw [hw e he]; norm_num) hsub u v
  exact hle.trans (mem_le_foldl_max (List.mem_ofFn.mpr ⟨u, rfl⟩))

private theorem exactBranch_total_degree (n : ℕ) (H : Graph)
    (hids : ∀ e ∈ H, e.u < n ∧ e.v < n ∧ e.u ≠ e.v) :
    (∑ u : Fin n, degree n H u) = 2 * (H.map Edge.weight).sum := by
  induction H with
  | nil => simp [degree, SpectralSparsify.Sampling.wDegree, pairWeights]
  | cons e es ih =>
    have hes : ∀ f ∈ es, f.u < n ∧ f.v < n ∧ f.u ≠ f.v :=
      fun f hf => hids f (List.mem_cons_of_mem e hf)
    obtain ⟨hu, hv, huv⟩ := hids e List.mem_cons_self
    have ih' := ih hes
    have hsplit : ∀ u : Fin n,
        degree n (e :: es) u = degree n es u +
          ∑ v : Fin n, if (e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val)
            then e.weight else 0 := by
      intro u
      change (∑ v : Fin n, pairWeights n (e :: es) u v) =
        (∑ v : Fin n, pairWeights n es u v) + _
      simp only [pairWeights, List.map_cons, List.sum_cons, Finset.sum_add_distrib]
      ring
    simp_rw [hsplit, Finset.sum_add_distrib, ih', List.map_cons, List.sum_cons]
    have hpair :
        (∑ u : Fin n, ∑ v : Fin n,
          if (e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val) then e.weight else 0) =
          2 * e.weight := by
      let eu : Fin n := ⟨e.u, hu⟩
      let ev : Fin n := ⟨e.v, hv⟩
      have heuv : eu ≠ ev := fun h => huv (congrArg Fin.val h)
      have hterm : ∀ u v : Fin n,
          (if (e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val) then e.weight else 0) =
          (if u = eu ∧ v = ev then e.weight else 0) +
            (if u = ev ∧ v = eu then e.weight else 0) := by
        intro u v
        have hdisj : ¬ ((u = eu ∧ v = ev) ∧ (u = ev ∧ v = eu)) :=
          fun h => heuv (h.1.1.symm.trans h.2.1)
        by_cases h1 : u = eu ∧ v = ev
        · rcases h1 with ⟨rfl, rfl⟩
          simp [eu, ev, huv, huv.symm]
        · by_cases h2 : u = ev ∧ v = eu
          · rcases h2 with ⟨rfl, rfl⟩
            simp [eu, ev, huv, huv.symm]
          · have hno : ¬ ((e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val)) := by
              rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
              · exact h1 ⟨Fin.ext ha.symm, Fin.ext hb.symm⟩
              · exact h2 ⟨Fin.ext ha.symm, Fin.ext hb.symm⟩
            simp [h1, h2, hno]
      simp_rw [hterm, Finset.sum_add_distrib]
      have s1 : (∑ u : Fin n, ∑ v : Fin n, if u = eu ∧ v = ev then e.weight else 0) = e.weight := by
        calc
          _ = ∑ u : Fin n, (if u = eu then e.weight else 0) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            by_cases hu' : u = eu
            · subst u; simp
            · simp [hu']
          _ = e.weight := by simp
      have s2 : (∑ u : Fin n, ∑ v : Fin n, if u = ev ∧ v = eu then e.weight else 0) = e.weight := by
        calc
          _ = ∑ u : Fin n, (if u = ev then e.weight else 0) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            by_cases hv' : u = ev
            · subst u; simp
            · simp [hv']
          _ = e.weight := by simp
      rw [s1, s2]; ring
    rw [hpair]; ring

theorem exactBranch_size_when_clipped (n m K : ℕ) (B : ResourceBounds)
    (G H : Graph) (η : ℝ) (hG : ValidGraph n G) (hw : ∀ e ∈ G, e.weight = 1)
    (hsub : H.Sublist G) (hη : 0 < η) (hΔ : 0 < initialMaxDegree n G)
    (hclip : budgetSamplingRate K m η (initialMaxDegree n G) = 1)
    (hB : B.sizeConstant = (10 ^ 4 : ℝ) * (4 * K))
    (hlogExp : B.sizeLogExponent = 2) (haccExp : B.sizeAccuracyExponent = 2) :
    (H.length : ℝ) ≤ sizeBudget B n m η := by
  let Δ := initialMaxDegree n G
  let M := max 2 m
  let L := logCapacity m
  let b : ℝ := 1 + (M.log2 : ℝ)
  have hM : 2 ≤ M := le_max_left _ _
  have hpow : (2 : ℝ) ^ M.log2 ≤ (M : ℝ) := by
    exact_mod_cast Nat.log2_self_le (show M ≠ 0 by omega)
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  have hL : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ M by omega))
  have hbound : b ≤ 2 * L := by
    have hhalf : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hx := mul_le_mul_of_nonneg_left hhalf (show 0 ≤ (M.log2 : ℝ) by positivity)
    change b ≤ 2 * (1 + Real.log (M : ℝ))
    dsimp [b]
    linarith
  have hraw : 1 ≤ 10 ^ 4 * (K : ℝ) * Δ⁻¹ * η⁻¹ ^ 2 * b ^ 2 := by
    change min 1 _ = 1 at hclip
    exact hclip ▸ min_le_right _ _
  have hdeg : Δ ≤ 10 ^ 4 * (4 * K : ℝ) * L ^ 2 * η⁻¹ ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hraw hΔ.le
    have h' : Δ ≤ 10 ^ 4 * (K : ℝ) * η⁻¹ ^ 2 * b ^ 2 := by
      calc
        _ = 1 * Δ := by ring
        _ ≤ (10 ^ 4 * (K : ℝ) * Δ⁻¹ * η⁻¹ ^ 2 * b ^ 2) * Δ := h
        _ = 10 ^ 4 * (K : ℝ) * η⁻¹ ^ 2 * b ^ 2 * (Δ⁻¹ * Δ) := by ring
        _ = _ := by rw [inv_mul_cancel₀ hΔ.ne', mul_one]
    refine h'.trans ?_
    calc
      _ ≤ 10 ^ 4 * (K : ℝ) * η⁻¹ ^ 2 * (2 * L) ^ 2 := by gcongr
      _ = _ := by ring
  have hids : ∀ e ∈ H, e.u < n ∧ e.v < n ∧ e.u ≠ e.v :=
    fun e he => let h := hG.2 e (hsub.subset he); ⟨h.1, h.2.1, h.2.2.1⟩
  have hweights : (H.map Edge.weight).sum = (H.length : ℝ) := by
    have hrep : H.map Edge.weight = List.replicate H.length 1 := by
      rw [← List.map_const']
      exact List.map_congr_left (fun e he => hw e (hsub.subset he))
    rw [hrep]
    simp
  have hsum : (∑ u : Fin n, degree n H u) ≤ (n : ℝ) * Δ := by
    calc
      _ ≤ ∑ _ : Fin n, Δ := Finset.sum_le_sum fun u _ =>
        exactBranch_degree_le_initial n G H u hw hsub
      _ = _ := by simp
  rw [exactBranch_total_degree n H hids, hweights] at hsum
  rw [sizeBudget, hB, hlogExp, haccExp]
  calc
    _ ≤ (n : ℝ) * Δ := by linarith
    _ ≤ (n : ℝ) * (10 ^ 4 * (4 * K : ℝ) * L ^ 2 * η⁻¹ ^ 2) :=
      mul_le_mul_of_nonneg_left hdeg (by positivity)
    _ = _ := by dsimp [L]; ring

theorem exact_output_reweighted {n : ℕ} {G H : Graph}
    (hG : ValidGraph n G) (h : H.Perm G) : ReweightedSubgraph n G H := by
  refine ⟨(h.map Edge.id).nodup_iff.mpr hG.1, ?_⟩
  intro e he
  have hm := h.mem_iff.mp he
  obtain ⟨hu,hv,hne,hw⟩ := hG.2 e hm
  exact ⟨hu,hv,hne,hw.le,e,hm,rfl,Or.inl ⟨rfl,rfl⟩⟩

end ExactOutputBounds

open ExactOutputBounds
theorem solution (K n m T : ℕ) (η c : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ)
    (hK : 1 ≤ K) (hg : ValidGraph n G) (hm : G.length ≤ m)
    (hw : ∀ e ∈ G, e.weight = 1) (hp : 0 < η) (hs : η < 1/2)
    (hex : G.length ≤ n ∨ budgetSamplingRate K m η (initialMaxDegree n G) = 1)
    (Q : Graph → Graph → Prop) (hQ : ∀ live H, H.Perm live → Q live H) :
    Successful (RAMImplementation.sampledRefreshProgram K) (sampledTransferBounds K c) n m 0 T η G true S Q ω := by
  let B := sampledTransferBounds K c
  have hsize : B.sizeConstant = (10^4:ℝ)*(4*K) := rfl
  have hlog : B.sizeLogExponent = 2 := rfl
  have hacc : B.sizeAccuracyExponent = 2 := rfl
  have hinit : 800 ≤ B.initConstant := by
    change 800 ≤ 10^12*((K:ℝ)+⌈c⌉₊+10)
    linarith [Nat.cast_nonneg (α:=ℝ) K,Nat.cast_nonneg (α:=ℝ) ⌈c⌉₊]
  have he : 2 ≤ B.initLogExponent := by change 2 ≤ 6; decide
  have hupd : 27 ≤ B.updateConstant := (by norm_num : (27:ℝ) ≤ 800).trans hinit
  change Successful (RAMImplementation.sampledRefreshProgram K) B n m 0 T η G true S Q ω
  obtain ⟨cost,hcost,k,hd,hout,hh⟩ := ram_exact_trace K n m T η G S ω hg hm hw hp hex
  let s := interaction (RAMImplementation.sampledRefreshProgram K) n m 0 T η G true S ω k
  change ∀ j o, s.outputs[j]? = some o → o.G.Sublist G ∧ o.H.Perm o.G ∧ o.work = cost+27*j at hh
  change s.outputs ≠ [] at hout
  obtain ⟨first,rest,hlist⟩ : ∃ f r, s.outputs = f :: r := by
    cases h : s.outputs with
    | nil => exact (hout h).elim
    | cons f r => exact ⟨f,r,rfl⟩
  have hf : first.work = cost := by simpa using (hh 0 first (by rw [hlist]; rfl)).2.2
  have hinit' := ExactOutputBounds.exactFront_firstWork_le B n m G.length η hm hp hs hinit he
  refine ⟨k,hd,first,rest,hlist,?_,?_⟩
  · rw [hf]; exact (Nat.cast_le.mpr hcost).trans hinit'
  intro j o hj
  obtain ⟨hsub,hperm,hclock⟩ := hh j o hj
  have ho : ValidGraph n o.G := ⟨(hsub.map Edge.id).nodup hg.1,fun e he => hg.2 e (hsub.subset he)⟩
  refine ⟨ExactOutputBounds.exact_output_reweighted ho hperm,hQ _ _ hperm,?_,?_⟩
  · rw [hperm.length_eq]
    by_cases hsparse : G.length ≤ n
    · have hc : 1 ≤ B.sizeConstant := by
        rw [hsize]
        have hk : (1:ℝ) ≤ K := by exact_mod_cast hK
        norm_num; linarith
      exact ExactOutputBounds.exactFront_size_of_few_edges B n m η _ (hsub.length_le.trans hsparse) hc hp hs
    · have hne : G ≠ [] := by rintro rfl; simp at hsparse
      exact ExactOutputBounds.exactBranch_size_when_clipped n m K B G o.G η hg hw hsub hp
        (ExactOutputBounds.exactBranch_delta_pos n G hg hw hne) (hex.resolve_left hsparse) hsize hlog hacc
  · rw [hf,hclock]
    push_cast
    have hM : (1:ℝ) ≤ (max 2 m : ℕ) := by exact_mod_cast (show 1 ≤ max 2 m by omega)
    have hL : 1 ≤ logCapacity m := by unfold logCapacity; linarith [Real.log_nonneg hM]
    have hη : 1 ≤ η⁻¹ := by rw [inv_eq_one_div]; exact (le_div_iff₀ hp).mpr (by linarith)
    have hpos : 0 ≤ B.updateConstant := by linarith
    have hL0 : 0 ≤ logCapacity m := by linarith
    unfold updateBudget
    calc
      _ = 27*(j:ℝ) := by ring
      _ ≤ B.updateConstant*((j:ℝ)+1) := by gcongr <;> linarith
      _ ≤ _ * logCapacity m ^ B.updateLogExponent :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL)
      _ ≤ _ * η⁻¹ ^ B.updateAccuracyExponent :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ hη)
