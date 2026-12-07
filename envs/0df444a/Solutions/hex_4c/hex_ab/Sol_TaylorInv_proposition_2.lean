-- Prove2me | solution 1 for TaylorInv.proposition_2
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-07T05:47:12.148494+00:00
-- url     : https://prove2.me/submissions/a9ab5ba1-971b-420c-9646-eeece73eb3ea

import Mathlib
import Definitions.hex_d1.hex_42.Def_TaylorInv_Policies
open scoped BigOperators

namespace WaterFill

variable {V : Type*} [Fintype V]

noncomputable def clipped (c r : V → ℝ) (lam : ℝ) (v : V) : ℝ :=
  max 0 (c v - lam*r v)

noncomputable def loss (c r z : V → ℝ) : ℝ :=
  ∑ v, (z v - c v)^2 / (2*r v)

theorem one_term (c r lam z : ℝ) (hr : 0 < r) (hz : 0 ≤ z) :
    let x := max 0 (c-lam*r)
    (z-c)^2/(2*r) - (x-c)^2/(2*r) ≥ (z-x)^2/(2*r) - lam*(z-x) := by
  let x := max 0 (c-lam*r)
  change (z-x)^2/(2*r) - lam*(z-x) ≤ (z-c)^2/(2*r) - (x-c)^2/(2*r)
  have E : (z-c)^2/(2*r) - (x-c)^2/(2*r) =
      (z-x)^2/(2*r) + ((x-c)/r)*(z-x) := by
    field_simp [hr.ne'] <;> ring
  rw [E]
  by_cases h : 0 ≤ c-lam*r
  · have hx : x=c-lam*r := max_eq_right h
    have H : (x-c)/r = -lam := by rw [hx]; field_simp [hr.ne'] <;> ring
    rw [H]
    ring_nf
    exact le_rfl
  · have hx : x=0 := max_eq_left (le_of_not_ge h)
    have H : -lam≤(x-c)/r := by
      apply (le_div_iff₀ hr).mpr
      rw [hx]
      linarith only [lt_of_not_ge h]
    have hn : 0 ≤ z-x := by simpa [hx] using hz
    have K := mul_le_mul_of_nonneg_right H hn
    linarith only [K]

theorem loss_gap (c r : V → ℝ) (hr : ∀ v, 0 < r v) (lam cap : ℝ) (hlam : 0 ≤ lam)
    (hbind : lam=0 ∨ (∑ v,clipped c r lam v)=cap)
    (z : V → ℝ) (hz : ∀ v, 0 ≤ z v) (hcap : (∑ v,z v)≤cap) :
    (∑ v, (z v-clipped c r lam v)^2/(2*r v)) ≤
      loss c r z - loss c r (clipped c r lam) := by
  let x := clipped c r lam
  change (∑ v, (z v-x v)^2/(2*r v)) ≤ loss c r z - loss c r x
  have E : 0 ≤ -(lam*((∑ v,z v) - ∑ v,x v)) := by
    rcases hbind with H | H
    · simp [H]
    · change ∑ v,x v=cap at H
      rw [H]
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hlam (sub_nonpos.mpr hcap))
  calc
    _ ≤ (∑ v, (z v-x v)^2/(2*r v)) - lam*((∑ v,z v)-(∑ v,x v)) := by linarith
    _ = ∑ v, ((z v-x v)^2/(2*r v) - lam*(z v-x v)) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    _ ≤ ∑ v, ((z v-c v)^2/(2*r v) - (x v-c v)^2/(2*r v)) :=
      Finset.sum_le_sum (fun v _ => one_term (c v) (r v) lam (z v) (hr v) (hz v))
    _ = _ := by simp only [loss,Finset.sum_sub_distrib]

theorem clipped_minimizes_uniquely (c r : V → ℝ) (hr : ∀ v, 0 < r v)
    (lam cap : ℝ) (hlam : 0 ≤ lam) (hbind : lam=0 ∨ (∑ v,clipped c r lam v)=cap)
    (z : V → ℝ) (hz : ∀ v, 0 ≤ z v) (hcap : (∑ v,z v)≤cap) :
    loss c r (clipped c r lam) ≤ loss c r z ∧
      (loss c r z ≤ loss c r (clipped c r lam) → z=clipped c r lam) := by
  let x := clipped c r lam
  change loss c r x ≤ loss c r z ∧ (loss c r z ≤ loss c r x → z=x)
  have E := loss_gap c r hr lam cap hlam hbind z hz hcap
  have hnon (v : V) : 0 ≤ (z v-x v)^2/(2*r v) := div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (hr v).le)
  have H := Finset.sum_nonneg (fun v _ => hnon v) |>.trans E
  refine ⟨sub_nonneg.mp H,?_⟩
  intro hc
  funext v
  have S : (z v-x v)^2/(2*r v) ≤ ∑ i,(z i-x i)^2/(2*r i) :=
    Finset.single_le_sum (f := fun i : V => (z i-x i)^2/(2*r i))
      (fun i _ => hnon i) (Finset.mem_univ _)
  have H0 : (z v-x v)^2/(2*r v) ≤ 0 := (S.trans E).trans (sub_nonpos.mpr hc)
  have Hsq : (z v-x v)^2 = 0 := by
    apply le_antisymm _ (sq_nonneg _)
    have Hn := (div_le_iff₀ (mul_pos (by norm_num) (hr v))).mp H0
    simpa using Hn
  exact sub_eq_zero.mp (by simpa [pow_two] using Hsq)

theorem exists_clipping_multiplier (c r : V → ℝ) (hc : ∀ i, 0 ≤ c i) (hr : ∀ i, 0 < r i)
    (cap : ℝ) (hcap : 0 ≤ cap) :
    ∃ lam : ℝ, 0 ≤ lam ∧ (∑ v,clipped c r lam v)≤cap ∧
      (lam=0 ∨ (∑ v,clipped c r lam v)=cap) := by
  let F (lam : ℝ) := ∑ v,clipped c r lam v
  have hF0 : F 0 = ∑ v,c v := by
    simp [F,clipped,hc,max_eq_right]
  by_cases h : F 0 ≤ cap
  · exact ⟨0,le_rfl,h,Or.inl rfl⟩
  let L : ℝ := ∑ v,c v/r v
  have hL : 0 ≤ L := Finset.sum_nonneg (fun v _ => div_nonneg (hc v) (hr v).le)
  have hFL : F L = 0 := by
    apply Finset.sum_eq_zero
    intro v hv
    have K : c v/r v ≤ L := Finset.single_le_sum (f := fun i : V => c i/r i)
      (fun i _ => div_nonneg (hc i) (hr i).le) (Finset.mem_univ _)
    exact max_eq_left (sub_nonpos.mpr ((div_le_iff₀ (hr v)).mp K))
  have C : Continuous F := by
    apply continuous_finset_sum
    intro i hi
    exact continuous_const.max (continuous_const.sub (continuous_id.mul continuous_const))
  have hc' : cap ∈ Set.Icc (F L) (F 0) := ⟨by simpa only [hFL] using hcap,le_of_lt (lt_of_not_ge h)⟩
  obtain ⟨lam,hlam,hv⟩ := intermediate_value_Icc' hL C.continuousOn hc'
  exact ⟨lam,hlam.1,hv.le,Or.inr hv⟩

#print axioms clipped_minimizes_uniquely
#print axioms exists_clipping_multiplier
end WaterFill


open scoped BigOperators
namespace TaylorInv

variable {J P : ℕ} {Ω : Type*} (M : Model J P Ω) (ω : Ω)
variable (hb : ∀ j, 0 < M.b j+M.h' j)
variable (hd : ∀ j, 0 < M.densAtBase j ω)

include hb hd in
theorem allocation_r_pos (j : Fin J) : 0 < M.r j ω := by
  unfold Model.r
  exact one_div_pos.mpr (mul_pos (hb j) (hd j))

include hb hd in
theorem allocation_loss_diff (x y : Fin J → ℝ) :
    M.taylorObj x ω-M.taylorObj y ω =
      WaterFill.loss (fun j => M.sEch j ω) (fun j => M.r j ω) x -
        WaterFill.loss (fun j => M.sEch j ω) (fun j => M.r j ω) y := by
  unfold Model.taylorObj WaterFill.loss
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  let k := (M.b j+M.h' j)*M.densAtBase j ω
  let s := M.baseStock j ω
  let a := M.h₀
  have hk : k ≠ 0 := (mul_pos (hb j) (hd j)).ne'
  change (-a*(x j-s)+k/2*(x j-s)^2) - (-a*(y j-s)+k/2*(y j-s)^2) =
    (x j-(s+a*(1/k)))^2/(2*(1/k)) - (y j-(s+a*(1/k)))^2/(2*(1/k))
  field_simp [hk] <;> ring

def IsTaylorMin (cap : ℝ) (x : Fin J → ℝ) : Prop :=
  x ∈ feasible cap ∧ ∀ z ∈ feasible cap, M.taylorObj x ω ≤ M.taylorObj z ω

include hb hd in
theorem allocation_certificate (lam cap : ℝ) (hlam : 0 ≤ lam)
    (hc : (∑ j,WaterFill.clipped (fun i => M.sEch i ω) (fun i => M.r i ω) lam j)≤cap)
    (hbind : lam=0 ∨ (∑ j,WaterFill.clipped (fun i => M.sEch i ω) (fun i => M.r i ω) lam j)=cap) :
    let x := WaterFill.clipped (fun j => M.sEch j ω) (fun j => M.r j ω) lam
    IsTaylorMin M ω cap x ∧ (∀ y, IsTaylorMin M ω cap y → y=x) := by
  let c := fun j => M.sEch j ω
  let r := fun j => M.r j ω
  let x := WaterFill.clipped c r lam
  change IsTaylorMin M ω cap x ∧ (∀ y, IsTaylorMin M ω cap y → y=x)
  have hfeas : x ∈ feasible cap := by
    refine ⟨fun i => le_max_left _ _,hc⟩
  have hr : ∀ j, 0<r j := allocation_r_pos M ω hb hd
  have key (z : Fin J → ℝ) (hz : z ∈ feasible cap) :=
    WaterFill.clipped_minimizes_uniquely c r hr lam cap hlam hbind z hz.1 hz.2
  have hmin : IsTaylorMin M ω cap x := by
    refine ⟨hfeas,?_⟩
    intro z hz
    have H := (key z hz).1
    have E := allocation_loss_diff M ω hb hd z x
    change WaterFill.loss c r x ≤ WaterFill.loss c r z at H
    change M.taylorObj z ω - M.taylorObj x ω = WaterFill.loss c r z - WaterFill.loss c r x at E
    linarith only [H,E]
  refine ⟨hmin,?_⟩
  intro y hy
  apply (key y hy.1).2
  have H := hy.2 x hfeas
  have E := allocation_loss_diff M ω hb hd y x
  change WaterFill.loss c r y ≤ WaterFill.loss c r x
  change M.taylorObj y ω - M.taylorObj x ω = WaterFill.loss c r y - WaterFill.loss c r x at E
  linarith only [H,E]

include hb hd in
theorem allocation_by_multiplier (lam cap : ℝ) (hlam : 0 ≤ lam)
    (hc : (∑ j,WaterFill.clipped (fun i => M.sEch i ω) (fun i => M.r i ω) lam j)≤cap)
    (hbind : lam=0 ∨ (∑ j,WaterFill.clipped (fun i => M.sEch i ω) (fun i => M.r i ω) lam j)=cap) :
    M.taAlloc cap ω = fun j => max 0 (M.sEch j ω - lam*M.r j ω) := by
  let x := WaterFill.clipped (fun j => M.sEch j ω) (fun j => M.r j ω) lam
  obtain ⟨H,U⟩ := allocation_certificate M ω hb hd lam cap hlam hc hbind
  have hex : ∃ y, IsTaylorMin M ω cap y := ⟨x,H⟩
  change M.taAlloc cap ω = x
  apply U _
  exact Classical.epsilon_spec hex

include hb hd in
theorem allocation_exists_unique (hc : ∀ j, 0 ≤ M.sEch j ω) (cap : ℝ) (hcap : 0 ≤ cap) :
    ∃! z : Fin J → ℝ, z ∈ feasible cap ∧ ∀ z' ∈ feasible cap, M.taylorObj z ω ≤ M.taylorObj z' ω := by
  obtain ⟨lam,hlam,hbnd,hs⟩ := WaterFill.exists_clipping_multiplier
    (fun j => M.sEch j ω) (fun j => M.r j ω) hc (allocation_r_pos M ω hb hd) cap hcap
  obtain ⟨H,U⟩ := allocation_certificate M ω hb hd lam cap hlam hbnd hs
  exact ⟨_,H,U⟩

#print axioms allocation_by_multiplier
#print axioms allocation_exists_unique
end TaylorInv

namespace TaylorInv

theorem allocation_sEch_nonneg {J P : ℕ} {Ω : Type*} (M : Model J P Ω) (ω : Ω)
    (hh₀ : 0 ≤ M.h₀) (hb : ∀ j, 0 < M.b j + M.h' j)
    (hd : ∀ j, 0 < M.densAtBase j ω) (hbase : ∀ j, 0 ≤ M.baseStock j ω) :
    ∀ j, 0 ≤ M.sEch j ω := by
  intro j
  unfold Model.sEch
  exact add_nonneg (hbase j) (mul_nonneg hh₀ (allocation_r_pos M ω hb hd j).le)

#print axioms allocation_sEch_nonneg
end TaylorInv


namespace TaylorInv

theorem prop2_allocation_branches {J P : ℕ} {Ω : Type*} (M : Model J P Ω)
    (hh₀ : 0 ≤ M.h₀) (hb : ∀ j, 0 < M.b j + M.h' j)
    (ω : Ω) (hd : ∀ j, 0 < M.densAtBase j ω)
    (hs : ∀ j, 0 ≤ M.baseStock j ω)
    (hm : Monotone (fun j => M.m j ω)) (z₀ : ℝ)
    (bridge : ∀ mu : ℝ, 0 ≤ mu →
      (∑ j, max 0 (M.sEch j ω - mu * M.r j ω)) ≤ z₀ →
      (mu = 0 ∨ (∑ j, max 0 (M.sEch j ω - mu * M.r j ω)) = z₀) →
      M.taAlloc z₀ ω = fun j => max 0 (M.sEch j ω - mu * M.r j ω)) :
    let aT : Fin J → ℝ := fun k =>
      ∑ i ∈ Finset.univ.filter (fun i => k ≤ i), (M.sEch i ω - M.m k ω * M.r i ω)
    (∀ hJ : 0 < J, aT ⟨0, hJ⟩ < z₀ →
        M.taAlloc z₀ ω = fun j =>
          if z₀ < ∑ i, M.sEch i ω then
            M.sEch j ω - M.r j ω / (∑ i, M.r i ω) * (∑ i, M.sEch i ω - z₀)
          else M.sEch j ω) ∧
      (∀ k : ℕ, ∀ hk1 : 1 ≤ k, ∀ hkJ : k < J,
        aT ⟨k, hkJ⟩ < z₀ → z₀ ≤ aT ⟨k - 1, by omega⟩ →
        M.taAlloc z₀ ω = fun j =>
          if j.val < k then 0
          else M.sEch j ω - M.r j ω / (∑ i ∈ Finset.univ.filter (fun i : Fin J => k ≤ i.val), M.r i ω)
            * (∑ i ∈ Finset.univ.filter (fun i : Fin J => k ≤ i.val), M.sEch i ω - z₀)) := by
  classical
  let c := fun j : Fin J => M.sEch j ω
  let r := fun j : Fin J => M.r j ω
  let m := fun j : Fin J => M.m j ω
  have hr (j : Fin J) : 0 < r j := by
    exact one_div_pos.mpr (mul_pos (hb j) (hd j))
  have hc (j : Fin J) : 0 ≤ c j := by
    exact add_nonneg (hs j) (mul_nonneg hh₀ (hr j).le)
  have hcr (j : Fin J) : c j = m j * r j := by
    change c j = (c j / r j) * r j
    field_simp [(hr j).ne']
  have hmn (j : Fin J) : 0 ≤ m j := div_nonneg (hc j) (hr j).le
  change (∀ hJ : 0 < J,
    (∑ i ∈ Finset.univ.filter (fun i : Fin J => (⟨0, hJ⟩ : Fin J) ≤ i),
      (c i - m ⟨0, hJ⟩ * r i)) < z₀ → _ ) ∧ _
  constructor
  · intro hJ ht
    let R := ∑ i, r i
    let C := ∑ i, c i
    have hR : 0 < R := Finset.sum_pos (fun i _ => hr i) ⟨⟨0,hJ⟩, Finset.mem_univ _⟩
    have hfilter : Finset.univ.filter (fun i : Fin J => (⟨0,hJ⟩ : Fin J) ≤ i) = Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Nat.zero_le _
    rw [hfilter, Finset.sum_sub_distrib, ← Finset.mul_sum] at ht
    change C - m ⟨0,hJ⟩ * R < z₀ at ht
    by_cases hbind : z₀ < C
    · let lam := (C-z₀)/R
      have hlam : 0 ≤ lam := div_nonneg (sub_nonneg.mpr hbind.le) hR.le
      have hlam0 : lam < m ⟨0,hJ⟩ := (div_lt_iff₀ hR).mpr (by linarith)
      have hclip (j : Fin J) : max 0 (c j-lam*r j) = c j-lam*r j := by
        apply max_eq_right
        have h := hlam0.le.trans (hm (show (⟨0,hJ⟩ : Fin J) ≤ j from Nat.zero_le _))
        rw [hcr j]
        exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right h (hr j).le)
      have hsum : (∑ j, max 0 (c j-lam*r j)) = z₀ := by
        simp only [hclip, Finset.sum_sub_distrib, ← Finset.mul_sum]
        change C - lam*R = z₀
        dsimp [lam]
        field_simp [hR.ne']
        <;> ring
      rw [bridge lam hlam hsum.le (Or.inr hsum)]
      funext j
      change max 0 (c j-lam*r j) = if z₀ < C then c j - r j / R * (C-z₀) else c j
      rw [hclip, if_pos hbind]
      dsimp [lam]
      ring
    · have hclip (j : Fin J) : max 0 (c j-0*r j) = c j := by simp [hc j]
      have hsum : (∑ j, max 0 (c j-0*r j)) ≤ z₀ := by simpa only [hclip] using le_of_not_gt hbind
      rw [bridge 0 le_rfl hsum (Or.inl rfl)]
      funext j
      change max 0 (c j-0*r j) = if z₀ < C then _ else c j
      rw [hclip, if_neg hbind]
  · intro k hk1 hkJ ht hu
    let K : Fin J := ⟨k,hkJ⟩
    let L : Fin J := ⟨k-1,by omega⟩
    let S := Finset.univ.filter (fun i : Fin J => k ≤ i.val)
    let R := ∑ i ∈ S, r i
    let C := ∑ i ∈ S, c i
    have hK : K ∈ S := by simp [S,K]
    have hL : L ∉ S := by
      simp [S,L]
      omega
    have hR : 0 < R := Finset.sum_pos (fun i _ => hr i) ⟨K,hK⟩
    change (∑ i ∈ S, (c i-m K*r i)) < z₀ at ht
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at ht
    change C-m K*R < z₀ at ht
    have hfilter : Finset.univ.filter (fun i : Fin J => L ≤ i) = insert L S := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, S]
      change k-1 ≤ i.val ↔ i = L ∨ k ≤ i.val
      constructor
      · intro hi
        by_cases h : k ≤ i.val
        · exact Or.inr h
        · exact Or.inl (Fin.ext (by change i.val = k-1; omega))
      · rintro (rfl | hi)
        · exact le_rfl
        · omega
    change z₀ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin J => L ≤ i), (c i-m L*r i) at hu
    rw [hfilter, Finset.sum_insert hL, hcr L, sub_self, zero_add,
      Finset.sum_sub_distrib, ← Finset.mul_sum] at hu
    change z₀ ≤ C-m L*R at hu
    let lam := (C-z₀)/R
    have hlo : m L ≤ lam := (le_div_iff₀ hR).mpr (by linarith)
    have hhi : lam < m K := (div_lt_iff₀ hR).mpr (by linarith)
    have hlam : 0 ≤ lam := (hmn L).trans hlo
    have hclip (j : Fin J) : max 0 (c j-lam*r j) = if j ∈ S then c j-lam*r j else 0 := by
      by_cases hj : j ∈ S
      · rw [if_pos hj]
        have hj' : K ≤ j := by
          change k ≤ j.val
          simpa [S] using hj
        have h := hhi.le.trans (hm hj')
        apply max_eq_right
        rw [hcr j]
        exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right h (hr j).le)
      · rw [if_neg hj]
        have hj' : j ≤ L := by
          have hh : ¬ k ≤ j.val := by simpa [S] using hj
          change j.val ≤ k-1
          omega
        have h := (hm hj').trans hlo
        apply max_eq_left
        rw [hcr j]
        exact sub_nonpos.mpr (mul_le_mul_of_nonneg_right h (hr j).le)
    have hsum : (∑ j, max 0 (c j-lam*r j)) = z₀ := by
      simp only [hclip]
      rw [← Finset.sum_filter]
      have hfilter' : Finset.univ.filter (fun j : Fin J => j ∈ S) = S := by ext j; simp
      rw [hfilter', Finset.sum_sub_distrib, ← Finset.mul_sum]
      change C-lam*R = z₀
      dsimp [lam]
      field_simp [hR.ne']
      <;> ring
    rw [bridge lam hlam hsum.le (Or.inr hsum)]
    funext j
    change max 0 (c j-lam*r j) = if j.val < k then 0 else c j-r j/R*(C-z₀)
    rw [hclip]
    by_cases hj : j.val < k
    · have hj' : j ∉ S := by simp [S, not_le.mpr hj]
      rw [if_neg hj', if_pos hj]
    · have hj' : j ∈ S := by simp [S, le_of_not_gt hj]
      rw [if_pos hj', if_neg hj]
      dsimp [lam]
      ring

#print axioms prop2_allocation_branches
end TaylorInv

open MeasureTheory ProbabilityTheory TaylorInv

theorem solution {J P : ℕ} {Ω : Type*} (M : Model J P Ω)
    (hh₀ : 0 ≤ M.h₀) (hb : ∀ j, 0 < M.b j + M.h' j) :
    ∀ ω, (∀ j, 0 < M.densAtBase j ω) → (∀ j, 0 ≤ M.baseStock j ω) →
      Monotone (fun j => M.m j ω) → ∀ z₀ : ℝ, 0 < z₀ →
      let aT : Fin J → ℝ := fun k =>
        ∑ i ∈ Finset.univ.filter (fun i => k ≤ i), (M.sEch i ω - M.m k ω * M.r i ω)
      (∃! z : Fin J → ℝ, z ∈ feasible z₀ ∧ ∀ z' ∈ feasible z₀, M.taylorObj z ω ≤ M.taylorObj z' ω) ∧
      (∀ hJ : 0 < J, aT ⟨0, hJ⟩ < z₀ →
        M.taAlloc z₀ ω = fun j =>
          if z₀ < ∑ i, M.sEch i ω then
            M.sEch j ω - M.r j ω / (∑ i, M.r i ω) * (∑ i, M.sEch i ω - z₀)
          else M.sEch j ω) ∧
      (∀ k : ℕ, ∀ hk1 : 1 ≤ k, ∀ hkJ : k < J,
        aT ⟨k, hkJ⟩ < z₀ → z₀ ≤ aT ⟨k - 1, by omega⟩ →
        M.taAlloc z₀ ω = fun j =>
          if j.val < k then 0
          else M.sEch j ω - M.r j ω / (∑ i ∈ Finset.univ.filter (fun i : Fin J => k ≤ i.val), M.r i ω)
            * (∑ i ∈ Finset.univ.filter (fun i : Fin J => k ≤ i.val), M.sEch i ω - z₀)) := by
  intro ω hd hs hm z₀ hz
  have hc := allocation_sEch_nonneg M ω hh₀ hb hd hs
  have bridge (mu : ℝ) (hl : 0 ≤ mu)
      (hf : (∑ j, max 0 (M.sEch j ω - mu*M.r j ω)) ≤ z₀)
      (hbind : mu=0 ∨ (∑ j, max 0 (M.sEch j ω - mu*M.r j ω))=z₀) :
      M.taAlloc z₀ ω = fun j => max 0 (M.sEch j ω - mu*M.r j ω) :=
    allocation_by_multiplier M ω hb hd mu z₀ hl hf hbind
  exact ⟨allocation_exists_unique M ω hb hd hc z₀ hz.le,
    prop2_allocation_branches M hh₀ hb ω hd hs hm z₀ bridge⟩

#print axioms solution
