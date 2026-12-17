-- Prove2me | solution 1 for TargetingNoTransfers.proposition_8
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:45:02.391354+00:00
-- url     : https://prove2.me/submissions/994abd86-f546-4328-a143-f63704b4e0fa
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_74.hex_5a.Thm_TargetingNoTransfers_lemma_2
import Theorems.hex_79.hex_1f.Thm_TargetingNoTransfers_proposition_7
import Theorems.hex_a0.hex_aa.Thm_TargetingNoTransfers_utility_reduction16
import Theorems.hex_21.hex_61.Thm_TargetingNoTransfers_rent_duality

open TargetingNoTransfers MeasureTheory Set
private lemma compact_simplex (N : ℕ) : IsCompact (simplex N) := by
  have he : simplex N = mk '' stdSimplex ℝ (Fin N) := by
    ext θ
    exact ⟨fun h => ⟨θ.ofLp,h,rfl⟩,fun ⟨_,h,e⟩ => e ▸ h⟩
  exact he ▸ (isCompact_stdSimplex ℝ (Fin N)).image (PiLp.continuous_toLp 2 _)

private lemma simplex_conv {N} : Convex ℝ (simplex N) := by
  intro x hx y hy a b ha hb hab
  constructor
  · intro i; exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp [PiLp.add_apply,PiLp.smul_apply,Finset.sum_add_distrib,← Finset.mul_sum,hx.2,hy.2,hab]

private lemma best {N} (q θ : Pt N) (i : Fin N) : θ i*q i ≤ Upure q θ :=
  le_ciSup (Finite.bddAbove_range fun j => θ j*q j) i

private lemma realize {N} [Nonempty (Fin N)] (q θ : Pt N) :
    ∃ i, Upure q θ = θ i*q i := by
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun k => θ k*q k) Finset.univ_nonempty
  exact ⟨i,le_antisymm (ciSup_le fun j => hi j (Finset.mem_univ _)) (best q θ i)⟩

private lemma cont_pure {N} [Nonempty (Fin N)] (q : Pt N) : Continuous (Upure q) := by
  change Continuous (fun θ : Pt N => ⨆ i, θ i*q i)
  simp_rw [← Finset.sup'_univ_eq_ciSup]
  exact Continuous.finset_sup'_apply _ fun i _ => (PiLp.continuous_apply 2 _ i).mul continuous_const

private lemma positive_pure {N} {q θ : Pt N} (hq : ∀ i, 0 < q i) (ht : θ ∈ simplex N) :
    0 < Upure q θ := by
  have h : ∃ i, 0 < θ i := by
    by_contra! hn
    have hz (i) := le_antisymm (hn i) (ht.1 i)
    have := ht.2; simp [hz] at this
  obtain ⟨i,hi⟩ := h
  exact (mul_pos hi (hq i)).trans_le (best q θ i)

private lemma pure_K {N} [Nonempty (Fin N)] {q : Pt N} (hq : ∀ i, 0 < q i) : InK (Upure q) := by
  refine ⟨(cont_pure q).continuousOn, fun _ ht => (positive_pure hq ht).le, simplex_conv, ?_⟩
  intro θ _ τ _ a b ha hb _
  obtain ⟨i,hi⟩ := realize q (a • θ+b • τ)
  rw [hi]
  change (a*θ i+b*τ i)*q i ≤ a*Upure q θ+b*Upure q τ
  linarith only [mul_le_mul_of_nonneg_left (best q θ i) ha,mul_le_mul_of_nonneg_left (best q τ i) hb]

private lemma mem_region {N} [Nonempty (Fin N)] {q θ : Pt N} (hq : ∀ i, 0 < q i) (i : Fin N) :
    θ ∈ region q i ↔ θ ∈ simplex N ∧ Upure q θ = θ i*q i := by
  let m := ∑ j, 1/q j
  have hm : 0 < m := Finset.sum_pos (fun j _ => one_div_pos.mpr (hq j)) Finset.univ_nonempty
  have hratio (k) : theta0 q k / theta0 q i = q i/q k := by
    change (1/q k/m)/(1/q i/m)=_; field_simp [hm.ne',(hq k).ne',(hq i).ne']
  constructor
  · rintro ⟨ht,hi,_,hc⟩
    refine ⟨ht,le_antisymm (ciSup_le fun k => ?_) (best q θ i)⟩
    rcases eq_or_ne k i with rfl|hk
    · rfl
    have h := hc k hk
    rw [hratio] at h
    linarith only [(div_le_div_iff₀ hi (hq k)).mp h]
  · rintro ⟨ht,he⟩
    have hi : 0 < θ i := pos_of_mul_pos_left (he ▸ positive_pure hq ht) (hq i).le
    refine ⟨ht,hi,div_pos (one_div_pos.mpr (hq i)) hm,?_⟩
    intro k _
    rw [hratio,div_le_div_iff₀ hi (hq k)]
    linarith only [(best q θ k).trans_eq he]

private lemma compact_region {N} [Nonempty (Fin N)] {q : Pt N} (hq : ∀ i, 0 < q i) (i : Fin N) :
    IsCompact (region q i) := by
  have he : region q i = simplex N ∩ {θ | Upure q θ = θ i*q i} := Set.ext fun _ => mem_region hq i
  rw [he]; exact (compact_simplex N).inter_right (isClosed_eq (cont_pure _) (by fun_prop))

private lemma compact_R {N} (i : Fin N) : IsCompact (Rset i) := by
  let D (k : Fin N) := {p : Pt N × Pt N | p.2 k * p.1 i ≤ p.1 k * p.2 i}
  have he : Rset i = (simplex N ×ˢ simplex N) ∩ ⋂ k : {k : Fin N // k ≠ i}, D k := by
    ext p; simp [Rset,D,and_assoc]
  rw [he]
  exact ((compact_simplex N).prod (compact_simplex N)).inter_right
    (isClosed_iInter (fun k => isClosed_le (by fun_prop) (by fun_prop)))

private lemma cont_B {N} {U : Pt N → ℝ} (hU : InK U) (i : Fin N) : ContinuousOn (Bop i U) (Rset i) := by
  exact (ContinuousOn.mul (by fun_prop) (hU.1.comp continuous_snd.continuousOn fun _ hp => hp.2.1)).sub
    (ContinuousOn.mul (by fun_prop) (hU.1.comp continuous_fst.continuousOn fun _ hp => hp.1))

private lemma pair_le {N} {i : Fin N} {p : Pt N × Pt N} (hp : p ∈ Rset i) (k : Fin N) :
    p.2 k*p.1 i ≤ p.1 k*p.2 i := by
  rcases eq_or_ne k i with rfl|hn
  · rw [mul_comm]
  exact hp.2.2 k hn

private lemma pure_B {N} [Nonempty (Fin N)] {q : Pt N} (hq : ∀ i, 0 < q i) (i : Fin N)
    {p : Pt N × Pt N} (hp : p ∈ Rset i) : Bop i (Upure q) p ≤ 0 := by
  obtain ⟨j,hj⟩ := realize q p.2
  unfold Bop; rw [hj]
  linarith only [mul_le_mul_of_nonneg_right (pair_le hp j) (hq j).le,
    mul_le_mul_of_nonneg_left (best q p.1 j) (hp.2.1.1 i)]

theorem solution {N : ℕ} (P : Primitives N) (hP : P.Standing) (q : Pt N) (x : Pt N → Pt N)
    (hx : IsPureOptionMech P.G P.s q x) :
    IsOptimal1 P.G P.lam P.s x ↔
      ∃ γ : Fin N → Measure (Pt N × Pt N), IsDualCertificate P q γ := by
  letI : NeZero N := ⟨by have := hP.1; omega⟩
  have hu : InUcal (Upure q) := by
    refine ⟨pure_K hx.1,?_⟩
    intro i θ hθ τ hτ hr
    have hrel : (τ,θ) ∈ Rset i := ⟨hτ,hθ,fun k hk => (div_le_div_iff₀ hr.1 hr.2.1).1 (hr.2.2 k hk)⟩
    apply (div_le_div_iff₀ hr.1 hr.2.1).2
    have h := pure_B hx.1 i hrel
    unfold Bop at h; dsimp at h; linarith
  obtain ⟨hid,_,_,hz⟩ := lemma_2 P hP q x hx
  rw [utility_reduction16 P hP q x hx,proposition_7 P hP q x hx,← rent_duality P hP q x hx]
  have hev := hid _ hu
  rw [hz,zero_add] at hev
  constructor
  · intro hs U hU
    have hh := hs.2 U hU
    rw [hev,hid _ hU] at hh; linarith
  · intro h; refine ⟨hu,fun U hU => ?_⟩
    rw [hev,hid _ hU]; linarith only [h U hU]
