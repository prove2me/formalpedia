-- Prove2me | solution 1 for OneBitRenyi.corollary_4_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:21:54.745172+00:00
-- url     : https://prove2.me/submissions/060e6c5b-afd9-4f44-8c47-51df80e5959c

import Mathlib
import Definitions.hex_ef.hex_7b.Def_OneBitRenyi_Renyi
import Definitions.hex_fd.hex_e1.Def_OneBitRenyi_Channel
import Definitions.hex_26.hex_d3.Def_OneBitRenyi_Model
import Definitions.hex_48.hex_ec.Def_OneBitRenyi_Quotient
import Theorems.hex_b6.hex_29.Thm_OneBitRenyi_proposition_4_3
import Theorems.hex_d9.hex_ba.Thm_OneBitRenyi_lemma_4_4
import Theorems.hex_7d.hex_c1.Thm_OneBitRenyi_lemma_3_1

open Matrix
open scoped ENNReal ComplexOrder

open OneBitRenyi

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace C45

section diag

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma opNorm_nonneg' (M : Matrix n n ℂ) : 0 ≤ opNorm M := norm_nonneg _

lemma quad_le (M : Matrix n n ℂ) (u : n → ℂ) (hu : star u ⬝ᵥ u = 1) :
    ‖star u ⬝ᵥ (M *ᵥ u)‖ ≤ opNorm M := by
  set v : EuclideanSpace ℂ n := WithLp.toLp 2 u
  have hv : ‖v‖ = 1 := by
    have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    have h2 : (v.ofLp ⬝ᵥ star v.ofLp) = 1 := by
      rw [dotProduct_comm]; exact hu
    rw [h2] at h
    have h3 : ((‖v‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
      push_cast; exact h.symm
    have h4 : ‖v‖ ^ 2 = 1 := by exact_mod_cast h3
    have := norm_nonneg v
    nlinarith
  have e : star u ⬝ᵥ (M *ᵥ u) = inner ℂ v (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M v) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanCLM_toLp, dotProduct_comm]
  rw [e]
  calc ‖inner ℂ v (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M v)‖
      ≤ ‖v‖ * ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M v‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = opNorm M := by rw [hv]; unfold opNorm; ring

lemma opNorm_diag_le (d : n → ℝ) (L : ℝ) (hL0 : 0 ≤ L) (hL : ∀ i, |d i| ≤ L) :
    opNorm (Matrix.diagonal fun i => (d i : ℂ)) ≤ L := by
  unfold opNorm
  refine ContinuousLinearMap.opNorm_le_bound _ hL0 (fun x => ?_)
  have h1 : ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
      (Matrix.diagonal fun i => (d i : ℂ)) x‖ ^ 2 ≤ (L * ‖x‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _)),
      Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _)), Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal, norm_mul]
    have : ‖((d i : ℝ) : ℂ)‖ = |d i| := by simp
    rw [this, mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact pow_le_pow_left₀ (abs_nonneg _) (hL i) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hL0 (norm_nonneg _)) two_ne_zero).mp h1

lemma diag_quad (d : n → ℝ) (i : n) : d i ≤ opNorm (Matrix.diagonal fun i => (d i : ℂ)) := by
  have hu : star (Pi.single i (1 : ℂ)) ⬝ᵥ (Pi.single i (1 : ℂ)) = 1 := by
    simp [dotProduct, Pi.single_apply]
  have h := quad_le (Matrix.diagonal fun i => (d i : ℂ)) (Pi.single i 1) hu
  have e : star (Pi.single i (1 : ℂ)) ⬝ᵥ ((Matrix.diagonal fun i => (d i : ℂ)) *ᵥ Pi.single i 1) =
      (d i : ℂ) := by
    simp [dotProduct, Matrix.mulVec_diagonal, Pi.single_apply]
  rw [e, Complex.norm_real, Real.norm_eq_abs] at h
  exact le_trans (le_abs_self _) h

lemma spec_diag (q : n → ℝ) :
    spec (Matrix.diagonal fun i => (q i : ℂ)) = Finset.univ.val.map q := by
  unfold spec
  rw [Matrix.charpoly_diagonal]
  have : (∏ i, (Polynomial.X - Polynomial.C ((q i : ℂ)))) =
      ((Finset.univ.val.map (fun i => (q i : ℂ))).map (fun a => Polynomial.X - Polynomial.C a)).prod := by
    rw [Multiset.map_map]
    rfl
  rw [this, Polynomial.roots_multiset_prod_X_sub_C, Multiset.map_map]
  congr 1

lemma rank_diag (q : n → ℝ) :
    ((Matrix.diagonal fun i => (q i : ℂ)).rank : ℝ) =
      ((Finset.univ.val.map q).countP (fun x => x ≠ 0) : ℝ) := by
  rw [Matrix.rank_diagonal, Multiset.countP_map, Fintype.card_subtype]
  congr 2
  rw [← Finset.filter_val, Finset.card_val]
  congr 1
  ext i
  simp

lemma diag_density (q : n → ℝ) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1) :
    IsDensity (Matrix.diagonal fun i => (q i : ℂ)) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.posSemidef_diagonal_iff]
    intro i
    exact Complex.zero_le_real.mpr (hq0 i)
  · rw [Matrix.trace_diagonal, ← Complex.ofReal_sum, hq1]
    simp

end diag

section congr

variable {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

lemma opNorm_diag_congr (q : ι → ℝ) (q' : ι' → ℝ) (hq : ∀ i, 0 ≤ q i)
    (h : Finset.univ.val.map q = Finset.univ.val.map q') :
    opNorm (Matrix.diagonal fun i => (q i : ℂ)) ≤ opNorm (Matrix.diagonal fun i => (q' i : ℂ)) := by
  apply opNorm_diag_le _ _ (opNorm_nonneg' _)
  intro i
  rw [abs_of_nonneg (hq i)]
  have hmem : q i ∈ Finset.univ.val.map q' := by
    rw [← h]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
  rw [Multiset.mem_map] at hmem
  obtain ⟨j, -, hj⟩ := hmem
  rw [← hj]
  exact diag_quad q' j

lemma renyiProb_congr (q : ι → ℝ) (q' : ι' → ℝ) (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, 0 ≤ q' i)
    (h : Finset.univ.val.map q = Finset.univ.val.map q') (p : ℝ≥0∞) :
    renyiProb p q = renyiProb p q' := by
  unfold renyiProb renyi
  split_ifs with h0 h1 htop
  · rw [rank_diag, rank_diag, h]
  · rw [spec_diag, spec_diag, h]
  · rw [le_antisymm (opNorm_diag_congr q q' hq h) (opNorm_diag_congr q' q hq' h.symm)]
  · rw [spec_diag, spec_diag, h]

end congr

section grp

variable (r d : ℕ)

lemma S_inv : ∀ s ∈ S r d, s⁻¹ ∈ S r d := by
  intro s hs
  unfold S at hs ⊢
  rw [Finset.mem_image] at hs ⊢
  obtain ⟨b, -, rfl⟩ := hs
  refine ⟨(b.1, b.2.1, !b.2.2), Finset.mem_univ _, ?_⟩
  unfold branch
  rcases b with ⟨j, i, e⟩
  cases e <;> simp

lemma card_T_le : (Tset (S r d)).card ≤ (S r d).card ^ 2 := by
  unfold Tset
  calc ((S r d ×ˢ S r d).image mu).card ≤ (S r d ×ˢ S r d).card := Finset.card_image_le
    _ = (S r d).card ^ 2 := by rw [Finset.card_product, sq]

lemma card_S (hr : 2 ≤ r) (hd : 2 ≤ d) : ((S r d).card : ℝ) = 2 * r * d := by
  obtain ⟨hf1, hfc, -⟩ := OneBitRenyi.lemma_4_4 r d hr hd
  rw [← hfc, hf1, Finset.card_image_of_injective]
  intro a b h
  simpa using h

lemma S_ne (hr : 2 ≤ r) (hd : 2 ≤ d) : (S r d).Nonempty := by
  have h := card_S r d hr hd
  apply Finset.card_pos.mp
  have : (0 : ℝ) < (S r d).card := by
    rw [h]
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    positivity
  exact_mod_cast this

lemma qrK_val : Finset.univ.val.map (qrK r d) =
    ({1 / (2 * r * d : ℝ)} : Multiset ℝ) +
      Multiset.replicate (2 * r * (r - 1) * d ^ 2) (2 / (2 * r * d : ℝ) ^ 2) +
      Multiset.replicate (2 * r * d * (2 * d - 1)) (1 / (2 * r * d : ℝ) ^ 2) := by
  rw [Fin.univ_val_map]
  have : List.ofFn (qrK r d) = qrKList r d := by
    unfold qrK
    exact List.ofFn_get _
  rw [this]
  unfold qrKList
  rw [← Multiset.coe_add, ← Multiset.coe_add, ← Multiset.coe_replicate, ← Multiset.coe_replicate]
  rfl

lemma qv_val (hr : 2 ≤ r) (hd : 2 ≤ d) : Finset.univ.val.map (qv (S r d)) = Finset.univ.val.map (qrK r d) := by
  obtain ⟨hf1, hfc, hsame, hsamec, hsamec2, hmixed, hmixedc, hmixedc2, hT, hd1, hd2, hd3, hTc, hTM⟩ :=
    OneBitRenyi.lemma_4_4 r d hr hd
  set A := (Finset.univ.biUnion fun j => (Sfac r d j ×ˢ Sfac r d j).filter fun p => p.1 ≠ p.2).image mu
    with hA
  set B := ((Finset.univ.filter fun jl : Fin r × Fin r => jl.1 ≠ jl.2).biUnion
        fun jl => Sfac r d jl.1 ×ˢ Sfac r d jl.2).image mu with hB
  have hK := card_S r d hr hd
  set F : G r d → ℝ := fun g => (nfib (S r d) g : ℝ) / ((S r d).card : ℝ) ^ 2 with hF
  have e1 : Finset.univ.val.map (qv (S r d)) = (Tset (S r d)).val.map F := by
    rw [Finset.univ_eq_attach]
    conv_rhs => rw [← Finset.attach_map_val (s := Tset (S r d))]
    rw [Finset.map_val, Multiset.map_map]
    rfl
  have hdisj : Disjoint ({1} ∪ A) B := Finset.disjoint_union_left.mpr ⟨hd2, hd3⟩
  have e2 : (Tset (S r d)).val = ({1} : Finset (G r d)).val + A.val + B.val := by
    rw [hT, ← Finset.disjUnion_eq_union _ _ hd1, ← Finset.disjUnion_eq_union _ _ ?_]
    · rfl
    · rw [Finset.disjUnion_eq_union]; exact hdisj
  have hF1 : F 1 = 1 / (2 * r * d : ℝ) := by
    simp only [hF]
    have : (nfib (S r d) 1 : ℝ) = 2 * r * d := hfc
    rw [this, hK]
    have : (2 * r * d : ℝ) ≠ 0 := by
      have : (2 : ℝ) ≤ r := by exact_mod_cast hr
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      positivity
    field_simp
  have hFA : ∀ g ∈ A.val, F g = 1 / (2 * r * d : ℝ) ^ 2 := by
    intro g hg
    rw [Finset.mem_val, hA, Finset.mem_image] at hg
    obtain ⟨p, hp, rfl⟩ := hg
    rw [Finset.mem_biUnion] at hp
    obtain ⟨j, -, hp⟩ := hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    have h := hsame j p.1 hp.1.1 p.2 hp.1.2 hp.2
    simp only [hF, nfib]
    rw [Prod.mk.eta] at h
    rw [h, Finset.card_singleton, hK]
    push_cast
    ring
  have hFB : ∀ g ∈ B.val, F g = 2 / (2 * r * d : ℝ) ^ 2 := by
    intro g hg
    rw [Finset.mem_val, hB, Finset.mem_image] at hg
    obtain ⟨p, hp, rfl⟩ := hg
    rw [Finset.mem_biUnion] at hp
    obtain ⟨jl, hjl, hp⟩ := hp
    rw [Finset.mem_filter] at hjl
    rw [Finset.mem_product] at hp
    obtain ⟨h, hne⟩ := hmixed jl.1 jl.2 hjl.2 p.1 hp.1 p.2 hp.2
    simp only [hF, nfib]
    rw [Prod.mk.eta] at h hne
    rw [h, Finset.card_pair hne, hK]
    push_cast
    ring
  have hAc : A.card = 2 * r * d * (2 * d - 1) := by
    have h1 : (A.card : ℝ) = ((2 * r * d * (2 * d - 1) : ℕ) : ℝ) := by
      rw [hsamec]
      push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * d)]
      ring
    exact_mod_cast h1
  have hBc : B.card = 2 * r * (r - 1) * d ^ 2 := by
    have h1 : (B.card : ℝ) = ((2 * r * (r - 1) * d ^ 2 : ℕ) : ℝ) := by
      rw [hmixedc]
      push_cast [Nat.cast_sub (by omega : 1 ≤ r)]
      ring
    exact_mod_cast h1
  rw [e1, e2, Multiset.map_add, Multiset.map_add, Finset.singleton_val, Multiset.map_singleton, hF1,
    Multiset.map_congr rfl hFA, Multiset.map_congr rfl hFB, Multiset.map_const', Multiset.map_const',
    Finset.card_val, Finset.card_val, hAc, hBc, qrK_val]
  abel

end grp

section expl

variable (r d : ℕ) (hr : 2 ≤ r) (hd : 2 ≤ d)

lemma r_ne (r : ℕ) (hr : 2 ≤ r) : (r : ℝ) ≠ 0 := by
  have : (2 : ℝ) ≤ r := by exact_mod_cast hr
  linarith

lemma K_pos (hr : 2 ≤ r) (hd : 2 ≤ d) : (8 : ℝ) ≤ 2 * r * d := by
  have h1 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  nlinarith

lemma qrK_mem (hr : 2 ≤ r) (hd : 2 ≤ d) (i : Fin (qrKList r d).length) :
    qrK r d i = 1 / (2 * r * d : ℝ) ∨ qrK r d i = 2 / (2 * r * d : ℝ) ^ 2 ∨
      qrK r d i = 1 / (2 * r * d : ℝ) ^ 2 := by
  have hm : qrK r d i ∈ qrKList r d := List.get_mem _ _
  unfold qrKList at hm
  simp only [List.mem_append, List.mem_singleton, List.mem_replicate] at hm
  rcases hm with (h | ⟨-, h⟩) | ⟨-, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

lemma qrK_pos (hr : 2 ≤ r) (hd : 2 ≤ d) (i : Fin (qrKList r d).length) : 0 < qrK r d i := by
  have hK := K_pos r d hr hd
  rcases qrK_mem r d hr hd i with h | h | h <;> rw [h] <;> positivity

lemma qrK_le (hr : 2 ≤ r) (hd : 2 ≤ d) (i : Fin (qrKList r d).length) :
    qrK r d i ≤ 1 / (2 * r * d : ℝ) := by
  have hK := K_pos r d hr hd
  set K : ℝ := 2 * r * d
  rcases qrK_mem r d hr hd i with h | h | h <;> rw [h]
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

lemma qrK_sum (hr : 2 ≤ r) (hd : 2 ≤ d) : ∑ i, qrK r d i = 1 := by
  have e : ∑ i, qrK r d i = (Finset.univ.val.map (qrK r d)).sum := rfl
  rw [e, qrK_val, Multiset.sum_add, Multiset.sum_add, Multiset.sum_singleton, Multiset.sum_replicate,
    Multiset.sum_replicate, nsmul_eq_mul, nsmul_eq_mul]
  have hK := K_pos r d hr hd
  push_cast [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_sub (by omega : 1 ≤ 2 * d)]
  have hr' : (r : ℝ) ≠ 0 := r_ne r hr
  have hd' : (d : ℝ) ≠ 0 := r_ne d hd
  field_simp
  ring

lemma qrK_card (hr : 2 ≤ r) (hd : 2 ≤ d) :
    ((Finset.univ.val.map (qrK r d)).countP (fun x => x ≠ 0) : ℝ) = Mrk r (2 * r * d) := by
  rw [Multiset.countP_eq_card.mpr]
  · rw [qrK_val, Multiset.card_add, Multiset.card_add, Multiset.card_singleton,
      Multiset.card_replicate, Multiset.card_replicate]
    unfold Mrk
    push_cast [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_sub (by omega : 1 ≤ 2 * d)]
    have hr' : (r : ℝ) ≠ 0 := r_ne r hr
    field_simp
    ring
  · intro a ha
    rw [Multiset.mem_map] at ha
    obtain ⟨i, -, rfl⟩ := ha
    exact (qrK_pos r d hr hd i).ne'

lemma qrK_density (hr : 2 ≤ r) (hd : 2 ≤ d) : IsDensity (Matrix.diagonal fun i => (qrK r d i : ℂ)) :=
  diag_density _ (fun i => (qrK_pos r d hr hd i).le) (qrK_sum r d hr hd)

lemma qrK_rank (hr : 2 ≤ r) (hd : 2 ≤ d) :
    ((Matrix.diagonal fun i => (qrK r d i : ℂ)).rank : ℝ) = Mrk r (2 * r * d) := by
  rw [rank_diag, qrK_card r d hr hd]

lemma renyi0 (hr : 2 ≤ r) (hd : 2 ≤ d) : renyiProb 0 (qrK r d) = Real.log (Mrk r (2 * r * d)) := by
  unfold renyiProb renyi
  rw [if_pos rfl, qrK_rank r d hr hd]

lemma renyi1 (hr : 2 ≤ r) (hd : 2 ≤ d) :
    renyiProb 1 (qrK r d) = 2 * Real.log (2 * r * d) - Real.log (2 * r * d) / (2 * r * d) -
      (r - 1) / r * Real.log 2 := by
  unfold renyiProb renyi
  rw [if_neg one_ne_zero, if_pos rfl, spec_diag, qrK_val, Multiset.map_add, Multiset.map_add,
    Multiset.map_singleton, Multiset.map_replicate, Multiset.map_replicate, Multiset.sum_add,
    Multiset.sum_add, Multiset.sum_singleton, Multiset.sum_replicate, Multiset.sum_replicate,
    nsmul_eq_mul, nsmul_eq_mul]
  have hK := K_pos r d hr hd
  set K : ℝ := 2 * r * d with hKdef
  have hK0 : 0 < K := by linarith
  simp only [Real.negMulLog]
  have l1 : Real.log (1 / K) = - Real.log K := by rw [one_div, Real.log_inv]
  have l2 : Real.log (2 / K ^ 2) = Real.log 2 - 2 * Real.log K := by
    rw [Real.log_div (by norm_num) (by positivity), Real.log_pow]
    push_cast; ring
  have l3 : Real.log (1 / K ^ 2) = - (2 * Real.log K) := by
    rw [one_div, Real.log_inv, Real.log_pow]
    push_cast; ring
  rw [l1, l2, l3]
  push_cast [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_sub (by omega : 1 ≤ 2 * d)]
  have hr' : (r : ℝ) ≠ 0 := r_ne r hr
  have hd' : (d : ℝ) ≠ 0 := r_ne d hd
  rw [hKdef]
  field_simp
  ring

lemma renyiTop (hr : 2 ≤ r) (hd : 2 ≤ d) : renyiProb ⊤ (qrK r d) = Real.log (2 * r * d) := by
  unfold renyiProb renyi
  rw [if_neg ENNReal.top_ne_zero, if_neg ENNReal.top_ne_one, if_pos rfl]
  have hK := K_pos r d hr hd
  have hlen : 0 < (qrKList r d).length := by unfold qrKList; simp
  have h0 : qrK r d ⟨0, hlen⟩ = 1 / (2 * r * d : ℝ) := by
    unfold qrK qrKList
    simp
  have hop : opNorm (Matrix.diagonal fun i => (qrK r d i : ℂ)) = 1 / (2 * r * d : ℝ) := by
    apply le_antisymm
    · apply opNorm_diag_le _ _ (by positivity)
      intro i
      rw [abs_of_pos (qrK_pos r d hr hd i)]
      exact qrK_le r d hr hd i
    · rw [← h0]
      exact diag_quad _ _
  rw [hop, one_div, Real.log_inv, neg_neg]

end expl

end C45

open C45 in
/-- **Corollary 4.5** (exact quotient and Bell entropy bounds), arXiv:2609.18747v1, p. 15. With
`q_{r,K} = (1/K, (2/K²)^{×(r−1)K²/(2r)}, (1/K²)^{×(K²/r−K)})` (43), for every real orthogonal
representation `π` of `G_{r,d}`: `rank Z_{Φ_π} = rank R_π ≤ M_{r,K}`,
`dim ker U* = ((r−1)/(2r))K² + K − 1` (44), and `H_p(Z_{Φ_π}) ≤ H_p(q_{r,K}) ≤ log M_{r,K}` for
every `p ∈ [0, ∞]` (45). Moreover `H_0(q_{r,K}) = log M_{r,K}`,
`H_1(q_{r,K}) = 2 log K − (log K)/K − ((r−1)/r) log 2`, `H_∞(q_{r,K}) = log K` (46). -/
theorem solution (r d : ℕ) (hr : 2 ≤ r) (hd : 2 ≤ d) :
    let K : ℝ := 2 * r * d
    (∀ m : ℕ, 0 < m → ∀ π : G r d →* Matrix.orthogonalGroup (Fin m) ℝ,
      let W : G r d → Matrix (Fin m) (Fin m) ℝ := fun g => (π g).1
      let Z := Zmat (chanRep (S r d) W)
      Z.rank = (Rmat (S r d) W).rank ∧
      ((Rmat (S r d) W).rank : ℝ) ≤ Mrk r K ∧
      (Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (Umat (S r d))ᴴ)) : ℝ) =
        (r - 1) / (2 * r) * K ^ 2 + K - 1 ∧
      ∀ p : ℝ≥0∞, renyi p Z ≤ renyiProb p (qrK r d) ∧ renyiProb p (qrK r d) ≤ Real.log (Mrk r K)) ∧
    renyiProb 0 (qrK r d) = Real.log (Mrk r K) ∧
    renyiProb 1 (qrK r d) = 2 * Real.log K - Real.log K / K - (r - 1) / r * Real.log 2 ∧
    renyiProb ⊤ (qrK r d) = Real.log K := by
  intro K
  have hS := S_ne r d hr hd
  have hinv := S_inv r d
  have hKS := card_S r d hr hd
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hTM⟩ := OneBitRenyi.lemma_4_4 r d hr hd
  refine ⟨fun m hm π => ?_, renyi0 r d hr hd, renyi1 r d hr hd, renyiTop r d hr hd⟩
  intro W Z
  obtain ⟨-, -, -, hrank, hrankT, -, hfin, -, hren, -⟩ :=
    OneBitRenyi.proposition_4_3 (S r d) hS hinv hm π
  refine ⟨hrank, ?_, ?_, fun p => ⟨?_, ?_⟩⟩
  · calc ((Rmat (S r d) W).rank : ℝ) ≤ ((Tset (S r d)).card : ℝ) := by exact_mod_cast hrankT
      _ = Mrk r K := hTM
  · rw [hfin]
    push_cast [Nat.cast_sub (card_T_le r d)]
    rw [hKS, hTM]
    unfold Mrk
    have hr' : (r : ℝ) ≠ 0 := r_ne r hr
    field_simp
    ring
  · refine (hren p).trans (le_of_eq (renyiProb_congr _ _ ?_ ?_ (qv_val r d hr hd) p))
    · intro g
      unfold qv
      positivity
    · intro i
      exact (qrK_pos r d hr hd i).le
  · have h := (OneBitRenyi.lemma_3_1 _ (qrK_density r d hr hd)).2.1 p
    rw [qrK_rank r d hr hd] at h
    exact h
