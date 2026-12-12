-- Prove2me | solution 1 for VSPSqrt.lemma_6_3
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T22:32:36.204264+00:00
-- url     : https://prove2.me/submissions/b120ca24-689c-4fdb-960e-822740730720

import Mathlib
import Definitions.hex_5e.hex_ee.Def_VSPSqrt_Tensor
import Theorems.hex_b9.hex_34.Thm_VSPSqrt_lemma_6_2

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace VSPSqrt.L63Aux
open VSPSqrt

variable {r : ℕ} {N : Fin r → ℕ}

/-- The admissible values for the partially evaluated partition norm. -/
def Yset (A : Tensor ℝ r N) (P : Finset (Finset (Fin r))) (S : Finset (Fin r))
    (G : (a : Fin r) → Vec (N a)) : Set ℝ :=
  {t : ℝ | ∃ y : (g : Finset (Fin r)) → ((a : g) → Fin (N a)) → ℝ,
    (∀ g ∈ P, ∑ i, ‖y g i‖ ^ 2 ≤ 1) ∧
      t = ‖∑ idx, A idx * (∏ g ∈ P, y g (fun a => idx a)) * ∏ a ∈ Sᶜ, G a (idx a)‖}

/-- `Y_P = ‖A(·_S, G_{S^c})‖_P`. -/
noncomputable def Yp (A : Tensor ℝ r N) (P : Finset (Finset (Fin r))) (S : Finset (Fin r))
    (G : (a : Fin r) → Vec (N a)) : ℝ :=
  sSup (Yset A P S G)

lemma abs_le_one_of_sum_sq {ι : Type} [Fintype ι] (f : ι → ℝ) (h : ∑ i, ‖f i‖ ^ 2 ≤ 1)
    (i : ι) : ‖f i‖ ≤ 1 := by
  have h1 : ‖f i‖ ^ 2 ≤ ∑ j, ‖f j‖ ^ 2 :=
    Finset.single_le_sum (f := fun j => ‖f j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  have h2 : ‖f i‖ ^ 2 ≤ 1 := h1.trans h
  nlinarith [norm_nonneg (f i)]

lemma Yset_nonempty (A : Tensor ℝ r N) (P S G) : (Yset A P S G).Nonempty :=
  ⟨_, fun _ _ => 0, fun g _ => by simp, rfl⟩

lemma Yset_nonneg (A : Tensor ℝ r N) (P S G) : ∀ t ∈ Yset A P S G, 0 ≤ t := by
  rintro t ⟨y, -, rfl⟩; exact norm_nonneg _

lemma Yset_bdd (A : Tensor ℝ r N) (P S G) : BddAbove (Yset A P S G) := by
  refine ⟨∑ idx, ‖A idx‖ * ∏ a ∈ Sᶜ, ‖G a‖, ?_⟩
  rintro t ⟨y, hy, rfl⟩
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun idx _ => ?_)
  rw [norm_mul, norm_mul, norm_prod, norm_prod]
  have h1 : ∏ g ∈ P, ‖y g (fun a => idx a)‖ ≤ 1 :=
    Finset.prod_le_one (fun _ _ => norm_nonneg _) fun g hg => abs_le_one_of_sum_sq _ (hy g hg) _
  have h2 : ∏ a ∈ Sᶜ, ‖G a (idx a)‖ ≤ ∏ a ∈ Sᶜ, ‖G a‖ :=
    Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun a _ => PiLp.norm_apply_le _ _
  have h3 : 0 ≤ ∏ a ∈ Sᶜ, ‖G a (idx a)‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  calc ‖A idx‖ * (∏ g ∈ P, ‖y g (fun a => idx a)‖) * ∏ a ∈ Sᶜ, ‖G a (idx a)‖
      ≤ ‖A idx‖ * 1 * ∏ a ∈ Sᶜ, ‖G a (idx a)‖ := by gcongr
    _ ≤ ‖A idx‖ * 1 * ∏ a ∈ Sᶜ, ‖G a‖ := by gcongr
    _ = _ := by ring

lemma Yp_nonneg (A : Tensor ℝ r N) (P S G) : 0 ≤ Yp A P S G :=
  Real.sSup_nonneg (Yset_nonneg A P S G)

lemma le_Yp (A : Tensor ℝ r N) (P S G) {t : ℝ} (ht : t ∈ Yset A P S G) : t ≤ Yp A P S G :=
  le_csSup (Yset_bdd A P S G) ht

/-! ### Continuity -/

/-- The compact set of admissible test tensors, zero outside `P`. -/
def Kset (N : Fin r → ℕ) (P : Finset (Finset (Fin r))) :
    Set ((g : Finset (Fin r)) → ((a : g) → Fin (N a)) → ℝ) :=
  (⋂ g ∈ P, {y | ∑ i, ‖y g i‖ ^ 2 ≤ 1}) ∩ ⋂ g ∈ (P : Set (Finset (Fin r)))ᶜ, {y | y g = 0}

lemma mem_Kset {N : Fin r → ℕ} {P : Finset (Finset (Fin r))} {y} :
    y ∈ Kset N P ↔ (∀ g ∈ P, ∑ i, ‖y g i‖ ^ 2 ≤ 1) ∧ ∀ g ∉ P, y g = 0 := by
  simp [Kset]

lemma Kset_compact (N : Fin r → ℕ) (P : Finset (Finset (Fin r))) : IsCompact (Kset N P) := by
  have hsub : Kset N P ⊆ Set.pi Set.univ (fun g => Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 1)) := by
    intro y hy' g _ i _
    obtain ⟨hy, hy0⟩ := mem_Kset.1 hy'
    by_cases hg : g ∈ P
    · have := abs_le_one_of_sum_sq _ (hy g hg) i
      rw [Real.norm_eq_abs] at this
      exact abs_le.1 this
    · rw [hy0 g hg]; simp
  refine IsCompact.of_isClosed_subset (isCompact_univ_pi fun g => isCompact_univ_pi
    fun _ => isCompact_Icc) ?_ hsub
  refine IsClosed.inter ?_ ?_
  · refine isClosed_biInter fun g _ => isClosed_le ?_ continuous_const
    fun_prop
  · refine isClosed_biInter fun g _ => isClosed_eq ?_ continuous_const
    fun_prop

lemma Yp_eq_sSup_image (A : Tensor ℝ r N) (P S G) :
    Yp A P S G = sSup ((fun y : (g : Finset (Fin r)) → ((a : g) → Fin (N a)) → ℝ =>
      ‖∑ idx, A idx * (∏ g ∈ P, y g (fun a => idx a)) * ∏ a ∈ Sᶜ, G a (idx a)‖) '' Kset N P) := by
  unfold Yp; congr 1
  ext t; constructor
  · rintro ⟨y, hy, rfl⟩
    classical
    refine ⟨fun g => if g ∈ P then y g else 0, mem_Kset.2 ⟨fun g hg => by simpa [hg] using hy g hg,
      fun g hg => by simp [hg]⟩, ?_⟩
    simp only
    congr 1; refine Finset.sum_congr rfl fun idx _ => ?_
    congr 2; exact Finset.prod_congr rfl fun g hg => by simp only [hg, if_true]
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, (mem_Kset.1 hy).1, rfl⟩

lemma continuous_Yp (A : Tensor ℝ r N) (P S) : Continuous (Yp A P S) := by
  have h := (Kset_compact N P).continuous_sSup (f := fun (G : (a : Fin r) → Vec (N a)) y =>
      ‖∑ idx, A idx * (∏ g ∈ P, y g (fun a => idx a)) * ∏ a ∈ Sᶜ, G a (idx a)‖) ?_
  · convert h using 1; funext G; exact Yp_eq_sSup_image A P S G
  · fun_prop


/-! ### Flattening the blocks of `P` into slots, with slot `0` carrying `c` -/

section Flatten

variable (P : Finset (Finset (Fin r))) (c : Fin r)

/-- Enumeration of the blocks of `P`. -/
noncomputable def eP : Fin P.card ≃ P := P.equivFin.symm

/-- Slot `0` is `{c}`, slot `j+1` is the `j`-th block of `P`. -/
noncomputable def blk : Fin (P.card + 1) → Finset (Fin r) :=
  Fin.cons {c} (fun j => ((eP P j : P) : Finset (Fin r)))

/-- Dimensions of the flattened slots. -/
noncomputable def Nf (N : Fin r → ℕ) : Fin (P.card + 1) → ℕ :=
  Fin.cons (N c) (fun j => Fintype.card ((a : ((eP P j : P) : Finset (Fin r))) → Fin (N a)))

/-- Encoding of a block index as a flattened index. -/
noncomputable def Ψ : (k : Fin (P.card + 1)) → ((a : blk P c k) → Fin (N a)) → Fin (Nf P c N k) :=
  Fin.cases (fun z => z ⟨c, Finset.mem_singleton_self c⟩) (fun _ => Fintype.equivFin _)

/-- The flattened index of a full index. -/
noncomputable def phi (idx : (a : Fin r) → Fin (N a)) : (k : Fin (P.card + 1)) → Fin (Nf P c N k) :=
  fun k => Ψ P c k (fun a => idx a)

/-- The Gaussian weight of the slots outside `S ∪ {c}`. -/
def wD (S : Finset (Fin r)) (G : (a : Fin r) → Vec (N a)) (idx : (a : Fin r) → Fin (N a)) : ℝ :=
  ∏ a ∈ (insert c S)ᶜ, G a (idx a)

/-- The flattened tensor `D = A(·_c, ·_{blocks}, G_{rest})`. -/
noncomputable def Dt (A : Tensor ℝ r N) (S : Finset (Fin r)) (G : (a : Fin r) → Vec (N a)) :
    Tensor ℝ (P.card + 1) (Nf P c N) :=
  fun j => ∑ idx with phi P c idx = j, A idx * wD c S G idx

lemma sum_Dt_mul (A : Tensor ℝ r N) (S : Finset (Fin r)) (G : (a : Fin r) → Vec (N a))
    (F : ((k : Fin (P.card + 1)) → Fin (Nf P c N k)) → ℝ) :
    ∑ j, Dt P c A S G j * F j = ∑ idx, A idx * wD c S G idx * F (phi P c idx) := by
  unfold Dt
  simp_rw [Finset.sum_mul]
  rw [← Finset.sum_fiberwise Finset.univ (phi P c)
    (fun idx => A idx * wD c S G idx * F (phi P c idx))]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun idx hidx => ?_
  rw [(Finset.mem_filter.1 hidx).2]

lemma Ψ_injective (k : Fin (P.card + 1)) : Function.Injective (Ψ P c k (N := N)) := by
  induction k using Fin.cases with
  | zero =>
    intro z1 z2 h
    change z1 ⟨c, Finset.mem_singleton_self c⟩ = z2 ⟨c, Finset.mem_singleton_self c⟩ at h
    funext ⟨a, ha⟩
    have : a = c := Finset.mem_singleton.1 ha
    subst this; exact h
  | succ j => exact (Fintype.equivFin _).injective

lemma phi_zero (idx : (a : Fin r) → Fin (N a)) : phi P c idx 0 = idx c := rfl

lemma phi_succ (idx : (a : Fin r) → Fin (N a)) (j : Fin P.card) :
    phi P c idx j.succ = Fintype.equivFin _ (fun a : ((eP P j : P) : Finset (Fin r)) => idx a) :=
  rfl

variable {P c}

lemma blk_nonempty (hne : ∀ g ∈ P, g.Nonempty) (k : Fin (P.card + 1)) : (blk P c k).Nonempty := by
  induction k using Fin.cases with
  | zero => exact ⟨c, Finset.mem_singleton_self c⟩
  | succ j => exact hne _ (eP P j).2

lemma blk_disjoint (hdisj : (P : Set (Finset (Fin r))).PairwiseDisjoint id)
    (hcP : ∀ g ∈ P, c ∉ g) {k1 k2 : Fin (P.card + 1)} (h : k1 ≠ k2) :
    Disjoint (blk P c k1) (blk P c k2) := by
  induction k1 using Fin.cases with
  | zero =>
    induction k2 using Fin.cases with
    | zero => exact absurd rfl h
    | succ j => exact Finset.disjoint_singleton_left.2 (hcP _ (eP P j).2)
  | succ j1 =>
    induction k2 using Fin.cases with
    | zero => exact Finset.disjoint_singleton_right.2 (hcP _ (eP P j1).2)
    | succ j2 =>
      have hj : j1 ≠ j2 := fun e => h (by rw [e])
      have hne : ((eP P j1 : P) : Finset (Fin r)) ≠ (eP P j2 : P) := by
        intro e; exact hj ((eP P).injective (Subtype.ext e))
      exact hdisj (eP P j1).2 (eP P j2).2 hne

/-- Union of the flattened slots of a block. -/
noncomputable def U (P : Finset (Finset (Fin r))) (c : Fin r) (g : Finset (Fin (P.card + 1))) : Finset (Fin r) :=
  g.biUnion (blk P c)

lemma U_injective (hne : ∀ g ∈ P, g.Nonempty)
    (hdisj : (P : Set (Finset (Fin r))).PairwiseDisjoint id) (hcP : ∀ g ∈ P, c ∉ g) :
    Function.Injective (U P c) := by
  have key : ∀ g1 g2, U P c g1 = U P c g2 → g1 ⊆ g2 := by
    intro g1 g2 h k hk
    obtain ⟨a, ha⟩ := blk_nonempty (c := c) hne k
    have : a ∈ U P c g1 := Finset.mem_biUnion.2 ⟨k, hk, ha⟩
    rw [h] at this
    obtain ⟨k', hk', ha'⟩ := Finset.mem_biUnion.1 this
    by_cases hkk : k = k'
    · exact hkk ▸ hk'
    · exact absurd ha' (Finset.disjoint_left.1 (blk_disjoint hdisj hcP hkk) ha)
  intro g1 g2 h
  exact Finset.Subset.antisymm (key _ _ h) (key _ _ h.symm)

end Flatten

/-! ### The two comparisons with the flattened tensor -/

lemma partialSet_bdd (A : Tensor ℝ r N) (T : Finset (Fin r)) (G : (a : Fin r) → Vec (N a)) :
    BddAbove {t : ℝ | ∃ x : (a : Fin r) → Vec (N a), (∀ a ∈ T, ‖x a‖ ≤ 1) ∧
      t = |evalT A (fun a => if a ∈ T then x a else G a)|} := by
  refine ⟨∑ idx, ‖A idx‖ * ∏ a, (1 + ‖G a‖), ?_⟩
  rintro t ⟨x, hx, rfl⟩
  unfold evalT
  rw [← Real.norm_eq_abs]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun idx _ => ?_)
  rw [norm_mul, norm_prod]
  gcongr with a
  refine (PiLp.norm_apply_le _ _).trans ?_
  dsimp only
  split_ifs with ha
  · linarith [hx a ha, norm_nonneg (G a)]
  · linarith

lemma partialSup_nonneg (A : Tensor ℝ r N) (T : Finset (Fin r)) (G : (a : Fin r) → Vec (N a)) :
    0 ≤ partialSup A T G :=
  Real.sSup_nonneg fun _ ⟨_, _, ht⟩ => ht ▸ abs_nonneg _

/-- Slot `0` of a flattened Gaussian vector, seen in `ℝ^{N_c}`. -/
noncomputable def slot0 {P : Finset (Finset (Fin r))} {c : Fin r}
    (G'' : (k : Fin (P.card + 1)) → Vec (Nf P c N k)) : Vec (N c) := G'' 0

lemma slot0_apply {P : Finset (Finset (Fin r))} {c : Fin r}
    (G'' : (k : Fin (P.card + 1)) → Vec (Nf P c N k)) (idx : (a : Fin r) → Fin (N a)) :
    (G'' 0) (phi P c idx 0) = (slot0 G'') (idx c) := rfl

lemma Yp_le_partialSup (A : Tensor ℝ r N) {P : Finset (Finset (Fin r))} {S : Finset (Fin r)}
    {c : Fin r} (hcS : c ∉ S) (G : (a : Fin r) → Vec (N a))
    (G'' : (k : Fin (P.card + 1)) → Vec (Nf P c N k)) :
    Yp A P S (Function.update G c (slot0 G'')) ≤
      partialSup (Dt P c A S G) (Finset.univ.erase 0) G'' := by
  unfold Yp partialSup
  refine csSup_le_csSup (partialSet_bdd _ _ _) (Yset_nonempty _ _ _ _) ?_
  rintro t ⟨y, hy, rfl⟩
  refine ⟨Fin.cons (0 : Vec (Nf P c N 0)) (fun j => (WithLp.toLp 2
    (fun m => y (eP P j) ((Fintype.equivFin _).symm m)) : Vec (Nf P c N j.succ))), ?_, ?_⟩
  · intro k hk
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (Finset.ne_of_mem_erase hk)
    rw [Fin.cons_succ, EuclideanSpace.norm_eq]
    have hs : ∑ m, ‖(WithLp.toLp 2 (fun m => y (eP P j) ((Fintype.equivFin _).symm m)) :
        Vec (Nf P c N j.succ)) m‖ ^ 2 ≤ 1 := by
      exact (Equiv.sum_comp (Fintype.equivFin _).symm
        (fun i => ‖y (eP P j : Finset (Fin r)) i‖ ^ 2)).le.trans (hy _ (eP P j).2)
    calc Real.sqrt _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hs
      _ = 1 := Real.sqrt_one
  · rw [Real.norm_eq_abs]
    congr 1
    unfold evalT
    rw [sum_Dt_mul]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [Fin.prod_univ_succ]
    have h0 : (0 : Fin (P.card + 1)) ∉ Finset.univ.erase 0 := by simp
    have hs : ∀ j : Fin P.card, j.succ ∈ (Finset.univ.erase (0 : Fin (P.card + 1))) := by
      intro j; simp [Fin.succ_ne_zero]
    simp only [h0, hs, if_false, if_true, Fin.cons_succ, phi_succ, PiLp.toLp_apply,
      Equiv.symm_apply_apply, slot0_apply]
    have h1 : ∏ j : Fin P.card, y (eP P j) (fun a => idx a) = ∏ g ∈ P, y g (fun a => idx a) := by
      rw [← Finset.prod_coe_sort P]
      exact Equiv.prod_comp (eP P) (fun g : P => y g (fun a => idx a))
    have h2 : ∏ a ∈ Sᶜ, (Function.update G c (slot0 G'') a) (idx a) =
        slot0 G'' (idx c) * wD c S G idx := by
      rw [← Finset.mul_prod_erase Sᶜ _ (Finset.mem_compl.2 hcS)]
      congr 1
      · simp
      · unfold wD
        have : Sᶜ.erase c = (insert c S)ᶜ := by ext a; simp
        rw [this]
        refine Finset.prod_congr rfl fun a ha => ?_
        have hac : a ≠ c := by intro e; subst e; simp at ha
        rw [Function.update_of_ne hac]
    rw [h1, h2]; ring

lemma partNorm_Dt_le (A : Tensor ℝ r N) {P : Finset (Finset (Fin r))} {S : Finset (Fin r)}
    {c : Fin r} (hne : ∀ g ∈ P, g.Nonempty)
    (hdisj : (P : Set (Finset (Fin r))).PairwiseDisjoint id) (hcP : ∀ g ∈ P, c ∉ g)
    (G : (a : Fin r) → Vec (N a)) (J : Finset (Finset (Fin (P.card + 1)))) :
    partNorm (Dt P c A S G) J ≤ Yp A (J.image (U P c)) (insert c S) G := by
  unfold partNorm Yp
  refine csSup_le_csSup (Yset_bdd _ _ _ _) ⟨_, fun _ _ => 0, fun g _ => by simp, rfl⟩ ?_
  rintro t ⟨y, hy, rfl⟩
  rw [sum_Dt_mul]
  rcases isEmpty_or_nonempty ((a : Fin r) → Fin (N a)) with hE | ⟨⟨z0⟩⟩
  · refine ⟨fun _ _ => 0, fun g _ => by simp, ?_⟩
    simp [Finset.univ_eq_empty]
  · classical
    let ext : (h : Finset (Fin r)) → ((a : h) → Fin (N a)) → (a : Fin r) → Fin (N a) :=
      fun h i' a => if ha : a ∈ h then i' ⟨a, ha⟩ else z0 a
    have hU := U_injective hne hdisj hcP
    have hval : ∀ g0 ∈ J, ∀ i', (∑ g ∈ J, if U P c g = U P c g0 then
        y g (fun k => phi P c (ext (U P c g0) i') k) else 0) =
        y g0 (fun k => phi P c (ext (U P c g0) i') k) := by
      intro g0 hg0 i'
      rw [Finset.sum_eq_single g0]
      · simp
      · intro g _ hg; rw [if_neg]; intro e; exact hg (hU e)
      · intro h; exact absurd hg0 h
    refine ⟨fun h i' => ∑ g ∈ J, if U P c g = h then
      y g (fun k => phi P c (ext h i') k) else 0, ?_, ?_⟩
    · intro h hh
      obtain ⟨g0, hg0, rfl⟩ := Finset.mem_image.1 hh
      simp only [hval g0 hg0]
      set ρ : ((a : U P c g0) → Fin (N a)) → ((k : g0) → Fin (Nf P c N k)) :=
        fun i' k => phi P c (ext (U P c g0) i') k with hρ
      have hρinj : Function.Injective ρ := by
        intro i1 i2 h
        funext ⟨a, ha⟩
        obtain ⟨k, hk, hak⟩ := Finset.mem_biUnion.1 ha
        have h1 := congrFun h ⟨k, hk⟩
        have h2 := Ψ_injective P c k h1
        have h3 := congrFun h2 ⟨a, hak⟩
        simpa only [ext, dif_pos ha] using h3
      calc ∑ i', ‖y g0 (ρ i')‖ ^ 2 = ∑ z ∈ Finset.univ.image ρ, ‖y g0 z‖ ^ 2 :=
            (Finset.sum_image (f := fun z => ‖y g0 z‖ ^ 2) (s := Finset.univ)
              (fun _ _ _ _ e => hρinj e)).symm
        _ ≤ ∑ z, ‖y g0 z‖ ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ _) (fun _ _ _ => by positivity)
        _ ≤ 1 := hy g0 hg0
    · congr 1
      refine Finset.sum_congr rfl fun idx _ => ?_
      rw [Finset.prod_image (fun g1 _ g2 _ e => hU e)]
      unfold wD
      rw [mul_right_comm]
      congr 2
      refine Finset.prod_congr rfl fun g hg => ?_
      beta_reduce
      refine Eq.trans ?_ (hval g hg (fun a => idx a)).symm
      congr 1
      funext k
      unfold phi
      congr 1
      funext b
      simp only [ext]
      rw [dif_pos]
      exact Finset.mem_biUnion.2 ⟨k, k.2, b.2⟩

/-! ### Partitions of a set of slots -/

/-- `P` is a partition of `S` into nonempty blocks. -/
def Valid (P : Finset (Finset (Fin r))) (S : Finset (Fin r)) : Prop :=
  (∀ g ∈ P, g.Nonempty) ∧ (P : Set (Finset (Fin r))).PairwiseDisjoint id ∧ P.biUnion id = S

lemma Valid.card_le {P : Finset (Finset (Fin r))} {S : Finset (Fin r)} (h : Valid P S) :
    P.card ≤ S.card := by
  rw [← h.2.2, Finset.card_biUnion h.2.1]
  calc P.card = ∑ _g ∈ P, 1 := by simp
    _ ≤ ∑ g ∈ P, (id g).card := Finset.sum_le_sum fun g hg => (h.1 g hg).card_pos

lemma Valid.not_mem {P : Finset (Finset (Fin r))} {S : Finset (Fin r)} (h : Valid P S)
    {c : Fin r} (hc : c ∉ S) : ∀ g ∈ P, c ∉ g := by
  intro g hg hcg
  apply hc
  rw [← h.2.2]
  exact Finset.mem_biUnion.2 ⟨g, hg, hcg⟩

lemma mem_slotBlocks {b : ℕ} {I : Finset (Fin (b + 1))} {g : Finset (Fin (b + 1))} :
    g ∈ slotBlocks I ↔ g = Finset.univ \ I ∨ ∃ i ∈ I, {i} = g := by
  simp [slotBlocks]

lemma slotBlocks_card {b : ℕ} {I : Finset (Fin (b + 1))} (_hI : (0 : Fin (b + 1)) ∉ I) :
    (slotBlocks I).card = I.card + 1 := by
  unfold slotBlocks
  rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ Finset.singleton_injective]
  intro hmem
  obtain ⟨i, hi, he⟩ := Finset.mem_image.1 hmem
  have : i ∈ Finset.univ \ I := by rw [← he]; exact Finset.mem_singleton_self i
  exact (Finset.mem_sdiff.1 this).2 hi

lemma slotBlocks_nonempty {b : ℕ} {I : Finset (Fin (b + 1))} (hI : (0 : Fin (b + 1)) ∉ I) :
    ∀ g ∈ slotBlocks I, g.Nonempty := by
  intro g hg
  rcases mem_slotBlocks.1 hg with rfl | ⟨i, -, rfl⟩
  · exact ⟨0, by simp [hI]⟩
  · exact Finset.singleton_nonempty i

lemma slotBlocks_disjoint {b : ℕ} (I : Finset (Fin (b + 1))) :
    ((slotBlocks I : Finset _) : Set (Finset (Fin (b + 1)))).PairwiseDisjoint id := by
  intro g1 hg1 g2 hg2 hne
  rcases mem_slotBlocks.1 hg1 with rfl | ⟨i, hi, rfl⟩ <;>
    rcases mem_slotBlocks.1 hg2 with rfl | ⟨j, hj, rfl⟩
  · exact absurd rfl hne
  · exact Finset.disjoint_singleton_right.2 (by simp [hj])
  · exact Finset.disjoint_singleton_left.2 (by simp [hi])
  · exact Finset.disjoint_singleton.2 (fun e => hne (by rw [e]))

lemma slotBlocks_cover {b : ℕ} (I : Finset (Fin (b + 1))) (k : Fin (b + 1)) :
    ∃ g ∈ slotBlocks I, k ∈ g := by
  by_cases hk : k ∈ I
  · exact ⟨{k}, mem_slotBlocks.2 (Or.inr ⟨k, hk, rfl⟩), Finset.mem_singleton_self k⟩
  · exact ⟨Finset.univ \ I, mem_slotBlocks.2 (Or.inl rfl), by simp [hk]⟩

/-- The partition `Q(P, I)` of `S ∪ {c}`. -/
noncomputable def Qb (P : Finset (Finset (Fin r))) (c : Fin r) (I : Finset (Fin (P.card + 1))) :
    Finset (Finset (Fin r)) :=
  (slotBlocks I).image (U P c)

lemma Qb_card {P : Finset (Finset (Fin r))} {S : Finset (Fin r)} (hP : Valid P S) {c : Fin r}
    (hc : c ∉ S) {I : Finset (Fin (P.card + 1))} (hI : (0 : Fin (P.card + 1)) ∉ I) :
    (Qb P c I).card = I.card + 1 := by
  unfold Qb
  rw [Finset.card_image_of_injective _ (U_injective hP.1 hP.2.1 (hP.not_mem hc)),
    slotBlocks_card hI]

lemma Qb_valid {P : Finset (Finset (Fin r))} {S : Finset (Fin r)} (hP : Valid P S) {c : Fin r}
    (hc : c ∉ S) {I : Finset (Fin (P.card + 1))} (hI : (0 : Fin (P.card + 1)) ∉ I) :
    Valid (Qb P c I) (insert c S) := by
  have hcP := hP.not_mem hc
  have hU := U_injective hP.1 hP.2.1 hcP
  refine ⟨?_, ?_, ?_⟩
  · intro h hh
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hh
    obtain ⟨k, hk⟩ := slotBlocks_nonempty hI g hg
    obtain ⟨a, ha⟩ := blk_nonempty (c := c) hP.1 k
    exact ⟨a, Finset.mem_biUnion.2 ⟨k, hk, ha⟩⟩
  · intro h1 hh1 h2 hh2 hne
    obtain ⟨g1, hg1, rfl⟩ := Finset.mem_image.1 hh1
    obtain ⟨g2, hg2, rfl⟩ := Finset.mem_image.1 hh2
    have hg : g1 ≠ g2 := fun e => hne (by rw [e])
    have hd : Disjoint g1 g2 := slotBlocks_disjoint I hg1 hg2 hg
    show Disjoint (U P c g1) (U P c g2)
    unfold U
    rw [Finset.disjoint_biUnion_left]
    intro k1 hk1
    rw [Finset.disjoint_biUnion_right]
    intro k2 hk2
    have : k1 ≠ k2 := by
      intro e; subst e; exact Finset.disjoint_left.1 hd hk1 hk2
    exact blk_disjoint hP.2.1 hcP this
  · ext a
    simp only [Qb, Finset.mem_biUnion, Finset.mem_image, id, Finset.mem_insert]
    constructor
    · rintro ⟨h, ⟨g, hg, rfl⟩, ha⟩
      obtain ⟨k, hk, hak⟩ := Finset.mem_biUnion.1 ha
      induction k using Fin.cases with
      | zero => exact Or.inl (Finset.mem_singleton.1 hak)
      | succ j =>
        right; rw [← hP.2.2]
        exact Finset.mem_biUnion.2 ⟨_, (eP P j).2, hak⟩
    · rintro (hac | haS)
      · rw [hac]
        obtain ⟨g, hg, hk⟩ := slotBlocks_cover I 0
        exact ⟨U P c g, ⟨g, hg, rfl⟩, Finset.mem_biUnion.2 ⟨0, hk, Finset.mem_singleton_self _⟩⟩
      · rw [← hP.2.2] at haS
        obtain ⟨g0, hg0, hag0⟩ := Finset.mem_biUnion.1 haS
        set j := (eP P).symm ⟨g0, hg0⟩ with hj
        have hej : ((eP P j : P) : Finset (Fin r)) = g0 := by simp [hj]
        obtain ⟨g, hg, hk⟩ := slotBlocks_cover I j.succ
        refine ⟨U P c g, ⟨g, hg, rfl⟩, Finset.mem_biUnion.2 ⟨j.succ, hk, ?_⟩⟩
        change a ∈ ((eP P j : P) : Finset (Fin r))
        rw [hej]; exact hag0

/-! ### Base case: all slots are test slots -/

/-- A valid partition of all slots as a `Finpartition`. -/
def toFinpartition {P : Finset (Finset (Fin r))} (h : Valid P Finset.univ) :
    Finpartition (Finset.univ : Finset (Fin r)) where
  parts := P
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.2 h.2.1
  sup_parts := by rw [Finset.sup_eq_biUnion]; exact h.2.2
  bot_notMem := fun h0 => (h.1 ⊥ h0).ne_empty rfl

lemma Yp_univ (A : Tensor ℝ r N) (P : Finset (Finset (Fin r))) (G : (a : Fin r) → Vec (N a)) :
    Yp A P Finset.univ G = partNorm A P := by
  unfold Yp Yset partNorm
  simp only [Finset.compl_univ, Finset.prod_empty, mul_one]

/-! ### Start: the singleton partition of `T` -/

lemma valid_singletons (T : Finset (Fin r)) : Valid (T.image fun a => {a}) T := by
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hg
    exact Finset.singleton_nonempty a
  · intro g1 hg1 g2 hg2 hne
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hg1
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hg2
    exact Finset.disjoint_singleton.2 (fun e => hne (by rw [e]))
  · ext a; simp

lemma partialSup_le_Yp (A : Tensor ℝ r N) (T : Finset (Fin r)) (G : (a : Fin r) → Vec (N a)) :
    partialSup A T G ≤ Yp A (T.image fun a => {a}) T G := by
  unfold partialSup
  refine csSup_le ⟨_, 0, fun a _ => by simp, rfl⟩ ?_
  rintro t ⟨x, hx, rfl⟩
  refine le_Yp A _ T G ⟨fun g i => ∏ b : g, x b (i b), ?_, ?_⟩
  · intro g hg
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hg
    have : ∑ i : (b : ({a} : Finset (Fin r))) → Fin (N b), ‖∏ b : ({a} : Finset (Fin r)), x b (i b)‖ ^ 2 =
        ∏ b : ({a} : Finset (Fin r)), ‖x b‖ ^ 2 := by
      simp_rw [EuclideanSpace.norm_sq_eq]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [norm_prod, Finset.prod_pow]
    rw [this]
    refine Finset.prod_le_one (fun _ _ => by positivity) fun b _ => ?_
    have hb : (b : Fin r) ∈ T := by
      have := b.2; rw [Finset.mem_singleton] at this; rw [this]; exact ha
    have := hx b hb
    nlinarith [norm_nonneg (x b)]
  · rw [← Real.norm_eq_abs]
    congr 1
    unfold evalT
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [Finset.prod_image (fun a _ b _ e => Finset.singleton_injective e)]
    rw [mul_assoc]
    congr 1
    rw [← Finset.prod_mul_prod_compl T]
    congr 1
    · refine Finset.prod_congr rfl fun a ha => ?_
      dsimp only
      rw [if_pos ha, Finset.prod_coe_sort ({a} : Finset (Fin r)) (fun b => x b (idx b)),
        Finset.prod_singleton]
    · refine Finset.prod_congr rfl fun a ha => ?_
      dsimp only
      rw [if_neg (Finset.mem_compl.1 ha)]

/-! ### The weight sum -/

lemma weight_sum (b : ℕ) (hb : 1 ≤ b) :
    ∑ I ∈ (Finset.univ.erase (0 : Fin (b + 1))).powerset, (b : ℝ) ^ ((I.card : ℝ) - b) ≤ 3 := by
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
  have hcard : (Finset.univ.erase (0 : Fin (b + 1))).card = b := by simp
  rw [Finset.sum_powerset_apply_card (fun j => (b : ℝ) ^ ((j : ℝ) - b)), hcard]
  have h1 : ∀ j ∈ Finset.range (b + 1), b.choose j • (b : ℝ) ^ ((j : ℝ) - b) =
      ((b : ℝ) ^ j * 1 ^ (b - j) * b.choose j) / (b : ℝ) ^ b := by
    intro j _
    rw [Real.rpow_sub hbpos, Real.rpow_natCast, Real.rpow_natCast, nsmul_eq_mul]
    ring
  rw [Finset.sum_congr rfl h1, ← Finset.sum_div, ← add_pow, ← div_pow]
  have h2 : ((b : ℝ) + 1) / b = 1 / b + 1 := by field_simp; ring
  rw [h2]
  calc (1 / (b : ℝ) + 1) ^ b ≤ (Real.exp (1 / b)) ^ b :=
        pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) b
    _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; congr 1; field_simp
    _ ≤ 3 := by linarith [Real.exp_one_lt_d9]

/-! ### Measure theory -/

instance isProbabilityMeasure_gaussVec (n : ℕ) : IsProbabilityMeasure (gaussVec n) := by
  unfold gaussVec; infer_instance

instance isProbabilityMeasure_slotLaw' {r' : ℕ} (N' : Fin r' → ℕ) :
    IsProbabilityMeasure (slotLaw N') := by
  unfold slotLaw; infer_instance

/-- Split off the Gaussian of slot `c`. -/
lemma lintegral_slot_split (c : Fin r) (f : ((a : Fin r) → Vec (N a)) → ℝ≥0∞)
    (hf : Measurable f) :
    ∫⁻ G, f G ∂(slotLaw N) =
      ∫⁻ G, (∫⁻ g, f (Function.update G c g) ∂(gaussVec (N c))) ∂(slotLaw N) := by
  unfold slotLaw
  set F : ((a : Fin r) → Vec (N a)) → ℝ≥0∞ :=
    fun G => ∫⁻ g, f (Function.update G c g) ∂(gaussVec (N c)) with hFdef
  have hF : Measurable F := by
    have := Measurable.lmarginal (fun a => gaussVec (N a)) (s := {c}) hf
    rwa [lmarginal_singleton] at this
  have x0 : (a : Fin r) → Vec (N a) := fun _ => 0
  rw [lintegral_eq_lmarginal_univ x0, lintegral_eq_lmarginal_univ x0,
    lmarginal_erase' f hf (Finset.mem_univ c), lmarginal_erase' F hF (Finset.mem_univ c)]
  congr 1
  funext x
  have : ∀ xc, F (Function.update x c xc) = F x := by
    intro xc
    simp only [hFdef, Function.update_idem]
  simp only [this, lintegral_const, measure_univ, mul_one]
  rfl

lemma measurable_Yp_pow (A : Tensor ℝ r N) (P S) (p : ℝ) :
    Measurable fun G => ENNReal.ofReal (Yp A P S G) ^ p :=
  (continuous_Yp A P S).measurable.ennreal_ofReal.pow_const p

lemma eLpNorm_Yp_eq (A : Tensor ℝ r N) (P S) {p : ℝ} (hp : 0 < p) :
    eLpNorm (Yp A P S) (ENNReal.ofReal p) (slotLaw N) =
      (∫⁻ G, ENNReal.ofReal (Yp A P S G) ^ p ∂(slotLaw N)) ^ (1 / p) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le]
  congr 2
  funext G
  rw [Real.enorm_eq_ofReal (Yp_nonneg A P S G)]

lemma eLpNorm_enn_eq {α : Type} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ≥0∞) {q : ℝ}
    (hq : 0 < q) : eLpNorm f (ENNReal.ofReal q) μ = (∫⁻ x, f x ^ q ∂μ) ^ (1 / q) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hq) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hq.le]
  simp only [enorm_eq_self]

/-- One Gaussian slot, conditionally on the others (Lemma 6.2 applied to the flattened tensor). -/
lemma inner_bound (A : Tensor ℝ r N) {P : Finset (Finset (Fin r))} {S : Finset (Fin r)}
    (hP : Valid P S) {c : Fin r} (hc : c ∉ S) (hb : 1 ≤ P.card) {p : ℝ} (hp : 2 ≤ p)
    (G : (a : Fin r) → Vec (N a)) :
    ENNReal.ofReal (p ^ P.card) *
        (∫⁻ g, ENNReal.ofReal (Yp A P S (Function.update G c g)) ^ p ∂(gaussVec (N c))) ^ (2 / p) ≤
      ENNReal.ofReal (((P.card : ℝ) ^ 2 + 1) *
        ∑ I ∈ (Finset.univ.erase (0 : Fin (P.card + 1))).powerset,
          (P.card : ℝ) ^ ((I.card : ℝ) - P.card) * p ^ (I.card + 1) *
            Yp A (Qb P c I) (insert c S) G ^ 2) := by
  have hp0 : 0 < p := by linarith
  have h62 := VSPSqrt.lemma_6_2 hb (Dt P c A S G) p hp
  set E := eLpNorm (partialSup (Dt P c A S G) (Finset.univ.erase 0)) (ENNReal.ofReal p)
    (slotLaw (Nf P c N)) with hE
  -- the conditional moment is at most `E^p`
  have hFm : Measurable fun g : Vec (N c) =>
      ENNReal.ofReal (Yp A P S (Function.update G c g)) ^ p :=
    ((continuous_Yp A P S).measurable.comp (measurable_update G)).ennreal_ofReal.pow_const p
  have h1 : ∫⁻ g, ENNReal.ofReal (Yp A P S (Function.update G c g)) ^ p ∂(gaussVec (N c)) ≤
      E ^ p := by
    have hmp := measurePreserving_eval (fun k => gaussVec (Nf P c N k)) 0
    have heq : ∫⁻ G'', ENNReal.ofReal (Yp A P S (Function.update G c (slot0 G''))) ^ p
        ∂(slotLaw (Nf P c N)) =
        ∫⁻ g, ENNReal.ofReal (Yp A P S (Function.update G c g)) ^ p ∂(gaussVec (N c)) :=
      hmp.lintegral_comp hFm
    rw [← heq, hE]
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
      ENNReal.rpow_one]
    refine lintegral_mono fun G'' => ?_
    rw [Real.enorm_eq_ofReal (partialSup_nonneg _ _ _)]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (Yp_le_partialSup A hc G G''))
      hp0.le
  have h1' : (∫⁻ g, ENNReal.ofReal (Yp A P S (Function.update G c g)) ^ p
      ∂(gaussVec (N c))) ^ (2 / p) ≤ E ^ 2 := by
    calc _ ≤ (E ^ p) ^ (2 / p) := ENNReal.rpow_le_rpow h1 (by positivity)
      _ = E ^ 2 := by
        rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hp0.ne']
        exact_mod_cast ENNReal.rpow_natCast E 2
  have h2 : ((P.card : ℝ) ^ 2 + 1) *
      ∑ I ∈ (Finset.univ.erase (0 : Fin (P.card + 1))).powerset,
        (P.card : ℝ) ^ ((I.card : ℝ) - P.card) * p ^ (I.card + 1) *
          partNorm (Dt P c A S G) (slotBlocks I) ^ 2 ≤
      ((P.card : ℝ) ^ 2 + 1) *
        ∑ I ∈ (Finset.univ.erase (0 : Fin (P.card + 1))).powerset,
          (P.card : ℝ) ^ ((I.card : ℝ) - P.card) * p ^ (I.card + 1) *
            Yp A (Qb P c I) (insert c S) G ^ 2 := by
    gcongr with I hI
    · exact Real.sSup_nonneg fun t ⟨_, _, ht⟩ => ht ▸ norm_nonneg _
    · exact partNorm_Dt_le A hP.1 hP.2.1 (hP.not_mem hc) G (slotBlocks I)
  calc _ ≤ ENNReal.ofReal (p ^ P.card) * E ^ 2 := by gcongr
    _ ≤ _ := h62
    _ ≤ _ := ENNReal.ofReal_le_ofReal h2

lemma eLpNorm_const_mul_sq {α : Type} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ≥0∞)
    (c : ℝ≥0∞) (hc : c ≠ ⊤) {p : ℝ} (hp : 0 < p) :
    eLpNorm (fun x => c * f x ^ 2) (ENNReal.ofReal (p / 2)) μ =
      c * ((∫⁻ x, f x ^ p ∂μ) ^ (1 / p)) ^ 2 := by
  rw [eLpNorm_enn_eq μ _ (by positivity)]
  have h1 : ∀ x, (c * f x ^ 2) ^ (p / 2) = c ^ (p / 2) * f x ^ p := by
    intro x
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    congr 2; ring
  simp_rw [h1]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by positivity) hc),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_two,
    ← ENNReal.rpow_mul (∫⁻ x, f x ^ p ∂μ)]
  have e1 : p / 2 * (1 / (p / 2)) = 1 := by field_simp
  have e2 : 1 / (p / 2) = 1 / p * 2 := by field_simp
  rw [e1, ENNReal.rpow_one, e2]

/-- The slot step: `N_P^2 ≤ (b^2+1) ∑_I b^{|I|-b} N_{Q(P,I)}^2`. -/
lemma step (A : Tensor ℝ r N) {P : Finset (Finset (Fin r))} {S : Finset (Fin r)}
    (hP : Valid P S) {c : Fin r} (hc : c ∉ S) (hb : 1 ≤ P.card) {p : ℝ} (hp : 2 ≤ p) :
    ENNReal.ofReal (p ^ P.card) * eLpNorm (Yp A P S) (ENNReal.ofReal p) (slotLaw N) ^ 2 ≤
      ∑ I ∈ (Finset.univ.erase (0 : Fin (P.card + 1))).powerset,
        ENNReal.ofReal (((P.card : ℝ) ^ 2 + 1) * (P.card : ℝ) ^ ((I.card : ℝ) - P.card) *
          p ^ (I.card + 1)) *
          eLpNorm (Yp A (Qb P c I) (insert c S)) (ENNReal.ofReal p) (slotLaw N) ^ 2 := by
  have hp0 : 0 < p := by linarith
  have hpb : 0 < p ^ P.card := pow_pos hp0 _
  set s := (Finset.univ.erase (0 : Fin (P.card + 1))).powerset with hs
  set a : Finset (Fin (P.card + 1)) → ℝ := fun I =>
    ((P.card : ℝ) ^ 2 + 1) * (P.card : ℝ) ^ ((I.card : ℝ) - P.card) * p ^ (I.card + 1) with ha
  have ha0 : ∀ I, 0 ≤ a I := fun I => by
    simp only [ha]
    have : 0 ≤ (P.card : ℝ) ^ ((I.card : ℝ) - P.card) := Real.rpow_nonneg (by positivity) _
    positivity
  set W : Finset (Fin (P.card + 1)) → ((a : Fin r) → Vec (N a)) → ℝ≥0∞ := fun I G =>
    ENNReal.ofReal (Yp A (Qb P c I) (insert c S) G) with hW
  set V : ((a : Fin r) → Vec (N a)) → ℝ≥0∞ := fun G =>
    ∑ I ∈ s, ENNReal.ofReal (a I / p ^ P.card) * W I G ^ 2 with hV
  have hpbE : ENNReal.ofReal (p ^ P.card) ≠ 0 := by simpa using hpb
  -- conditional bound
  have hcond : ∀ G, (∫⁻ g, ENNReal.ofReal (Yp A P S (Function.update G c g)) ^ p
      ∂(gaussVec (N c))) ^ (2 / p) ≤ V G := by
    intro G
    have h := inner_bound A hP hc hb hp G
    have heq : ENNReal.ofReal (((P.card : ℝ) ^ 2 + 1) * ∑ I ∈ s,
        (P.card : ℝ) ^ ((I.card : ℝ) - P.card) * p ^ (I.card + 1) *
          Yp A (Qb P c I) (insert c S) G ^ 2) = ENNReal.ofReal (p ^ P.card) * V G := by
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg, Finset.mul_sum]
      · refine Finset.sum_congr rfl fun I _ => ?_
        simp only [hW, ← ENNReal.ofReal_pow (Yp_nonneg _ _ _ _), ← mul_assoc,
          ← ENNReal.ofReal_mul hpb.le]
        rw [← ENNReal.ofReal_mul (mul_nonneg hpb.le (div_nonneg (ha0 I) hpb.le))]
        congr 1
        simp only [ha]
        field_simp
      · intro I _
        have := ha0 I
        simp only [ha] at this
        have := sq_nonneg (Yp A (Qb P c I) (insert c S) G)
        rw [← mul_assoc]
        positivity
    rw [heq] at h
    exact (ENNReal.mul_le_mul_iff_right hpbE ENNReal.ofReal_ne_top).1 h
  have hX : ∀ G, ∫⁻ g, ENNReal.ofReal (Yp A P S (Function.update G c g)) ^ p
      ∂(gaussVec (N c)) ≤ V G ^ (p / 2) := by
    intro G
    have := ENNReal.rpow_le_rpow (hcond G) (by positivity : 0 ≤ p / 2)
    rwa [← ENNReal.rpow_mul, show 2 / p * (p / 2) = 1 by field_simp, ENNReal.rpow_one] at this
  have hL : ∫⁻ G, ENNReal.ofReal (Yp A P S G) ^ p ∂(slotLaw N) ≤
      ∫⁻ G, V G ^ (p / 2) ∂(slotLaw N) := by
    rw [lintegral_slot_split c _ (measurable_Yp_pow A P S p)]
    exact lintegral_mono hX
  have hWm : ∀ I, Measurable (W I) := fun I =>
    (continuous_Yp A _ _).measurable.ennreal_ofReal
  have hVsum : V = ∑ I ∈ s, fun G => ENNReal.ofReal (a I / p ^ P.card) * W I G ^ 2 := by
    funext G; simp [hV, Finset.sum_apply]
  have hmink : eLpNorm V (ENNReal.ofReal (p / 2)) (slotLaw N) ≤
      ∑ I ∈ s, ENNReal.ofReal (a I / p ^ P.card) *
        eLpNorm (Yp A (Qb P c I) (insert c S)) (ENNReal.ofReal p) (slotLaw N) ^ 2 := by
    rw [hVsum]
    refine (eLpNorm_sum_le (fun I _ => ((hWm I).pow_const 2).const_mul _ |>.aestronglyMeasurable)
      (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith))).trans
      (le_of_eq (Finset.sum_congr rfl fun I _ => ?_))
    rw [eLpNorm_const_mul_sq _ _ _ ENNReal.ofReal_ne_top hp0, eLpNorm_Yp_eq A _ _ hp0]
  have hmain : eLpNorm (Yp A P S) (ENNReal.ofReal p) (slotLaw N) ^ 2 ≤
      ∑ I ∈ s, ENNReal.ofReal (a I / p ^ P.card) *
        eLpNorm (Yp A (Qb P c I) (insert c S)) (ENNReal.ofReal p) (slotLaw N) ^ 2 := by
    refine le_trans ?_ hmink
    rw [eLpNorm_Yp_eq A _ _ hp0, eLpNorm_enn_eq _ _ (by positivity : 0 < p / 2),
      ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    have e : 1 / p * 2 = 1 / (p / 2) := by field_simp
    rw [e]
    exact ENNReal.rpow_le_rpow hL (by positivity)
  calc _ ≤ ENNReal.ofReal (p ^ P.card) * ∑ I ∈ s, ENNReal.ofReal (a I / p ^ P.card) *
        eLpNorm (Yp A (Qb P c I) (insert c S)) (ENNReal.ofReal p) (slotLaw N) ^ 2 := by
        gcongr
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul hpb.le]
      congr 2
      rw [mul_div_cancel₀ _ hpb.ne']

/-! ### The induction over the remaining slots -/

lemma sq_rpow_half {p : ℝ} (hp : 0 ≤ p) (n : ℕ) : (p ^ ((n : ℝ) / 2)) ^ 2 = p ^ n := by
  rw [← Real.rpow_natCast (p ^ _) 2, ← Real.rpow_mul hp]
  rw [show (n : ℝ) / 2 * ((2 : ℕ) : ℝ) = (n : ℝ) by push_cast; ring, Real.rpow_natCast]

lemma maxPartTerm_nonneg (A : Tensor ℝ r N) {p : ℝ} (hp : 0 ≤ p) : 0 ≤ maxPartTerm A p :=
  Real.iSup_nonneg fun _ => mul_nonneg (Real.rpow_nonneg hp _)
    (Real.sSup_nonneg fun _ ⟨_, _, ht⟩ => ht ▸ norm_nonneg _)

lemma base (A : Tensor ℝ r N) {P : Finset (Finset (Fin r))} (hP : Valid P Finset.univ)
    {p : ℝ} (hp : 2 ≤ p) :
    ENNReal.ofReal (p ^ P.card) * eLpNorm (Yp A P Finset.univ) (ENNReal.ofReal p) (slotLaw N) ^ 2
      ≤ ENNReal.ofReal (maxPartTerm A p ^ 2) := by
  have hp0 : 0 < p := by linarith
  have hconst : Yp A P Finset.univ = fun _ => partNorm A P := funext (Yp_univ A P)
  have hpn : 0 ≤ partNorm A P := Real.sSup_nonneg fun _ ⟨_, _, ht⟩ => ht ▸ norm_nonneg _
  rw [hconst, eLpNorm_const _ (by simpa using hp0) (IsProbabilityMeasure.ne_zero _), measure_univ,
    ENNReal.one_rpow, mul_one, Real.enorm_eq_ofReal hpn, ← ENNReal.ofReal_pow hpn,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hle : p ^ ((P.card : ℝ) / 2) * partNorm A P ≤ maxPartTerm A p := by
    unfold maxPartTerm
    exact le_ciSup (f := fun Q : Finpartition (Finset.univ : Finset (Fin r)) =>
      p ^ ((Q.parts.card : ℝ) / 2) * partNorm A Q.parts) (Set.finite_range _).bddAbove
      (toFinpartition hP)
  have h0 : 0 ≤ p ^ ((P.card : ℝ) / 2) * partNorm A P :=
    mul_nonneg (Real.rpow_nonneg hp0.le _) hpn
  calc p ^ P.card * partNorm A P ^ 2 = (p ^ ((P.card : ℝ) / 2) * partNorm A P) ^ 2 := by
        rw [mul_pow, sq_rpow_half hp0.le]
    _ ≤ maxPartTerm A p ^ 2 := pow_le_pow_left₀ h0 hle 2

lemma main (A : Tensor ℝ r N) {p : ℝ} (hp : 2 ≤ p) (m : ℕ) :
    ∀ (P : Finset (Finset (Fin r))) (S : Finset (Fin r)), Valid P S → S.Nonempty →
      r - S.card = m →
      ENNReal.ofReal (p ^ P.card) * eLpNorm (Yp A P S) (ENNReal.ofReal p) (slotLaw N) ^ 2 ≤
        ENNReal.ofReal (((2 * (r : ℝ)) ^ m * maxPartTerm A p) ^ 2) := by
  have hp0 : 0 < p := by linarith
  have hM := maxPartTerm_nonneg A hp0.le
  induction m with
  | zero =>
    intro P S hP _ hm
    have hSu : S = Finset.univ := by
      apply Finset.eq_univ_of_card
      have := S.card_le_univ
      simp only [Fintype.card_fin] at this ⊢
      omega
    subst hSu
    simpa using base A hP hp
  | succ m ih =>
    intro P S hP hS hm
    have hSu : S ≠ Finset.univ := by
      intro h; rw [h] at hm; simp at hm
    obtain ⟨c, hc⟩ : ∃ c, c ∉ S := by
      by_contra h; push Not at h; exact hSu (Finset.eq_univ_of_forall h)
    have hb : 1 ≤ P.card := by
      rcases Nat.eq_zero_or_pos P.card with h0 | h0
      · rw [Finset.card_eq_zero] at h0
        subst h0
        obtain ⟨x, hx⟩ := hS
        rw [← hP.2.2] at hx
        simp at hx
      · exact h0
    have hbS := hP.card_le
    have hScard : S.card + 1 ≤ r := by
      have := (insert c S).card_le_univ
      rw [Finset.card_insert_of_notMem hc, Fintype.card_fin] at this
      exact this
    set R := (2 * (r : ℝ)) ^ m * maxPartTerm A p with hRdef
    have hR : 0 ≤ R := by positivity
    have hIH : ∀ I ∈ (Finset.univ.erase (0 : Fin (P.card + 1))).powerset,
        ENNReal.ofReal (p ^ (I.card + 1)) *
          eLpNorm (Yp A (Qb P c I) (insert c S)) (ENNReal.ofReal p) (slotLaw N) ^ 2 ≤
          ENNReal.ofReal (R ^ 2) := by
      intro I hI
      have hI0 : (0 : Fin (P.card + 1)) ∉ I := by
        intro h0
        have := Finset.mem_powerset.1 hI h0
        simp at this
      have := ih (Qb P c I) (insert c S) (Qb_valid hP hc hI0) (Finset.insert_nonempty _ _)
        (by rw [Finset.card_insert_of_notMem hc]; omega)
      rwa [Qb_card hP hc hI0] at this
    have hw0 : ∀ I : Finset (Fin (P.card + 1)),
        0 ≤ ((P.card : ℝ) ^ 2 + 1) * (P.card : ℝ) ^ ((I.card : ℝ) - P.card) := by
      intro I
      have : 0 ≤ (P.card : ℝ) ^ ((I.card : ℝ) - P.card) := Real.rpow_nonneg (by positivity) _
      positivity
    calc _ ≤ _ := step A hP hc hb hp
      _ ≤ ∑ I ∈ (Finset.univ.erase (0 : Fin (P.card + 1))).powerset,
            ENNReal.ofReal (((P.card : ℝ) ^ 2 + 1) * (P.card : ℝ) ^ ((I.card : ℝ) - P.card)) *
              ENNReal.ofReal (R ^ 2) := by
          refine Finset.sum_le_sum fun I hI => ?_
          rw [ENNReal.ofReal_mul (hw0 I), mul_assoc]
          exact mul_le_mul_right (hIH I hI) _
      _ = ENNReal.ofReal (∑ I ∈ (Finset.univ.erase (0 : Fin (P.card + 1))).powerset,
            ((P.card : ℝ) ^ 2 + 1) * (P.card : ℝ) ^ ((I.card : ℝ) - P.card) * R ^ 2) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun I _ => mul_nonneg (hw0 I) (sq_nonneg R))]
          refine Finset.sum_congr rfl fun I _ => ?_
          rw [ENNReal.ofReal_mul (hw0 I)]
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          rw [← Finset.sum_mul, ← Finset.mul_sum]
          have hws := weight_sum P.card hb
          have hbr : (P.card : ℝ) + 1 ≤ r := by exact_mod_cast (by omega : P.card + 1 ≤ r)
          have hK : ((P.card : ℝ) ^ 2 + 1) * 3 ≤ (2 * (r : ℝ)) ^ 2 := by
            have : (0 : ℝ) ≤ P.card := by positivity
            nlinarith
          have hR2 : ((2 * (r : ℝ)) ^ (m + 1) * maxPartTerm A p) ^ 2 = (2 * (r : ℝ)) ^ 2 * R ^ 2 := by
            rw [hRdef]; ring
          rw [hR2]
          have hK0 : (0 : ℝ) ≤ (P.card : ℝ) ^ 2 + 1 := by positivity
          calc ((P.card : ℝ) ^ 2 + 1) * (∑ I ∈ (Finset.univ.erase (0 : Fin (P.card + 1))).powerset,
                (P.card : ℝ) ^ ((I.card : ℝ) - P.card)) * R ^ 2
              ≤ ((P.card : ℝ) ^ 2 + 1) * 3 * R ^ 2 := by gcongr
            _ ≤ (2 * (r : ℝ)) ^ 2 * R ^ 2 := by gcongr

end VSPSqrt.L63Aux

open VSPSqrt VSPSqrt.L63Aux in
theorem solution {r : ℕ} {N : Fin r → ℕ} (A : Tensor ℝ r N) (T : Finset (Fin r))
    (hT : 1 ≤ T.card) (p : ℝ) (hp : 2 ≤ p) :
    ENNReal.ofReal (p ^ ((T.card : ℝ) / 2)) *
        eLpNorm (partialSup A T) (ENNReal.ofReal p) (slotLaw N) ≤
      ENNReal.ofReal ((2 * (r : ℝ)) ^ (r - T.card) * maxPartTerm A p) := by
  have hp0 : 0 < p := by linarith
  set P0 := T.image fun a => ({a} : Finset (Fin r)) with hP0
  have hcard : P0.card = T.card := Finset.card_image_of_injective _ Finset.singleton_injective
  have hT' : T.Nonempty := Finset.card_pos.1 hT
  have h := main A hp (r - T.card) P0 T (valid_singletons T) hT' rfl
  rw [hcard] at h
  have hmono : eLpNorm (partialSup A T) (ENNReal.ofReal p) (slotLaw N) ≤
      eLpNorm (Yp A P0 T) (ENNReal.ofReal p) (slotLaw N) := by
    refine eLpNorm_mono fun G => ?_
    rw [Real.norm_of_nonneg (partialSup_nonneg A T G), Real.norm_of_nonneg (Yp_nonneg A P0 T G)]
    exact partialSup_le_Yp A T G
  set R := (2 * (r : ℝ)) ^ (r - T.card) * maxPartTerm A p with hRdef
  have hR : 0 ≤ R := mul_nonneg (by positivity) (maxPartTerm_nonneg A hp0.le)
  have hsq : (ENNReal.ofReal (p ^ ((T.card : ℝ) / 2)) *
      eLpNorm (partialSup A T) (ENNReal.ofReal p) (slotLaw N)) ^ 2 ≤ ENNReal.ofReal R ^ 2 := by
    calc _ = ENNReal.ofReal (p ^ ((T.card : ℝ) / 2)) ^ 2 *
          eLpNorm (partialSup A T) (ENNReal.ofReal p) (slotLaw N) ^ 2 := mul_pow _ _ _
      _ ≤ ENNReal.ofReal (p ^ ((T.card : ℝ) / 2)) ^ 2 *
          eLpNorm (Yp A P0 T) (ENNReal.ofReal p) (slotLaw N) ^ 2 := by gcongr
      _ = ENNReal.ofReal (p ^ T.card) * eLpNorm (Yp A P0 T) (ENNReal.ofReal p) (slotLaw N) ^ 2 := by
          rw [← ENNReal.ofReal_pow (Real.rpow_nonneg hp0.le _), sq_rpow_half hp0.le]
      _ ≤ ENNReal.ofReal (R ^ 2) := h
      _ = ENNReal.ofReal R ^ 2 := ENNReal.ofReal_pow hR 2
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_two] at hsq
  exact (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).1 hsq
