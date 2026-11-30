-- Prove2me | solution 1 for ConstGapCircuits.CG.unitary_chain_part
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:17:26.726587+00:00
-- url     : https://prove2.me/submissions/e2fbaa4e-05c1-4f1a-98ae-fd504e131798

import Theorems.hex_16.hex_c0.Thm_ConstGapCircuits_CG_projector_le_of_fixed
import Theorems.hex_d1.hex_33.Thm_ConstGapCircuits_CG_opNorm_mono_psd
import Theorems.hex_a8.hex_ba.Thm_ConstGapCircuits_CG_subgroupProjector_spec
import Theorems.hex_26.hex_4e.Thm_ConstGapCircuits_CG_invariantProjector_spec
import Theorems.hex_84.hex_67.Thm_ConstGapCircuits_CG_localUnitary_commute
import Theorems.hex_60.hex_87.Thm_ConstGapCircuits_CG_localUnitary_mono
import Theorems.hex_73.hex_f5.Thm_ConstGapCircuits_CG_rotation_local
import Theorems.hex_96.hex_78.Thm_ConstGapCircuits_CG_circleTheta_fixed
import Theorems.hex_f6.hex_ad.Thm_ConstGapCircuits_CG_rpr_rep_bound
import Theorems.hex_a4.hex_ab.Thm_ConstGapCircuits_CG_brcc_rep_bound
import Theorems.hex_7d.hex_c6.Thm_ConstGapCircuits_CG_clifford_rpr_sandwich
import Theorems.hex_40.hex_67.Thm_ConstGapCircuits_CG_moment_measureProduct
import Theorems.hex_e2.hex_a7.Thm_ConstGapCircuits_detectability

open scoped ComplexOrder
open ConstGapCircuits

namespace UCHAux


theorem opNorm_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) : opNorm (A * B) ≤ opNorm A * opNorm B := by
  unfold opNorm; rw [map_mul]; exact norm_mul_le _ _

theorem opNorm_sub_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) : opNorm (A - B) ≤ opNorm A + opNorm B := by
  unfold opNorm; rw [map_sub]; exact norm_sub_le _ _

theorem opNorm_add_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) : opNorm (A + B) ≤ opNorm A + opNorm B := by
  unfold opNorm; rw [map_add]; exact norm_add_le _ _

theorem opNorm_nonneg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : 0 ≤ opNorm A := norm_nonneg _

theorem opNorm_proj {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (h : A * A = A ∧ A.IsHermitian) : opNorm A ≤ 1 := by
  unfold opNorm
  set T := Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) A
  have hs : star T = T := by
    simp only [T, ← map_star]
    congr 1
    exact h.2
  have hT : star T * T = T := by
    rw [hs]; simp only [T, ← map_mul, h.1]
  have := CStarRing.norm_star_mul_self (x := T)
  rw [hT] at this
  nlinarith [norm_nonneg T]

theorem opNorm_pow {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (m : ℕ) : opNorm (A ^ m) ≤ opNorm A ^ m := by
  induction m with
  | zero => simpa using opNorm_proj (1 : Matrix (Fin d) (Fin d) ℂ) ⟨by simp, Matrix.isHermitian_one⟩
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ih (opNorm_nonneg _))

theorem opNorm_list_prod {d : ℕ} (l : List (Matrix (Fin d) (Fin d) ℂ))
    (hl : ∀ A ∈ l, A * A = A ∧ A.IsHermitian) : opNorm l.prod ≤ 1 := by
  induction l with
  | nil => simpa using opNorm_proj (1 : Matrix (Fin d) (Fin d) ℂ) ⟨by simp, Matrix.isHermitian_one⟩
  | cons a t ih =>
    rw [List.prod_cons]
    have h1 := opNorm_proj a (hl a (by simp))
    have h2 := ih (fun A hA => hl A (by simp [hA]))
    calc opNorm (a * t.prod) ≤ opNorm a * opNorm t.prod := opNorm_mul _ _
      _ ≤ 1 * 1 := mul_le_mul h1 h2 (opNorm_nonneg _) (by norm_num)
      _ = 1 := by norm_num

theorem opNorm_sandwich {d : ℕ} (A X : Matrix (Fin d) (Fin d) ℂ) (h : A * A = A ∧ A.IsHermitian) :
    opNorm (A * X * A) ≤ opNorm X := by
  have h1 := opNorm_proj A h
  calc opNorm (A * X * A) ≤ opNorm (A * X) * opNorm A := opNorm_mul _ _
    _ ≤ (opNorm A * opNorm X) * opNorm A := mul_le_mul_of_nonneg_right (opNorm_mul _ _) (opNorm_nonneg _)
    _ ≤ (1 * opNorm X) * 1 := by
        apply mul_le_mul _ h1 (opNorm_nonneg _) (by nlinarith [opNorm_nonneg X])
        exact mul_le_mul_of_nonneg_right h1 (opNorm_nonneg _)
    _ = opNorm X := by ring

theorem sum_get {β : Type} [AddCommMonoid β] {α : Type} (l : List α) (f : α → β) :
    ∑ j : Fin l.length, f (l.get j) = (l.map f).sum := by
  rw [← List.sum_ofFn]
  congr 1
  conv_rhs => rw [← List.ofFn_get l]
  rw [List.map_ofFn]; rfl

theorem prod_get {β : Type} [Monoid β] {α : Type} (l : List α) (f : α → β) :
    ((List.finRange l.length).map (fun j => f (l.get j))).prod = (l.map f).prod := by
  congr 1
  rw [← List.ofFn_eq_map]
  conv_rhs => rw [← List.ofFn_get l]
  rw [List.map_ofFn]; rfl

theorem card_filter_get {α : Type} (l : List α) (S : α → Prop) [DecidablePred S] :
    (Finset.univ.filter (fun j : Fin l.length => S (l.get j))).card = l.countP (fun a => decide (S a)) := by
  rw [Finset.card_filter, sum_get l (fun a => if S a then 1 else 0)]
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons]
    rw [ih]; by_cases h : S a <;> simp [h, add_comm]

theorem rep_prod {β : Type} [Monoid β] {α : Type} (m : ℕ) (l : List α) (f : α → β) :
    (((List.replicate m l).flatten).map f).prod = (l.map f).prod ^ m := by
  rw [List.map_flatten, List.prod_flatten, List.map_replicate, List.map_replicate, List.prod_replicate]

theorem rep_sum {β : Type} [AddCommMonoid β] {α : Type} (m : ℕ) (l : List α) (f : α → β) :
    (((List.replicate m l).flatten).map f).sum = m • (l.map f).sum := by
  rw [List.map_flatten, List.sum_flatten, List.map_replicate, List.map_replicate, List.sum_replicate]

theorem rep_countP {α : Type} (m : ℕ) (l : List α) (p : α → Bool) :
    ((List.replicate m l).flatten).countP p = m * l.countP p := by
  rw [List.countP_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]

theorem rep_length {α : Type} (m : ℕ) (l : List α) :
    ((List.replicate m l).flatten).length = m * l.length := by
  rw [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]



def supp0 (n : ℕ) : Finset (Fin n) := Finset.univ.filter (fun i => i.val = 0)

def supp (n : ℕ) : Option (Fin (n - 1)) → Finset (Fin n)
  | none => supp0 n
  | some j => edgeSupport n j

def num {k : ℕ} : Option (Fin k) → ℕ
  | none => 0
  | some j => j.val + 1

theorem mem_supp (n : ℕ) (a : Option (Fin (n - 1))) (i : Fin n) :
    i ∈ supp n a ↔ num a ≤ i.val + 1 ∧ i.val ≤ num a := by
  cases a with
  | none => simp [supp, supp0, num]
  | some j =>
    simp only [supp, edgeSupport, num, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    omega

theorem supp_disjoint (n : ℕ) (a b : Option (Fin (n - 1)))
    (h : ¬ (num b ≤ num a + 1 ∧ num a ≤ num b + 1)) : Disjoint (supp n a) (supp n b) := by
  rw [Finset.disjoint_left]
  intro i ha hb
  rw [mem_supp] at ha hb
  omega

def brickIdx (n : ℕ) : List (Fin (n - 1)) :=
  (List.finRange (n - 1)).filter (fun j => j.val % 2 = 0) ++
    (List.finRange (n - 1)).filter (fun j => j.val % 2 = 1)

theorem brickIdx_perm (n : ℕ) : (brickIdx n).Perm (List.finRange (n - 1)) := by
  have h := List.filter_append_perm (fun j : Fin (n - 1) => decide (j.val % 2 = 0)) (List.finRange (n - 1))
  have he : (List.finRange (n - 1)).filter (fun j => j.val % 2 = 1) =
      (List.finRange (n - 1)).filter (fun j => !decide (j.val % 2 = 0)) := by
    apply List.filter_congr
    intro x _
    by_cases hx : x.val % 2 = 0
    · simp [hx]
    · have : x.val % 2 = 1 := by omega
      simp [this]
  unfold brickIdx
  rw [he]; exact h

theorem brickIdx_length (n : ℕ) : (brickIdx n).length = n - 1 := by
  rw [(brickIdx_perm n).length_eq, List.length_finRange]

theorem brickIdx_head (n : ℕ) (hn : 2 ≤ n) :
    ∃ t, brickIdx n = (⟨0, by omega⟩ : Fin (n - 1)) :: t := by
  obtain ⟨k, hk⟩ : ∃ k, n - 1 = k + 1 := ⟨n - 2, by omega⟩
  unfold brickIdx
  have : ∀ (N : ℕ) (hN : N = k + 1),
      ∃ t, (List.finRange N).filter (fun j => j.val % 2 = 0) ++
        (List.finRange N).filter (fun j => j.val % 2 = 1) = (⟨0, by omega⟩ : Fin N) :: t := by
    intro N hN
    subst hN
    rw [List.finRange_succ, List.filter_cons_of_pos (by simp)]
    exact ⟨_, rfl⟩
  exact this (n - 1) hk

def BL (n : ℕ) : List (Option (Fin (n - 1))) := (brickIdx n).map some

def rep {α : Type} (m : ℕ) (l : List α) : List α := (List.replicate m l).flatten

def lab1 (n m : ℕ) : List (Option (Fin (n - 1))) := rep m (BL n) ++ [none] ++ rep m (BL n)

theorem countP_finRange_le (k c : ℕ) :
    (List.finRange k).countP (fun j => decide (j.val + 1 ≤ c + 1 ∧ c ≤ j.val + 1 + 1)) ≤ 3 := by
  have h1 : (List.finRange k).countP (fun j => decide (j.val + 1 ≤ c + 1 ∧ c ≤ j.val + 1 + 1)) =
      ((List.finRange k).map Fin.val).countP (fun j => decide (j + 1 ≤ c + 1 ∧ c ≤ j + 1 + 1)) := by
    rw [List.countP_map]; rfl
  rw [h1, List.countP_eq_length_filter]
  set l := ((List.finRange k).map Fin.val).filter (fun j => decide (j + 1 ≤ c + 1 ∧ c ≤ j + 1 + 1))
  have hnd : l.Nodup := ((List.nodup_finRange k).map Fin.val_injective).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  have hsub : l.toFinset ⊆ Finset.Icc (c - 2) c := by
    intro x hx
    rw [List.mem_toFinset, List.mem_filter] at hx
    have h2 := of_decide_eq_true hx.2
    simp only [Finset.mem_Icc]; omega
  calc l.toFinset.card ≤ (Finset.Icc (c - 2) c).card := Finset.card_le_card hsub
    _ ≤ 3 := by simp; omega

section Generic
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

theorem proj_eq {d : ℕ} (E F : Matrix (Fin d) (Fin d) ℂ)
    (hE : E * E = E ∧ E.IsHermitian) (hF : F * F = F ∧ F.IsHermitian)
    (hfix : ∀ v : Fin d → ℂ, Matrix.mulVec F v = v ↔ Matrix.mulVec E v = v) : E = F := by
  have h1 := CG.projector_le_of_fixed E F hE hF (fun v hv => (hfix v).1 hv)
  have h2 := CG.projector_le_of_fixed F E hF hE (fun v hv => (hfix v).2 hv)
  rw [← h1.1, h2.2.1]

theorem projP (K : ClosedSubgroup G) (ρ : UnitaryRep G) :
    subgroupProjector K ρ * subgroupProjector K ρ = subgroupProjector K ρ ∧
      (subgroupProjector K ρ).IsHermitian :=
  ⟨(CG.subgroupProjector_spec K ρ).1, (CG.subgroupProjector_spec K ρ).2.1⟩

theorem projI (ρ : UnitaryRep G) :
    invariantProjector ρ * invariantProjector ρ = invariantProjector ρ ∧
      (invariantProjector ρ).IsHermitian :=
  ⟨(CG.invariantProjector_spec ρ).1, (CG.invariantProjector_spec ρ).2.1⟩

theorem P_le (K : ClosedSubgroup G) (ρ : UnitaryRep G) :
    subgroupProjector K ρ * invariantProjector ρ = invariantProjector ρ ∧
    invariantProjector ρ * subgroupProjector K ρ = invariantProjector ρ ∧
    (subgroupProjector K ρ - invariantProjector ρ).PosSemidef := by
  apply CG.projector_le_of_fixed _ _ (projP K ρ) (projI ρ)
  intro v hv
  rw [(CG.invariantProjector_spec ρ).2.2.2 v] at hv
  rw [(CG.subgroupProjector_spec K ρ).2.2.2 v]
  intro k _; exact hv k

theorem le_of_sub (K K' : ClosedSubgroup G) (h : ∀ g ∈ K, g ∈ K') (ρ : UnitaryRep G) :
    subgroupProjector K ρ * subgroupProjector K' ρ = subgroupProjector K' ρ ∧
    subgroupProjector K' ρ * subgroupProjector K ρ = subgroupProjector K' ρ ∧
    (subgroupProjector K ρ - subgroupProjector K' ρ).PosSemidef := by
  apply CG.projector_le_of_fixed _ _ (projP K ρ) (projP K' ρ)
  intro v hv
  rw [(CG.subgroupProjector_spec K' ρ).2.2.2 v] at hv
  rw [(CG.subgroupProjector_spec K ρ).2.2.2 v]
  intro k hk; exact hv k (h k hk)

section Cl2
attribute [local instance] Classical.propDecidable

theorem det_first {α : Type} (lab : List α) (H : α → ClosedSubgroup G) (ρ : UnitaryRep G)
    (hL : 1 ≤ lab.length) :
    (1 - opNorm ((lab.length : ℂ)⁻¹ • (lab.map (fun a => subgroupProjector (H a) ρ)).sum - invariantProjector ρ)) ≥
      (1 / (4 * (lab.length : ℝ))) * (1 - opNorm ((lab.map (fun a => subgroupProjector (H a) ρ)).prod -
        invariantProjector ρ)) := by
  have hd := (detectability lab.length lab.length hL hL (fun j => H (lab.get j))
    (fun i => by
      calc _ ≤ (Finset.univ : Finset (Fin lab.length)).card := Finset.card_filter_le _ _
        _ = lab.length := by simp) ρ).1
  rw [sum_get lab (fun a => subgroupProjector (H a) ρ), prod_get lab (fun a => subgroupProjector (H a) ρ)] at hd
  exact hd

theorem det_second {α : Type} (lab : List α) (H : α → ClosedSubgroup G) (ρ : UnitaryRep G)
    (hL : 1 ≤ lab.length) (ℓ : ℕ) (hℓ : 1 ≤ ℓ)
    (hcomm : ∀ i : Fin lab.length, (Finset.univ.filter (fun j : Fin lab.length =>
      j ≠ i ∧ ¬ (∀ a : H (lab.get i), ∀ b : H (lab.get j), (a : G) * b = (b : G) * a))).card ≤ ℓ) :
    (1 - opNorm ((lab.map (fun a => subgroupProjector (H a) ρ)).prod - invariantProjector ρ)) ≥
      (1 / 4 : ℝ) * min 1 ((lab.length : ℝ) / (ℓ : ℝ)^2 *
        (1 - opNorm ((lab.length : ℂ)⁻¹ • (lab.map (fun a => subgroupProjector (H a) ρ)).sum -
          invariantProjector ρ))) := by
  have hd := (detectability lab.length ℓ hL hℓ (fun j => H (lab.get j)) hcomm ρ).2
  rw [sum_get lab (fun a => subgroupProjector (H a) ρ), prod_get lab (fun a => subgroupProjector (H a) ρ)] at hd
  exact hd

end Cl2

end Generic

theorem list_absorb {d : ℕ} (l : List (Matrix (Fin d) (Fin d) ℂ)) (A : Matrix (Fin d) (Fin d) ℂ)
    (_hA : A * A = A) (h : ∀ X ∈ l, X * A = A ∧ A * X = A) : l.prod * A = A ∧ A * l.prod = A := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ht := ih (fun X hX => h X (by simp [hX]))
    have ha := h a (by simp)
    rw [List.prod_cons]
    constructor
    · rw [mul_assoc, ht.1, ha.1]
    · rw [← mul_assoc, ha.2, ht.2]

theorem pow_absorb {d : ℕ} (Q A : Matrix (Fin d) (Fin d) ℂ) (h1 : Q * A = A) (k : ℕ) : Q ^ k * A = A := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, ih, h1]

theorem pow_sub_absorb {d : ℕ} (Q A : Matrix (Fin d) (Fin d) ℂ) (h1 : Q * A = A) (h2 : A * Q = A)
    (hA : A * A = A) (k : ℕ) (hk : 1 ≤ k) : (Q - A) ^ k = Q ^ k - A := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [pow_succ, ih, pow_succ]
    have e1 : Q ^ k * A = A := pow_absorb Q A h1 k
    rw [sub_mul, mul_sub, mul_sub, e1, h2, hA]
    abel

theorem list_sum_sub {α : Type} {d : ℕ} (l : List α) (f g : α → Matrix (Fin d) (Fin d) ℂ) :
    (l.map (fun a => f a - g a)).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; abel

theorem list_sum_const {α : Type} {d : ℕ} (l : List α) (P : Matrix (Fin d) (Fin d) ℂ) :
    (l.map (fun _ => P)).sum = (l.length : ℂ) • P := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; push_cast; rw [add_smul, one_smul, add_comm]

theorem list_sum_psd {α : Type} {d : ℕ} (l : List α) (f : α → Matrix (Fin d) (Fin d) ℂ)
    (h : ∀ a ∈ l, (f a).PosSemidef) : (l.map f).sum.PosSemidef := by
  induction l with
  | nil => simpa using Matrix.PosSemidef.zero
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons]
    exact (h a (by simp)).add (ih (fun b hb => h b (by simp [hb])))

theorem avg_sub {α : Type} {d : ℕ} (l : List α) (f : α → Matrix (Fin d) (Fin d) ℂ)
    (P : Matrix (Fin d) (Fin d) ℂ) (hl : 1 ≤ l.length) :
    (l.length : ℂ)⁻¹ • (l.map f).sum - P = (l.length : ℂ)⁻¹ • (l.map (fun a => f a - P)).sum := by
  rw [list_sum_sub, list_sum_const, smul_sub, smul_smul, inv_mul_cancel₀ (by exact_mod_cast (by omega : l.length ≠ 0)), one_smul]

theorem inv_nonneg_c (L : ℕ) : (0 : ℂ) ≤ (L : ℂ)⁻¹ := by
  have : (L : ℂ)⁻¹ = (((L : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [this]; exact Complex.zero_le_real.mpr (by positivity)

theorem avg_mono {α : Type} {d : ℕ} (l : List α) (f g : α → Matrix (Fin d) (Fin d) ℂ)
    (P : Matrix (Fin d) (Fin d) ℂ) (hl : 1 ≤ l.length)
    (hg : ∀ a ∈ l, (g a - P).PosSemidef) (hfg : ∀ a ∈ l, (f a - g a).PosSemidef) :
    opNorm ((l.length : ℂ)⁻¹ • (l.map g).sum - P) ≤ opNorm ((l.length : ℂ)⁻¹ • (l.map f).sum - P) := by
  rw [avg_sub l f P hl, avg_sub l g P hl]
  apply CG.opNorm_mono_psd
  · exact (list_sum_psd l _ hg).smul (inv_nonneg_c _)
  · rw [← smul_sub, ← list_sum_sub]
    apply Matrix.PosSemidef.smul _ (inv_nonneg_c _)
    apply list_sum_psd
    intro a ha
    have : f a - P - (g a - P) = f a - g a := by abel
    rw [this]; exact hfg a ha

def z1 (n : ℕ) : Fin n → Fin 4 := fun i : Fin n => if i.val = 0 then (3 : Fin 4) else 0

noncomputable def LC (n : ℕ) (j : Fin (n - 1)) : ClosedSubgroup (SU n) where
  toSubgroup := (localUnitary (edgeSupport n j)).toSubgroup ⊓ (clifford n).toSubgroup
  isClosed' := (localUnitary (edgeSupport n j)).isClosed'.inter (clifford n).isClosed'

noncomputable def G1 (n : ℕ) : Option (Fin (n - 1)) → ClosedSubgroup (SU n)
  | none => thetaSubgroup (MonoidHom.id (SU n)) circleAngles (z1 n)
  | some j => LC n j

noncomputable def G2 (n : ℕ) (a : Option (Fin (n - 1))) : ClosedSubgroup (SU n) := localUnitary (supp n a)

noncomputable def resRep (n : ℕ) (ρ : UnitaryRep (SU n)) : UnitaryRep (Cl n) :=
  ⟨ρ.dim, ρ.hom.comp (cliffordInclusion n), ρ.continuous_hom.comp continuous_subtype_val⟩

theorem suSC (n : ℕ) : SecondCountableTopology (SU n) := by
  have : SecondCountableTopology (Matrix (Qubits n) (Qubits n) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Qubits n → Qubits n → ℂ))
  exact TopologicalSpace.Subtype.secondCountableTopology _

instance clMM (n : ℕ) : MeasurableMul₂ (Cl n) := by
  have := suSC n
  have : SecondCountableTopology (Cl n) := TopologicalSpace.Subtype.secondCountableTopology _
  exact ContinuousMul.measurableMul₂

theorem lab1_length (n m : ℕ) : (lab1 n m).length = 2 * m * (n - 1) + 1 := by
  simp only [lab1, rep, List.length_append, rep_length, BL, List.length_map, brickIdx_length,
    List.length_singleton]
  ring

theorem invRes (n : ℕ) (ρ : UnitaryRep (SU n)) :
    invariantProjector (resRep n ρ) = subgroupProjector (clifford n) ρ := by
  refine proj_eq (d := ρ.dim) (invariantProjector (resRep n ρ)) (subgroupProjector (clifford n) ρ)
    (projI (resRep n ρ)) (projP (clifford n) ρ) ?_
  intro v
  have h1 := (CG.invariantProjector_spec (resRep n ρ)).2.2.2 v
  rw [(CG.subgroupProjector_spec (clifford n) ρ).2.2.2 v]
  refine Iff.trans ?_ h1.symm
  constructor
  · intro h g; exact h g.1 g.2
  · intro h k hk; exact h ⟨k, hk⟩

theorem LCRes (n : ℕ) (ρ : UnitaryRep (SU n)) (j : Fin (n - 1)) :
    subgroupProjector (localClifford (edgeSupport n j)) (resRep n ρ) = subgroupProjector (LC n j) ρ := by
  refine proj_eq (d := ρ.dim) (subgroupProjector (localClifford (edgeSupport n j)) (resRep n ρ))
    (subgroupProjector (LC n j) ρ) (projP _ (resRep n ρ)) (projP (LC n j) ρ) ?_
  intro v
  have h1 := (CG.subgroupProjector_spec (localClifford (edgeSupport n j)) (resRep n ρ)).2.2.2 v
  rw [(CG.subgroupProjector_spec (LC n j) ρ).2.2.2 v]
  refine Iff.trans ?_ h1.symm
  constructor
  · intro h g hg; exact h g.1 ⟨hg, g.2⟩
  · intro h k hk; exact h ⟨k, hk.2⟩ hk.1

theorem brccQ (n : ℕ) (ρ : UnitaryRep (SU n)) :
    moment (brcc n) (resRep n ρ) = ((brickIdx n).map (fun j => subgroupProjector (LC n j) ρ)).prod := by
  unfold brcc brickwork
  rw [CG.moment_measureProduct _ (by
    intro μ hμ
    rcases List.mem_append.mp hμ with h | h <;> obtain ⟨j, -, rfl⟩ := List.mem_map.mp h <;> infer_instance)]
  simp only [brickIdx, List.map_append, List.map_map]
  congr 2 <;> apply List.map_congr_left <;> intro j _ <;> exact LCRes n ρ j

theorem H0_le (n : ℕ) (hn : 1 ≤ n) (ρ : UnitaryRep (SU n)) (v : Fin ρ.dim → ℂ)
    (hv : ∀ k ∈ localUnitary (supp0 n), (Matrix.mulVec (ρ.hom k : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) v = v) :
    ∀ k ∈ G1 n none, (Matrix.mulVec (ρ.hom k : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) v = v := by
  have hz : z1 n ≠ 0 := by
    intro h0; have := congrFun h0 ⟨0, by omega⟩; simp [z1] at this
  have := (CG.circleTheta_fixed n hn ⟨z1 n, hz⟩ ρ v).2
  apply this
  rintro U ⟨θ, hU⟩
  apply hv
  apply CG.rotation_local (supp0 n) (z1 n) _ θ U hU
  intro i hi
  simp only [supp0, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  simp [z1, hi]

theorem G12 (n : ℕ) (hn : 1 ≤ n) (ρ : UnitaryRep (SU n)) (a : Option (Fin (n - 1))) :
    (subgroupProjector (G1 n a) ρ - subgroupProjector (G2 n a) ρ).PosSemidef := by
  apply (CG.projector_le_of_fixed _ _ (projP _ _) (projP _ _) _).2.2
  intro v hv
  rw [(CG.subgroupProjector_spec _ ρ).2.2.2 v] at hv ⊢
  cases a with
  | none => exact H0_le n hn ρ v hv
  | some j => intro k hk; exact hv k hk.1

theorem final_arith (n : ℕ) (hn : 2 ≤ n) (x : ℝ) (L : ℝ) (hL : L = 1024 * ((n - 1 : ℕ) : ℝ))
    (hx : x ≥ 1 / (4 * L) * ((1 / 4 : ℝ) * (1 / (128 * (3073 : ℝ) ^ 2)))) :
    1 / (9 * (2 : ℝ)^45 * ((n - 1 : ℕ) : ℝ)) ≤ x := by
  have hn1 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
    have : 1 ≤ n - 1 := by omega
    exact_mod_cast this
  set t := ((n - 1 : ℕ) : ℝ)
  refine le_trans ?_ hx
  rw [hL]
  have e : 1 / (4 * (1024 * t)) * ((1 / 4 : ℝ) * (1 / (128 * (3073 : ℝ) ^ 2))) =
      1 / ((2097152 * 3073 ^ 2 : ℝ) * t) := by
    field_simp; ring
  rw [e]
  apply one_div_le_one_div_of_le (by positivity)
  have : (2097152 * 3073 ^ 2 : ℝ) ≤ 9 * 2 ^ 45 := by norm_num
  nlinarith

theorem pow512 : ((79 : ℝ) / 80) ^ 512 ≤ 1 / 256 := by
  have h : ((79 : ℝ) / 80) ^ 64 ≤ 1 / 2 := by norm_num
  calc ((79 : ℝ) / 80) ^ 512 = (((79 : ℝ) / 80) ^ 64) ^ 8 := by rw [← pow_mul]
    _ ≤ (1 / 2) ^ 8 := pow_le_pow_left₀ (by positivity) h 8
    _ = 1 / 256 := by norm_num

theorem countP_lab1 (n m c : ℕ) :
    (lab1 n m).countP (fun a => decide (num a ≤ c + 1 ∧ c ≤ num a + 1)) ≤ 6 * m + 1 := by
  have hB : (BL n).countP (fun a => decide (num a ≤ c + 1 ∧ c ≤ num a + 1)) ≤ 3 := by
    rw [BL, List.countP_map, (brickIdx_perm n).countP_eq]
    exact countP_finRange_le (n - 1) c
  have h1 : [none].countP (fun a : Option (Fin (n - 1)) => decide (num a ≤ c + 1 ∧ c ≤ num a + 1)) ≤ 1 :=
    List.countP_le_length.trans (by simp)
  simp only [lab1, rep, List.countP_append, rep_countP]
  nlinarith

end UCHAux

open UCHAux in
theorem solution (n : ℕ) (hn : 2 ≤ n) (ρ : UnitaryRep (SU n)) :
    opNorm (chainProjector n localUnitary ρ - invariantProjector ρ) ≤
      1 - 1 / (9 * (2 : ℝ)^45 * ((n - 1 : ℕ) : ℝ)) := by
  have hn1 : 1 ≤ n := by omega
  set P := invariantProjector ρ with hPdef
  set A := subgroupProjector (clifford n) ρ with hAdef
  set B := subgroupProjector (G1 n none) ρ with hBdef
  set M := moment (rpr n) ρ with hMdef
  have hA := projP (clifford n) ρ
  have hB := projP (G1 n none) ρ
  have hAP := P_le (clifford n) ρ
  have hi : opNorm (A * B * A - P) ≤ 1 - 1 / 16 := by
    have hs : A * B * A = A * M * A := CG.clifford_rpr_sandwich n hn1 ρ
    have he : A * M * A - P = A * (M - P) * A := by
      rw [mul_sub, sub_mul, mul_assoc A P A, hAP.2.1, hAP.1]
    rw [hs, he]
    have h4 : (1 : ℝ) < 4 ^ n := one_lt_pow₀ (by norm_num) (by omega)
    have hb : (1 / 16 : ℝ) ≤ ((4 : ℝ)^n + 16) / (16 * ((4 : ℝ)^n - 1)) := by
      rw [div_le_div_iff₀ (by norm_num) (by nlinarith)]; nlinarith
    have := CG.rpr_rep_bound n hn1 ρ
    linarith [opNorm_sandwich A (M - P) hA]
  set Q := ((brickIdx n).map (fun j => subgroupProjector (LC n j) ρ)).prod with hQdef
  have hQb : opNorm (Q - A) ≤ 79 / 80 := by
    have := CG.brcc_rep_bound n hn (resRep n ρ)
    rwa [brccQ, invRes] at this
  have hQA : Q * A = A ∧ A * Q = A := by
    apply list_absorb _ A hA.1
    intro X hX
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hX
    have := le_of_sub (LC n j) (clifford n) (fun g hg => hg.2) ρ
    exact ⟨this.1, this.2.1⟩
  have hQ1 : opNorm Q ≤ 1 := by
    apply opNorm_list_prod
    intro X hX
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hX
    exact projP _ ρ
  set C := Q ^ 512 with hCdef
  have hC1 : opNorm C ≤ 1 := by
    have := opNorm_pow Q 512
    have h2 : opNorm Q ^ 512 ≤ 1 := pow_le_one₀ (opNorm_nonneg _) hQ1
    linarith
  have hCA : opNorm (A - C) ≤ 1 / 256 := by
    have he : A - C = -((Q - A) ^ 512) := by
      rw [pow_sub_absorb Q A hQA.1 hQA.2 hA.1 512 (by norm_num)]; abel
    have hneg : opNorm (A - C) = opNorm ((Q - A) ^ 512) := by
      rw [he]; unfold opNorm; rw [map_neg, norm_neg]
    rw [hneg]
    calc opNorm ((Q - A) ^ 512) ≤ opNorm (Q - A) ^ 512 := opNorm_pow _ _
      _ ≤ ((79 : ℝ) / 80) ^ 512 := pow_le_pow_left₀ (opNorm_nonneg _) hQb 512
      _ ≤ 1 / 256 := pow512
  have hiii : opNorm (C * B * C - P) ≤ 1 - 1 / 16 + 2 / 256 := by
    have he : C * B * C - P = (A * B * A - P) - (A * B * (A - C) + (A - C) * B * C) := by noncomm_ring
    have hAB : opNorm (A * B) ≤ 1 := by
      calc opNorm (A * B) ≤ opNorm A * opNorm B := opNorm_mul _ _
        _ ≤ 1 * 1 := mul_le_mul (opNorm_proj A hA) (opNorm_proj B hB) (opNorm_nonneg _) (by norm_num)
        _ = 1 := by norm_num
    have h1 : opNorm (A * B * (A - C)) ≤ 1 / 256 := by
      calc opNorm (A * B * (A - C)) ≤ opNorm (A * B) * opNorm (A - C) := opNorm_mul _ _
        _ ≤ 1 * (1 / 256) := mul_le_mul hAB hCA (opNorm_nonneg _) (by norm_num)
        _ = 1 / 256 := by norm_num
    have h2 : opNorm ((A - C) * B * C) ≤ 1 / 256 := by
      have hACB : opNorm ((A - C) * B) ≤ 1 / 256 := by
        calc opNorm ((A - C) * B) ≤ opNorm (A - C) * opNorm B := opNorm_mul _ _
          _ ≤ (1 / 256) * 1 := mul_le_mul hCA (opNorm_proj B hB) (opNorm_nonneg _) (by norm_num)
          _ = 1 / 256 := by norm_num
      calc opNorm ((A - C) * B * C) ≤ opNorm ((A - C) * B) * opNorm C := opNorm_mul _ _
        _ ≤ (1 / 256) * 1 := mul_le_mul hACB hC1 (opNorm_nonneg _) (by norm_num)
        _ = 1 / 256 := by norm_num
    rw [he]
    linarith [opNorm_sub_le (A * B * A - P) (A * B * (A - C) + (A - C) * B * C),
      opNorm_add_le (A * B * (A - C)) ((A - C) * B * C)]
  set L1 := (lab1 n 512).length with hL1def
  have hL1 : L1 = 2 * 512 * (n - 1) + 1 := lab1_length n 512
  have hL1pos : 1 ≤ L1 := by omega
  have hprod1 : ((lab1 n 512).map (fun a => subgroupProjector (G1 n a) ρ)).prod = C * B * C := by
    have hBL : ((BL n).map (fun a => subgroupProjector (G1 n a) ρ)).prod = Q := by
      rw [BL, List.map_map]; rfl
    simp only [lab1, rep, List.map_append, List.prod_append, rep_prod, hBL, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    rw [hCdef, hBdef, mul_assoc]
  have hiv := det_first (lab1 n 512) (G1 n) ρ hL1pos
  rw [hprod1] at hiv
  have hv : opNorm ((L1 : ℂ)⁻¹ • ((lab1 n 512).map (fun a => subgroupProjector (G2 n a) ρ)).sum - P) ≤
      opNorm ((L1 : ℂ)⁻¹ • ((lab1 n 512).map (fun a => subgroupProjector (G1 n a) ρ)).sum - P) :=
    avg_mono (lab1 n 512) _ _ P hL1pos (fun a _ => (P_le (G2 n a) ρ).2.2) (fun a _ => G12 n hn1 ρ a)
  have hvi := det_second (lab1 n 512) (G2 n) ρ hL1pos 3073 (by norm_num) (by
    intro i
    calc _ ≤ (Finset.univ.filter (fun j : Fin L1 =>
            num ((lab1 n 512).get j) ≤ num ((lab1 n 512).get i) + 1 ∧
              num ((lab1 n 512).get i) ≤ num ((lab1 n 512).get j) + 1)).card := by
          apply Finset.card_le_card
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          by_contra hS
          apply hj.2
          intro a b
          exact CG.localUnitary_commute _ _ (supp_disjoint n _ _ hS) a.1 a.2 b.1 b.2
      _ = (lab1 n 512).countP (fun a => decide (num a ≤ num ((lab1 n 512).get i) + 1 ∧
              num ((lab1 n 512).get i) ≤ num a + 1)) :=
          card_filter_get (lab1 n 512) (fun a => num a ≤ num ((lab1 n 512).get i) + 1 ∧
              num ((lab1 n 512).get i) ≤ num a + 1)
      _ ≤ 6 * 512 + 1 := countP_lab1 n 512 _
      _ = 3073 := by norm_num)
  set X := ((brickIdx n).map (fun j => subgroupProjector (localUnitary (edgeSupport n j)) ρ)).prod with hXdef
  set P0 := subgroupProjector (localUnitary (supp0 n)) ρ with hP0def
  have hP0X : P0 * X = X := by
    obtain ⟨t, ht⟩ := brickIdx_head n hn
    rw [hXdef, ht, List.map_cons, List.prod_cons, ← mul_assoc]
    congr 1
    apply (le_of_sub (localUnitary (supp0 n)) (localUnitary (edgeSupport n ⟨0, by omega⟩)) _ ρ).1
    apply CG.localUnitary_mono
    intro i hi
    simp only [supp0, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp [edgeSupport, Fin.ext_iff, hi]
  have hBL2 : ((BL n).map (fun a => subgroupProjector (G2 n a) ρ)).prod = X := by
    rw [BL, List.map_map]; rfl
  have hprod2 : ((lab1 n 512).map (fun a => subgroupProjector (G2 n a) ρ)).prod = X ^ (2 * 512) := by
    simp only [lab1, rep, List.map_append, List.prod_append, rep_prod, hBL2, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    have : subgroupProjector (G2 n none) ρ = P0 := rfl
    rw [this, mul_assoc]
    have h' : P0 * X ^ 512 = X ^ 512 := by rw [pow_succ', ← mul_assoc, hP0X]
    rw [h', ← pow_add]
  rw [hprod2] at hvi
  have hL3 : (rep (2 * 512) (BL n)).length = 2 * 512 * (n - 1) := by
    rw [rep, rep_length, BL, List.length_map, brickIdx_length]
  have hL3pos : 1 ≤ (rep (2 * 512) (BL n)).length := by rw [hL3]; omega
  have hviii := det_first (rep (2 * 512) (BL n)) (G2 n) ρ hL3pos
  have hprod3 : ((rep (2 * 512) (BL n)).map (fun a => subgroupProjector (G2 n a) ρ)).prod = X ^ (2 * 512) := by
    rw [rep, rep_prod, hBL2]
  have havg3 : ((rep (2 * 512) (BL n)).length : ℂ)⁻¹ •
      ((rep (2 * 512) (BL n)).map (fun a => subgroupProjector (G2 n a) ρ)).sum =
      chainProjector n localUnitary ρ := by
    have hs : ((BL n).map (fun a => subgroupProjector (G2 n a) ρ)).sum =
        ∑ j : Fin (n - 1), subgroupProjector (localUnitary (edgeSupport n j)) ρ := by
      rw [BL, List.map_map, Fin.sum_univ_def]
      exact ((brickIdx_perm n).map _).sum_eq
    rw [rep, rep_sum, hs, ← rep, hL3, chainProjector, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    congr 1
    have : ((n - 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : n - 1 ≠ 0)
    push_cast
    field_simp
  rw [hprod3, havg3, hL3] at hviii
  have hg1 : 1 - opNorm ((L1 : ℂ)⁻¹ • ((lab1 n 512).map (fun a => subgroupProjector (G1 n a) ρ)).sum - P) ≥
      1 / (4 * (L1 : ℝ)) * (1 / 32) := by
    have : (1 / 32 : ℝ) ≤ 1 - opNorm (C * B * C - P) := by linarith
    calc _ ≥ 1 / (4 * (L1 : ℝ)) * (1 - opNorm (C * B * C - P)) := hiv
      _ ≥ 1 / (4 * (L1 : ℝ)) * (1 / 32) := by
        apply mul_le_mul_of_nonneg_left this; positivity
  have hL1r : (1 : ℝ) ≤ L1 := by exact_mod_cast hL1pos
  have hg2 : 1 - opNorm (X ^ (2 * 512) - P) ≥ (1 / 4 : ℝ) * (1 / (128 * (3073 : ℝ) ^ 2)) := by
    have hm : (L1 : ℝ) / (3073 : ℕ) ^ 2 * (1 - opNorm ((L1 : ℂ)⁻¹ •
        ((lab1 n 512).map (fun a => subgroupProjector (G2 n a) ρ)).sum - P)) ≥ 1 / (128 * (3073 : ℝ) ^ 2) := by
      have h3 : 1 - opNorm ((L1 : ℂ)⁻¹ • ((lab1 n 512).map (fun a => subgroupProjector (G2 n a) ρ)).sum - P) ≥
          1 / (4 * (L1 : ℝ)) * (1 / 32) := by linarith
      have h5 : (L1 : ℝ) / (3073 : ℕ) ^ 2 * (1 / (4 * (L1 : ℝ)) * (1 / 32)) = 1 / (128 * (3073 : ℝ) ^ 2) := by
        push_cast; field_simp; ring
      rw [← h5]
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
    have hmin : min 1 (1 / (128 * (3073 : ℝ) ^ 2)) = 1 / (128 * (3073 : ℝ) ^ 2) := by
      apply min_eq_right; norm_num
    calc _ ≥ (1 / 4 : ℝ) * min 1 ((L1 : ℝ) / (3073 : ℕ) ^ 2 * (1 - opNorm ((L1 : ℂ)⁻¹ •
          ((lab1 n 512).map (fun a => subgroupProjector (G2 n a) ρ)).sum - P))) := hvi
      _ ≥ (1 / 4 : ℝ) * min 1 (1 / (128 * (3073 : ℝ) ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact min_le_min_left _ hm
      _ = _ := by rw [hmin]
  have hfin : 1 - opNorm (chainProjector n localUnitary ρ - P) ≥
      1 / (4 * ((2 * 512 * (n - 1) : ℕ) : ℝ)) * ((1 / 4 : ℝ) * (1 / (128 * (3073 : ℝ) ^ 2))) := by
    calc _ ≥ 1 / (4 * ((2 * 512 * (n - 1) : ℕ) : ℝ)) * (1 - opNorm (X ^ (2 * 512) - P)) := hviii
      _ ≥ _ := by apply mul_le_mul_of_nonneg_left hg2; positivity
  have := final_arith n hn (1 - opNorm (chainProjector n localUnitary ρ - P))
    ((2 * 512 * (n - 1) : ℕ) : ℝ) (by push_cast; ring) hfin
  linarith
