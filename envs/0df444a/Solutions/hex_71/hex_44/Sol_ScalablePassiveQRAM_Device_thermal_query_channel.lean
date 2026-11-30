-- Prove2me | solution 1 for ScalablePassiveQRAM.Device.thermal_query_channel
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:34:18.353572+00:00
-- url     : https://prove2.me/submissions/6c12d82e-8845-47d7-b6f6-d0df623fdc87

import Definitions.hex_20.hex_d7.Def_ScalablePassiveQRAM_Device_Energy
import Mathlib

open scoped BigOperators Matrix Kronecker
set_option synthInstance.maxSize 10000
noncomputable section

namespace ScalablePassiveQRAM.Device.ThermChan
open ScalablePassiveQRAM.Device

/-- Kraus-representable map -/
def IsCh {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] (Φ : Map a b) : Prop :=
  ∃ N : WildeQIT.QChannel a b, ∀ X, Φ X = N.apply X

lemma isCh_comp {a b c : Type} [Fintype a] [Fintype b] [Fintype c] [DecidableEq a] [DecidableEq b]
    (Φ : Map a b) (Ψ : Map b c) (hΦ : IsCh Φ) (hΨ : IsCh Ψ) : IsCh (fun X => Ψ (Φ X)) := by
  obtain ⟨N1, h1⟩ := hΦ
  obtain ⟨N2, h2⟩ := hΨ
  refine ⟨⟨N1.ι × N2.ι, fun p => N2.K p.2 * N1.K p.1, ?_⟩, fun X => ?_⟩
  · rw [Fintype.sum_prod_type]
    simp_rw [Matrix.conjTranspose_mul]
    have : ∀ x : N1.ι, ∑ y : N2.ι, (N1.K x)ᴴ * (N2.K y)ᴴ * (N2.K y * N1.K x) =
        (N1.K x)ᴴ * (∑ y, (N2.K y)ᴴ * N2.K y) * N1.K x := by
      intro x
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      simp only [Matrix.mul_assoc]
    simp_rw [this, N2.complete, Matrix.mul_one]
    exact N1.complete
  · simp only [WildeQIT.QChannel.apply] at h1 h2 ⊢
    rw [h1, h2, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

lemma isCh_conjugate {a b : Type} [Fintype a] [Fintype b] [DecidableEq a]
    (V : Matrix b a ℂ) (hV : Vᴴ * V = 1) : IsCh (conjugate V) := by
  refine ⟨⟨Unit, fun _ => V, by simpa using hV⟩, fun X => ?_⟩
  simp [WildeQIT.QChannel.apply, conjugate]

lemma isCh_extend {a b r : Type} [Fintype a] [Fintype b] [Fintype r] [DecidableEq a] [DecidableEq r]
    (Φ : Map a b) (hΦ : IsCh Φ) : IsCh (extend (r := r) Φ) := by
  classical
  obtain ⟨N, h⟩ := hΦ
  refine ⟨⟨N.ι, fun i => (1 : Matrix r r ℂ) ⊗ₖ N.K i, ?_⟩, fun X => ?_⟩
  · have : ∀ i, ((1 : Matrix r r ℂ) ⊗ₖ N.K i)ᴴ * ((1 : Matrix r r ℂ) ⊗ₖ N.K i) =
        (1 : Matrix r r ℂ) ⊗ₖ ((N.K i)ᴴ * N.K i) := by
      intro i
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]; simp
    simp_rw [this]
    ext ⟨p1, p2⟩ ⟨q1, q2⟩
    have hc := congrFun (congrFun N.complete p2) q2
    simp only [Matrix.sum_apply] at hc
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply]
    rw [← Finset.mul_sum, hc]
    simp only [Matrix.one_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  · ext ⟨u1, u2⟩ ⟨v1, v2⟩
    simp only [extend]
    change Φ (Matrix.of fun i j => X (u1, i) (v1, j)) u2 v2 = _
    rw [h]
    simp only [WildeQIT.QChannel.apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.of_apply,
      Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, star_mul',
      Matrix.one_apply, apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite,
      mul_zero, mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [Finset.sum_comm (γ := r)]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_comm (γ := r)]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma isCh_replace {q : Type} [Fintype q] [DecidableEq q] (S : Finset q) (c : q → Bool) :
    IsCh (replace S c) := by
  classical
  let fill : (q → Bool) → (q → Bool) := fun u0 s => if s ∈ S then c s else u0 s
  let upd : (q → Bool) → ({s // s ∈ S} → Bool) → (q → Bool) :=
    fun u w s => if h : s ∈ S then w ⟨s, h⟩ else u s
  let K : ({s // s ∈ S} → Bool) → Matrix (q → Bool) (q → Bool) ℂ := fun w =>
    Matrix.of fun u u0 => if (fun s : {s // s ∈ S} => u0 s.1) = w ∧ u = fill u0 then 1 else 0
  have hK : ∀ w u u0, K w u u0 = if (∀ s ∈ S, u s = c s) ∧ u0 = upd u w then 1 else 0 := by
    intro w u u0
    simp only [K, Matrix.of_apply]
    congr 1
    apply propext
    constructor
    · rintro ⟨h1, h2⟩
      subst h2
      refine ⟨fun s hs => by simp [fill, hs], ?_⟩
      funext s
      by_cases hs : s ∈ S
      · simp only [upd, hs, dif_pos]; rw [← h1]
      · simp [upd, fill, hs]
    · rintro ⟨h1, h2⟩
      subst h2
      refine ⟨by funext s; simp [upd, s.2], ?_⟩
      funext s
      by_cases hs : s ∈ S
      · simp [fill, hs, h1 s hs]
      · simp [fill, upd, hs]
  refine ⟨⟨({s // s ∈ S} → Bool), K, ?_⟩, fun X => ?_⟩
  · ext u0 u0'
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, K, Matrix.of_apply,
      apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, Matrix.one_apply]
    simp only [ite_and]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    by_cases h : u0 = u0'
    · subst h; simp
    · rw [if_neg h]
      split_ifs with h1 h2
      · exfalso; apply h
        funext s
        by_cases hs : s ∈ S
        · have := congrFun h1 ⟨s, hs⟩; simp at this; exact this.symm
        · have := congrFun h2 s; simpa [fill, hs] using this
      · rfl
      · rfl
  · ext u v
    have e1 : ∀ w, (K w * X * (K w)ᴴ) u v = if (∀ s ∈ S, u s = c s) ∧ (∀ s ∈ S, v s = c s) then
        X (upd u w) (upd v w) else 0 := by
      intro w
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hK, apply_ite star, star_one,
        star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, mul_one]
      by_cases hu : ∀ s ∈ S, u s = c s
      · by_cases hv : ∀ s ∈ S, v s = c s
        · simp only [eq_true hu, eq_true hv, true_and, and_self, if_true, Finset.sum_ite_eq',
            Finset.mem_univ]
        · simp [hv]
      · simp [hu]
    simp only [WildeQIT.QChannel.apply, Matrix.sum_apply, e1]
    unfold replace
    by_cases hu : ∀ s ∈ S, u s = c s
    · by_cases hv : ∀ s ∈ S, v s = c s
      · have huv : ∀ s ∈ S, u s = c s ∧ v s = c s := fun s hs => ⟨hu s hs, hv s hs⟩
        rw [if_pos huv]
        refine Finset.sum_congr rfl (fun w _ => ?_)
        rw [if_pos ⟨hu, hv⟩]
      · have huv : ¬ ∀ s ∈ S, u s = c s ∧ v s = c s := fun h => hv (fun s hs => (h s hs).2)
        simp only [huv, hv, and_false, if_false, Finset.sum_const_zero]
    · have huv : ¬ ∀ s ∈ S, u s = c s ∧ v s = c s := fun h => hu (fun s hs => (h s hs).1)
      simp only [huv, hu, false_and, if_false, Finset.sum_const_zero]

lemma portEncoding_inj (n : ℕ) : Function.Injective (portEncoding n) := by
  intro l l' h
  have hb : ∀ k : Fin (n+1), (if hk : k.val < n then l.1 ⟨k.val, hk⟩ else l.2) =
      (if hk : k.val < n then l'.1 ⟨k.val, hk⟩ else l'.2) := by
    intro k
    have := congrFun h (k, true)
    simpa [portEncoding] using this
  apply Prod.ext
  · funext i
    have := hb ⟨i.val, by omega⟩
    simpa [i.2] using this
  · have := hb ⟨n, by omega⟩
    simpa using this

lemma isCh_decode (n : ℕ) {r : Type} [Fintype r] [DecidableEq r] :
    IsCh (decode (r := r) n) := by
  classical
  let valid : PortBasis n → Prop := fun p => ∃ l, p = portEncoding n l
  let K : Option (PortBasis n) → Matrix (Logical n × r) (PortBasis n × r) ℂ := fun o =>
    match o with
    | none => Matrix.of fun i j => if j.1 = portEncoding n i.1 ∧ j.2 = i.2 then 1 else 0
    | some p => Matrix.of fun i j =>
        if ¬ valid p ∧ i.1 = zeroLogical n ∧ j.1 = p ∧ j.2 = i.2 then 1 else 0
  refine ⟨⟨Option (PortBasis n), K, ?_⟩, fun X => ?_⟩
  · rw [Fintype.sum_option]
    ext a b
    rw [Matrix.one_apply]
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      K, Matrix.of_apply, apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul]
    by_cases hv : valid a.1
    · obtain ⟨l, hl⟩ := hv
      rw [Finset.sum_eq_single (l, a.2)]
      · rw [Finset.sum_eq_zero]
        · simp only [add_zero]
          by_cases hab : a = b
          · subst hab; simp [hl]
          · rw [if_neg hab]
            have : ¬ (b.1 = portEncoding n (l, a.2).1 ∧ b.2 = (l, a.2).2) := by
              rintro ⟨h1, h2⟩; exact hab (Prod.ext (by rw [hl, h1]) h2.symm)
            simp [this]
        · intro c _
          refine Finset.sum_eq_zero (fun i _ => ?_)
          have : ¬ (¬ valid c ∧ i.1 = zeroLogical n ∧ a.1 = c ∧ a.2 = i.2) := by
            rintro ⟨h1, -, h3, -⟩; exact h1 ⟨l, h3 ▸ hl⟩
          simp [this]
      · intro i _ hi
        have : ¬ (a.1 = portEncoding n i.1 ∧ a.2 = i.2) := by
          rintro ⟨h1, h2⟩
          apply hi
          have := (portEncoding_inj n) (hl.symm.trans h1)
          exact Prod.ext this.symm h2.symm
        simp [this]
      · simp
    · rw [Finset.sum_eq_zero, zero_add, Finset.sum_eq_single a.1]
      · rw [Finset.sum_eq_single (zeroLogical n, a.2)]
        · by_cases hab : a = b
          · subst hab; simp [hv]
          · rw [if_neg hab]
            have : ¬ (¬ valid a.1 ∧ (zeroLogical n, a.2).1 = zeroLogical n ∧ b.1 = a.1 ∧
                b.2 = (zeroLogical n, a.2).2) := by
              rintro ⟨-, -, h3, h4⟩; exact hab (Prod.ext h3.symm h4.symm)
            have h' : ¬ (¬valid a.1 ∧ b.1 = a.1 ∧ b.2 = a.2) := by
              rintro ⟨-, h3, h4⟩; exact hab (Prod.ext h3.symm h4.symm)
            split_ifs with h1 h2 <;> first | rfl | exact absurd ⟨h2.1, h2.2.2.1, h2.2.2.2⟩ h'
        · intro i _ hi
          have : ¬ (¬ valid a.1 ∧ i.1 = zeroLogical n ∧ a.1 = a.1 ∧ a.2 = i.2) := by
            rintro ⟨-, h2, -, h4⟩; exact hi (Prod.ext h2 h4.symm)
          rw [if_neg this]
        · simp
      · intro c _ hc
        refine Finset.sum_eq_zero (fun i _ => ?_)
        have : ¬ (¬ valid c ∧ i.1 = zeroLogical n ∧ a.1 = c ∧ a.2 = i.2) := by
          rintro ⟨-, -, h3, -⟩; exact hc h3.symm
        simp [this]
      · simp
      · intro i _
        have : ¬ (a.1 = portEncoding n i.1 ∧ a.2 = i.2) := by
          rintro ⟨h1, -⟩; exact hv ⟨i.1, h1⟩
        simp [this]
  · ext ⟨l, x⟩ ⟨l', x'⟩
    simp only [decode, WildeQIT.QChannel.apply, Fintype.sum_option, Matrix.add_apply,
      Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, K, Matrix.of_apply,
      apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, mul_one,
      Fintype.sum_prod_type]
    congr 1
    · rw [Finset.sum_comm]
      simp [Finset.sum_ite_eq', ite_and]
    · by_cases hl : l = zeroLogical n ∧ l' = zeroLogical n
      · rw [if_pos hl]
        refine Finset.sum_congr rfl (fun p _ => ?_)
        by_cases hv : valid p
        · rw [if_pos hv]; simp [hv]
        · rw [if_neg hv]
          simp only [hv, not_false_eq_true, hl.1, hl.2, true_and]
          rw [Finset.sum_comm]
          simp [Finset.sum_ite_eq', ite_and]
      · rw [if_neg hl]
        symm
        refine Finset.sum_eq_zero (fun p _ => ?_)
        by_cases h1 : l = zeroLogical n
        · have h2 : l' ≠ zeroLogical n := fun h2 => hl ⟨h1, h2⟩
          simp [h2]
        · simp [h1]

lemma onQubit_herm {n : ℕ} (q : Qubit n) (A : Op Bool) (hA : A.IsHermitian) :
    (onQubit q A).IsHermitian := by
  ext u v
  simp only [onQubit, Matrix.conjTranspose_apply]
  by_cases h : ∀ r, r ≠ q → u r = v r
  · have h' : ∀ r, r ≠ q → v r = u r := fun r hr => (h r hr).symm
    rw [if_pos h', if_pos h]
    have := congrFun (congrFun hA (u q)) (v q)
    simpa [Matrix.conjTranspose_apply] using this
  · have h' : ¬ ∀ r, r ≠ q → v r = u r := fun h2 => h (fun r hr => (h2 r hr).symm)
    rw [if_neg h', if_neg h, star_zero]

lemma number_herm {n : ℕ} (q : Qubit n) : (number q).IsHermitian := by
  apply onQubit_herm
  ext i j
  simp [outer, ket, Matrix.conjTranspose_apply]
  split_ifs <;> simp

lemma herm_real_smul {a : Type} (c : ℝ) (M : Op a) (hM : M.IsHermitian) :
    ((c : ℂ) • M).IsHermitian := by
  unfold Matrix.IsHermitian at *
  rw [Matrix.conjTranspose_smul, hM]; simp

lemma herm_list_sum {a : Type} (l : List (Op a)) (h : ∀ M ∈ l, M.IsHermitian) :
    l.sum.IsHermitian := by
  induction l with
  | nil => simp
  | cons M t ih =>
    rw [List.sum_cons]
    exact (h M (by simp)).add (ih (fun N hN => h N (by simp [hN])))

lemma hamiltonian_herm (n : ℕ) (Ω : ℝ) : (hamiltonian n Ω).IsHermitian := by
  unfold hamiltonian
  apply herm_list_sum
  intro M hM
  simp only [List.mem_map] at hM
  obtain ⟨j, -, rfl⟩ := hM
  apply herm_list_sum
  intro N hN
  simp only [List.mem_map] at hN
  obtain ⟨t, -, rfl⟩ := hN
  unfold interaction
  apply herm_real_smul
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]

lemma pinning_herm (n : ℕ) (Δ : ℝ) : (pinning n Δ).IsHermitian := by
  unfold pinning
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  have := herm_real_smul (Δ * pinningWeight q) (number q) (number_herm q)
  push_cast at this
  exact this

lemma physical_herm (n : ℕ) (Ω Δ : ℝ) : (physicalHamiltonian n Ω Δ).IsHermitian :=
  (hamiltonian_herm n Ω).add (pinning_herm n Δ)

lemma sectorMatrix_herm (n : ℕ) (D : Database n) (A : Op (Basis n)) (hA : A.IsHermitian) :
    (sectorMatrix n D A).IsHermitian := by
  ext i j
  simp only [sectorMatrix, Matrix.conjTranspose_apply]
  have := congrFun (congrFun hA (assemble n i.1 i.2 D)) (assemble n j.1 j.2 D)
  simpa [Matrix.conjTranspose_apply] using this

lemma sector_herm (n : ℕ) (Ω Δ : ℝ) (D : Database n) :
    (sectorHamiltonian n Ω Δ D).IsHermitian :=
  sectorMatrix_herm n D _ (physical_herm n Ω Δ)


lemma inputEncoding_iso (n : ℕ) : (inputEncoding n)ᴴ * inputEncoding n = 1 := by
  classical
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, inputEncoding, encodingMatrix,
    apply_ite star, star_one, star_zero, mul_ite, ite_mul, one_mul, zero_mul, mul_one, mul_zero,
    Fintype.sum_prod_type, Matrix.one_apply]
  rw [Finset.sum_eq_single (portEncoding n i.1)]
  · rw [Finset.sum_eq_single i.2]
    · by_cases h : i = j
      · subst h; simp
      · rw [if_neg h]
        have : ¬ (portEncoding n i.1 = portEncoding n j.1 ∧ i.2 = j.2) := by
          rintro ⟨h1, h2⟩; exact h (Prod.ext ((portEncoding_inj n) h1) h2)
        split_ifs <;> simp_all
    · intro b _ hb; split_ifs <;> simp_all
    · simp
  · intro p _ hp
    refine Finset.sum_eq_zero (fun b _ => ?_)
    split_ifs <;> simp_all
  · simp

lemma evolve_unitary {a : Type} [Fintype a] [DecidableEq a] (H : Op a) (hH : H.IsHermitian) (t : ℝ) :
    (evolve H t)ᴴ * evolve H t = 1 := by
  unfold evolve
  rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH]
  rw [← Matrix.exp_add_of_commute]
  · rw [← add_smul]
    have : star (-(t:ℂ) * Complex.I) + (-(t:ℂ) * Complex.I) = 0 := by
      simp [Complex.ext_iff]
    rw [this, zero_smul, NormedSpace.exp_zero]
  · exact (Commute.refl H).smul_left _ |>.smul_right _

end ScalablePassiveQRAM.Device.ThermChan

open ScalablePassiveQRAM.Device
local instance thChan2Decidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance thChan2DecidableEq (a : Type) : DecidableEq a := Classical.decEq a

theorem solution (n : ℕ) (Ω Δ : ℝ) (D : Database n) :
    ∃ N : WildeQIT.QChannel (Logical n × AuxBasis n) (Logical n × AuxBasis n),
      ∀ X, thermalQuery n Ω Δ D X = N.apply X := by
  have h1 := ThermChan.isCh_extend (r := Logical n) (prepareCarrier n)
    (@ThermChan.isCh_replace _ _ (interfacesDecidableEq _) _ _)
  have h2 := ThermChan.isCh_comp _ _ h1 (ThermChan.isCh_conjugate _ (ThermChan.inputEncoding_iso n))
  have h3 := ThermChan.isCh_comp _ _ h2 (ThermChan.isCh_conjugate _
    (ThermChan.evolve_unitary _ (ThermChan.sector_herm n Ω Δ D) (Real.pi / Ω)))
  have h4 := ThermChan.isCh_comp _ _ h3 (ThermChan.isCh_decode n (r := AuxBasis n))
  have h5 := ThermChan.isCh_comp _ _ h4 (ThermChan.isCh_extend (r := Logical n) (resetCarriers n)
    (@ThermChan.isCh_replace _ _ (interfacesDecidableEq _) _ _))
  obtain ⟨N, hN⟩ := h5
  refine ⟨N, fun X => ?_⟩
  rw [← hN X]
  rfl
