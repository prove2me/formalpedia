-- Prove2me | solution 1 for ChoiAlmostIID.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:07:45.087682+00:00
-- url     : https://prove2.me/submissions/8c06fc42-283f-48e0-b927-f62b628a737c

import Mathlib
import Definitions.hex_c0.hex_27.Def_ChoiAlmostIID_QECC

open Matrix Filter Topology
open scoped ComplexOrder ENNReal InnerProductSpace

open ChoiAlmostIID

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace C2

variable {X M : Type} [Fintype X] [DecidableEq X] [Fintype M] [DecidableEq M]

/-- The vector `E U |m0⟩`. -/
noncomputable def yhat (U : Matrix X M ℂ) (m0 : M) : Matrix X X ℂ →ₗ[ℂ] EuclideanSpace ℂ X where
  toFun E := WithLp.toLp 2 (fun x => (E * U) x m0)
  map_add' E F := by
    ext x
    simp [Matrix.add_mul]
  map_smul' c E := by
    ext x
    simp [Matrix.smul_mul]

lemma inner_yhat (U : Matrix X M ℂ) (m0 : M) (E F : Matrix X X ℂ) :
    ⟪yhat U m0 E, yhat U m0 F⟫_ℂ = (Uᴴ * Eᴴ * F * U) m0 m0 := by
  show ⟪WithLp.toLp 2 (fun x => (E * U) x m0), WithLp.toLp 2 (fun x => (F * U) x m0)⟫_ℂ = _
  rw [EuclideanSpace.inner_toLp_toLp]
  have : Uᴴ * Eᴴ * F * U = (E * U)ᴴ * (F * U) := by
    rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  rw [this, Matrix.mul_apply]
  simp only [dotProduct, Pi.star_apply, Matrix.conjTranspose_apply]
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

/-- From the Knill-Laflamme conditions: an orthonormal family of errors spanning the code
images of all errors in `V`. -/
lemma kl_family (U : Matrix X M ℂ) (hU : Uᴴ * U = 1) (m0 : M)
    (V : Submodule ℂ (Matrix X X ℂ))
    (hKL : ∀ E ∈ V, ∀ F ∈ V, ∃ c : ℂ, Uᴴ * Eᴴ * F * U = c • 1) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (Fs : I → Matrix X X ℂ),
      (∀ i, Fs i ∈ V) ∧
      (∀ E ∈ V, ∀ F ∈ V, Uᴴ * Eᴴ * F * U = ⟪yhat U m0 E, yhat U m0 F⟫_ℂ • 1) ∧
      (∀ i j, ⟪yhat U m0 (Fs i), yhat U m0 (Fs j)⟫_ℂ = if i = j then 1 else 0) ∧
      (∀ E ∈ V, E * U = ∑ i, ⟪yhat U m0 (Fs i), yhat U m0 E⟫_ℂ • (Fs i * U)) := by
  classical
  have hlam : ∀ E ∈ V, ∀ F ∈ V, Uᴴ * Eᴴ * F * U = ⟪yhat U m0 E, yhat U m0 F⟫_ℂ • 1 := by
    intro E hE F hF
    obtain ⟨c, hc⟩ := hKL E hE F hF
    rw [inner_yhat, hc]
    simp
  let Y : Submodule ℂ (EuclideanSpace ℂ X) := V.map (yhat U m0)
  let b := stdOrthonormalBasis ℂ Y
  have hpre : ∀ i, ∃ F ∈ V, yhat U m0 F = (b i : EuclideanSpace ℂ X) := by
    intro i
    have := (b i).2
    obtain ⟨F, hF, hFe⟩ := Submodule.mem_map.mp this
    exact ⟨F, hF, hFe⟩
  choose Fs hFsV hFs using hpre
  refine ⟨Fin (Module.finrank ℂ Y), inferInstance, inferInstance, Fs, hFsV, hlam, ?_, ?_⟩
  · intro i j
    rw [hFs, hFs, ← Submodule.coe_inner]
    exact orthonormal_iff_ite.mp b.orthonormal i j
  · intro E hE
    set c : Fin (Module.finrank ℂ Y) → ℂ := fun i => ⟪yhat U m0 (Fs i), yhat U m0 E⟫_ℂ with hc
    have hEY : yhat U m0 E ∈ Y := Submodule.mem_map_of_mem hE
    -- Parseval in `Y`
    have hpars : ⟪yhat U m0 E, yhat U m0 E⟫_ℂ = ∑ i, star (c i) * c i := by
      have h1 := b.sum_inner_mul_inner (⟨yhat U m0 E, hEY⟩ : Y) ⟨yhat U m0 E, hEY⟩
      rw [Submodule.coe_inner] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Submodule.coe_inner, Submodule.coe_inner]
      simp only [hc, hFs]
      rw [← inner_conj_symm]
      rfl
    set Z := E * U - ∑ i, c i • (Fs i * U) with hZ
    set sc : ℂ := ∑ i, star (c i) * c i with hsc
    have hEF : ∀ i, (E * U)ᴴ * (Fs i * U) = star (c i) • 1 := by
      intro i
      rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, hlam E hE (Fs i) (hFsV i)]
      congr 1
      rw [hc]
      simp only
      rw [← inner_conj_symm]
      rfl
    have hFE : ∀ i, (Fs i * U)ᴴ * (E * U) = c i • 1 := by
      intro i
      rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc]
      exact hlam (Fs i) (hFsV i) E hE
    have hFF : ∀ i j, (Fs i * U)ᴴ * (Fs j * U) = (if i = j then (1 : ℂ) else 0) • 1 := by
      intro i j
      rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, hlam (Fs i) (hFsV i) (Fs j) (hFsV j),
        hFs, hFs, ← Submodule.coe_inner, orthonormal_iff_ite.mp b.orthonormal i j]
    have hAA : (E * U)ᴴ * (E * U) = sc • 1 := by
      rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, hlam E hE E hE, hpars]
    have hAB : (E * U)ᴴ * (∑ i, c i • (Fs i * U)) = sc • 1 := by
      rw [Matrix.mul_sum]
      simp only [Matrix.mul_smul, hEF, smul_smul]
      rw [← Finset.sum_smul, hsc]
      congr 1
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hBA : (∑ i, c i • (Fs i * U))ᴴ * (E * U) = sc • 1 := by
      rw [Matrix.conjTranspose_sum, Matrix.sum_mul]
      simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, hFE, smul_smul]
      rw [← Finset.sum_smul]
    have hBB : (∑ i, c i • (Fs i * U))ᴴ * (∑ i, c i • (Fs i * U)) = sc • 1 := by
      have hexp : (∑ i, c i • (Fs i * U))ᴴ * (∑ j, c j • (Fs j * U)) =
          ∑ i, ∑ j, (star (c i) * c j) • ((Fs i * U)ᴴ * (Fs j * U)) := by
        rw [Matrix.conjTranspose_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [hexp]
      have hin : ∀ i, ∑ j, (star (c i) * c j) • ((Fs i * U)ᴴ * (Fs j * U)) =
          (star (c i) * c i) • 1 := by
        intro i
        rw [Finset.sum_eq_single i]
        · rw [hFF, if_pos rfl, one_smul]
        · intro j _ hj
          rw [hFF, if_neg (Ne.symm hj), zero_smul, smul_zero]
        · simp
      simp only [hin]
      rw [← Finset.sum_smul]
    have hZZ : Zᴴ * Z = 0 := by
      rw [hZ, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hAA, hAB,
        hBA, hBB]
      simp
    have hZ0 : Z = 0 := Matrix.conjTranspose_mul_self_eq_zero.mp hZZ
    rw [hZ] at hZ0
    exact sub_eq_zero.mp hZ0


/-- Kraus operators of a recovery channel from the Knill-Laflamme conditions. -/
lemma kl_kraus [Nonempty M] (U : Matrix X M ℂ) (hU : Uᴴ * U = 1)
    (V : Submodule ℂ (Matrix X X ℂ))
    (hKL : ∀ E ∈ V, ∀ F ∈ V, ∃ c : ℂ, Uᴴ * Eᴴ * F * U = c • 1) :
    ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (K : S → Matrix M X ℂ)
      (ξ : Matrix X X ℂ → S → ℂ),
      (∑ s, (K s)ᴴ * K s = 1) ∧ (∀ E ∈ V, ∀ s, K s * E * U = ξ E s • 1) := by
  classical
  let m0 : M := Classical.arbitrary M
  obtain ⟨I, _, _, Fs, hFsV, hlam, hON, hexp⟩ := kl_family U hU m0 V hKL
  have hFF : ∀ i j, Uᴴ * (Fs i)ᴴ * Fs j * U = (if i = j then (1 : ℂ) else 0) • 1 := by
    intro i j
    rw [hlam (Fs i) (hFsV i) (Fs j) (hFsV j), hON]
  let Pj : Matrix X X ℂ := ∑ i, Fs i * U * Uᴴ * (Fs i)ᴴ
  have hPjH : Pjᴴ = Pj := by
    simp only [Pj, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hPjPj : Pj * Pj = Pj := by
    show (∑ i, Fs i * U * Uᴴ * (Fs i)ᴴ) * (∑ j, Fs j * U * Uᴴ * (Fs j)ᴴ) =
      ∑ i, Fs i * U * Uᴴ * (Fs i)ᴴ
    rw [Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_sum, Finset.sum_eq_single i]
    · calc Fs i * U * Uᴴ * (Fs i)ᴴ * (Fs i * U * Uᴴ * (Fs i)ᴴ)
          = Fs i * U * (Uᴴ * (Fs i)ᴴ * Fs i * U) * Uᴴ * (Fs i)ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hFF, if_pos rfl, one_smul, Matrix.mul_one]
    · intro j _ hj
      calc Fs i * U * Uᴴ * (Fs i)ᴴ * (Fs j * U * Uᴴ * (Fs j)ᴴ)
          = Fs i * U * (Uᴴ * (Fs i)ᴴ * Fs j * U) * Uᴴ * (Fs j)ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hFF, if_neg (Ne.symm hj), zero_smul]; simp
    · simp
  let Q : Matrix X X ℂ := 1 - Pj
  have hQH : Qᴴ = Q := by
    simp only [Q, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPjH]
  have hQQ : Q * Qᴴ = Q := by
    rw [hQH]
    simp only [Q, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPjPj]
    abel
  have hQE : ∀ E ∈ V, Q * (E * U) = 0 := by
    intro E hE
    have h1 : Pj * (E * U) = E * U := by
      rw [hexp E hE]
      simp only [Pj, Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      rw [Finset.sum_eq_single j]
      · calc Fs j * U * Uᴴ * (Fs j)ᴴ * (Fs j * U) = Fs j * U * (Uᴴ * (Fs j)ᴴ * Fs j * U) := by
              simp only [Matrix.mul_assoc]
          _ = Fs j * U := by rw [hFF, if_pos rfl, one_smul, Matrix.mul_one]
      · intro i _ hi
        calc Fs i * U * Uᴴ * (Fs i)ᴴ * (Fs j * U) = Fs i * U * (Uᴴ * (Fs i)ᴴ * Fs j * U) := by
              simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hFF, if_neg hi, zero_smul, Matrix.mul_zero]
      · simp
    simp only [Q, Matrix.sub_mul, Matrix.one_mul, h1, sub_self]
  let K : I ⊕ X → Matrix M X ℂ := fun s => match s with
    | Sum.inl i => Uᴴ * (Fs i)ᴴ
    | Sum.inr x => Matrix.of fun m y => (if m = m0 then 1 else 0) * star (Q y x)
  let ξ : Matrix X X ℂ → I ⊕ X → ℂ := fun E s => match s with
    | Sum.inl i => ⟪yhat U m0 (Fs i), yhat U m0 E⟫_ℂ
    | Sum.inr _ => 0
  refine ⟨I ⊕ X, inferInstance, inferInstance, K, ξ, ?_, ?_⟩
  · rw [Fintype.sum_sum_type]
    have h1 : ∑ i, (K (Sum.inl i))ᴴ * K (Sum.inl i) = Pj := by
      simp only [K, Pj, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]
    have h2 : ∑ x, (K (Sum.inr x))ᴴ * K (Sum.inr x) = Q * Qᴴ := by
      ext y y'
      simp only [K, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.of_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single m0]
      · simp [star_mul']
      · intro m _ hm; simp [hm]
      · simp
    rw [h1, h2, hQQ]
    simp only [Q]
    abel
  · intro E hE s
    rcases s with i | x
    · show Uᴴ * (Fs i)ᴴ * E * U = ⟪yhat U m0 (Fs i), yhat U m0 E⟫_ℂ • 1
      exact hlam (Fs i) (hFsV i) E hE
    · show (Matrix.of fun m y => (if m = m0 then 1 else 0) * star (Q y x)) * E * U = (0 : ℂ) • 1
      rw [zero_smul]
      have hQE' := hQE E hE
      ext m j
      have h3 := congrFun (congrFun hQE' x) j
      rw [← hQH] at h3
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply] at h3
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      simp only [Matrix.of_apply, Matrix.zero_apply]
      calc ∑ y, (if m = m0 then 1 else 0) * star (Q y x) * (E * U) y j
          = (if m = m0 then 1 else 0) * ∑ y, star (Q y x) * (E * U) y j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
        _ = 0 := by
            rw [show ∑ y, star (Q y x) * (E * U) y j = 0 from by
              rw [← h3]; exact Finset.sum_congr rfl fun y _ => by rw [Matrix.mul_apply]]
            simp


section Supp

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma supported_univ (E : Matrix (ι → Fin 2) (ι → Fin 2) ℂ) : SupportedOn Finset.univ E := by
  refine ⟨fun u w => E (fun i => u ⟨i, Finset.mem_univ i⟩) (fun i => w ⟨i, Finset.mem_univ i⟩), ?_⟩
  intro x y
  simp

lemma weight_spec (E : Matrix (ι → Fin 2) (ι → Fin 2) ℂ) :
    ∃ S : Finset ι, S.card = weight E ∧ SupportedOn S E := by
  have hne : ({k | ∃ S : Finset ι, S.card = k ∧ SupportedOn S E} : Set ℕ).Nonempty :=
    ⟨_, Finset.univ, rfl, supported_univ E⟩
  exact Nat.sInf_mem hne

lemma weight_le_of_supported {E : Matrix (ι → Fin 2) (ι → Fin 2) ℂ} {S : Finset ι}
    (h : SupportedOn S E) : weight E ≤ S.card :=
  Nat.sInf_le ⟨S, rfl, h⟩

lemma supported_mono {E : Matrix (ι → Fin 2) (ι → Fin 2) ℂ} {S T : Finset ι}
    (h : SupportedOn S E) (hST : S ⊆ T) : SupportedOn T E := by
  classical
  obtain ⟨ES, hES⟩ := h
  refine ⟨fun u w => ES (fun i => u ⟨i.1, hST i.2⟩) (fun i => w ⟨i.1, hST i.2⟩) *
    (if ∀ i : T, i.1 ∉ S → u i = w i then 1 else 0), ?_⟩
  intro x y
  show E x y = ES (fun i => x i) (fun i => y i) *
      (if ∀ i : T, i.1 ∉ S → x i = y i then 1 else 0) * (if ∀ i ∉ T, x i = y i then 1 else 0)
  rw [hES x y]
  by_cases h1 : ∀ i ∉ S, x i = y i
  · have h2 : ∀ i ∉ T, x i = y i := fun i hi => h1 i (fun hS => hi (hST hS))
    have h3 : ∀ i : T, i.1 ∉ S → x i = y i := fun i hi => h1 i hi
    rw [if_pos h1, if_pos h3, if_pos h2]
    ring
  · have h4 : ¬ ((∀ i : T, i.1 ∉ S → x i = y i) ∧ ∀ i ∉ T, x i = y i) := by
      rintro ⟨h5, h6⟩
      apply h1
      intro i hi
      by_cases hiT : i ∈ T
      · exact h5 ⟨i, hiT⟩ hi
      · exact h6 i hiT
    rw [if_neg h1, mul_zero]
    by_cases h5 : ∀ i : T, i.1 ∉ S → x i = y i
    · rw [if_pos h5, mul_one, if_neg (fun h6 => h4 ⟨h5, h6⟩), mul_zero]
    · rw [if_neg h5, mul_zero, zero_mul]

lemma supported_conjTranspose {E : Matrix (ι → Fin 2) (ι → Fin 2) ℂ} {S : Finset ι}
    (h : SupportedOn S E) : SupportedOn S Eᴴ := by
  obtain ⟨ES, hES⟩ := h
  refine ⟨ESᴴ, ?_⟩
  intro x y
  rw [Matrix.conjTranspose_apply, hES y x, Matrix.conjTranspose_apply, star_mul']
  congr 1
  have : (∀ i ∉ S, y i = x i) ↔ (∀ i ∉ S, x i = y i) :=
    ⟨fun h i hi => (h i hi).symm, fun h i hi => (h i hi).symm⟩
  by_cases h1 : ∀ i ∉ S, x i = y i
  · rw [if_pos (this.mpr h1), if_pos h1, star_one]
  · rw [if_neg (fun h2 => h1 (this.mp h2)), if_neg h1, star_zero]

/-- Gluing `v` on `T` with `x` off `T`. -/
def glue (T : Finset ι) (v : T → Fin 2) (x : ι → Fin 2) : ι → Fin 2 :=
  fun i => if h : i ∈ T then v ⟨i, h⟩ else x i

lemma sum_off (T : Finset ι) (x : ι → Fin 2) (g : (ι → Fin 2) → ℂ) :
    ∑ y : ι → Fin 2, (if ∀ i ∉ T, x i = y i then (1 : ℂ) else 0) * g y =
      ∑ v : T → Fin 2, g (glue T v x) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : ι → Fin 2 => ∀ i ∉ T, x i = y i)]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter fun y : ι → Fin 2 => ¬ ∀ i ∉ T, x i = y i)
    (fun y hy => by rw [if_neg (Finset.mem_filter.mp hy).2, zero_mul]), add_zero]
  rw [Finset.sum_congr rfl (fun y hy => by rw [if_pos (Finset.mem_filter.mp hy).2, one_mul])]
  symm
  refine Finset.sum_nbij' (fun v => glue T v x) (fun (y : ι → Fin 2) => fun (i : T) => y i.1) ?_ ?_ ?_ ?_ ?_
  · intro v _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro i hi
    simp [glue, hi]
  · intro y _
    exact Finset.mem_univ _
  · intro v _
    funext i
    simp [glue, i.2]
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    funext i
    by_cases hi : i ∈ T
    · simp [glue, hi]
    · simp [glue, hi, hy i hi]
  · intro v _
    rfl

lemma supported_mul {A B : Matrix (ι → Fin 2) (ι → Fin 2) ℂ} {T : Finset ι}
    (hA : SupportedOn T A) (hB : SupportedOn T B) : SupportedOn T (A * B) := by
  classical
  obtain ⟨AT, hAT⟩ := hA
  obtain ⟨BT, hBT⟩ := hB
  refine ⟨AT * BT, ?_⟩
  intro x z
  rw [Matrix.mul_apply]
  simp only [hAT, hBT]
  have h1 : ∀ y : ι → Fin 2, AT (fun i => x i) (fun i => y i) *
      (if ∀ i ∉ T, x i = y i then (1 : ℂ) else 0) *
      (BT (fun i => y i) (fun i => z i) * (if ∀ i ∉ T, y i = z i then 1 else 0)) =
      (if ∀ i ∉ T, x i = y i then (1 : ℂ) else 0) *
        (AT (fun i => x i) (fun i => y i) * BT (fun i => y i) (fun i => z i) *
          (if ∀ i ∉ T, y i = z i then 1 else 0)) := fun y => by ring
  simp only [h1]
  rw [sum_off T x]
  have h2 : ∀ v : T → Fin 2, (fun i : T => glue T v x i) = v := by
    intro v; funext i; simp [glue, i.2]
  have h3 : ∀ v : T → Fin 2, (∀ i ∉ T, glue T v x i = z i) ↔ (∀ i ∉ T, x i = z i) := by
    intro v
    constructor
    · intro h i hi; have := h i hi; simpa [glue, hi] using this
    · intro h i hi; simp [glue, hi, h i hi]
  simp only [h2]
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hxz : ∀ i ∉ T, x i = z i
  · rw [if_pos ((h3 v).mpr hxz), if_pos hxz]
  · rw [if_neg (fun h => hxz ((h3 v).mp h)), if_neg hxz]

end Supp


/-- Knill-Laflamme conditions from the code distance. -/
lemma kl_of_distance {M : Type} [Fintype M] [DecidableEq M] (N t : ℕ)
    (U : Matrix (Fin N → Fin 2) M ℂ) (hU : IsIsometry U)
    (hd : ((2 * t + 1 : ℕ) : ℕ∞) ≤ codeDistance U) :
    ∀ E ∈ errSpace (Fin N) t, ∀ F ∈ errSpace (Fin N) t, ∃ c : ℂ, Uᴴ * Eᴴ * F * U = c • 1 := by
  classical
  have hUU : Uᴴ * U = 1 := hU
  have hgen : ∀ E F : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ, weight E ≤ t → weight F ≤ t →
      ∃ c : ℂ, Uᴴ * Eᴴ * F * U = c • 1 := by
    intro E F hE hF
    obtain ⟨S, hS, hSE⟩ := weight_spec E
    obtain ⟨S', hS', hSF⟩ := weight_spec F
    have hsupp : SupportedOn (S ∪ S') (Eᴴ * F) :=
      supported_mul (supported_conjTranspose (supported_mono hSE Finset.subset_union_left))
        (supported_mono hSF Finset.subset_union_right)
    have hw : weight (Eᴴ * F) ≤ 2 * t :=
      (weight_le_of_supported hsupp).trans ((Finset.card_union_le S S').trans (by omega))
    have hc : ∃ c : ℂ, U * Uᴴ * (Eᴴ * F) * (U * Uᴴ) = c • (U * Uᴴ) := by
      by_contra hcon
      push Not at hcon
      have h1 : codeDistance U ≤ (weight (Eᴴ * F) : ℕ∞) := iInf₂_le (Eᴴ * F) hcon
      have h2 : ((2 * t + 1 : ℕ) : ℕ∞) ≤ (weight (Eᴴ * F) : ℕ∞) := hd.trans h1
      have h3 : 2 * t + 1 ≤ weight (Eᴴ * F) := by exact_mod_cast h2
      omega
    obtain ⟨c, hc⟩ := hc
    refine ⟨c, ?_⟩
    calc Uᴴ * Eᴴ * F * U = (Uᴴ * U) * (Uᴴ * (Eᴴ * F) * U) * (Uᴴ * U) := by
          rw [hUU, Matrix.one_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Uᴴ * (U * Uᴴ * (Eᴴ * F) * (U * Uᴴ)) * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * (c • (U * Uᴴ)) * U := by rw [hc]
      _ = c • 1 := by
          rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, hUU, Matrix.one_mul, hUU]
  have hF : ∀ E : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ, weight E ≤ t →
      ∀ F ∈ errSpace (Fin N) t, ∃ c : ℂ, Uᴴ * Eᴴ * F * U = c • 1 := by
    intro E hE F hF
    induction hF using Submodule.span_induction with
    | mem G hG => exact hgen E G hE hG
    | zero => exact ⟨0, by simp⟩
    | add G1 G2 _ _ h1 h2 =>
      obtain ⟨c1, hc1⟩ := h1
      obtain ⟨c2, hc2⟩ := h2
      exact ⟨c1 + c2, by rw [Matrix.mul_add, Matrix.add_mul, hc1, hc2, add_smul]⟩
    | smul a G _ h1 =>
      obtain ⟨c1, hc1⟩ := h1
      exact ⟨a * c1, by rw [Matrix.mul_smul, Matrix.smul_mul, hc1, smul_smul]⟩
  intro E hE
  induction hE using Submodule.span_induction with
  | mem G hG => exact hF G hG
  | zero => intro F _; exact ⟨0, by simp⟩
  | add G1 G2 _ _ h1 h2 =>
    intro F hF'
    obtain ⟨c1, hc1⟩ := h1 F hF'
    obtain ⟨c2, hc2⟩ := h2 F hF'
    exact ⟨c1 + c2, by
      rw [Matrix.conjTranspose_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, hc1, hc2,
        add_smul]⟩
  | smul a G _ h1 =>
    intro F hF'
    obtain ⟨c1, hc1⟩ := h1 F hF'
    exact ⟨star a * c1, by
      rw [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, hc1,
        smul_smul]⟩

lemma rec_term {X M S : Type} [Fintype X] [DecidableEq X] [Fintype M] [DecidableEq M]
    (K : Matrix M X ℂ) (E : Matrix X X ℂ) (U : Matrix X M ℂ) (ψ : M → ℂ) (c : ℂ)
    (h : K * E * U = c • 1) :
    K * (E * U * ketBra ψ ψ * Uᴴ * Eᴴ) * Kᴴ = (c * star c) • ketBra ψ ψ := by
  calc K * (E * U * ketBra ψ ψ * Uᴴ * Eᴴ) * Kᴴ = (K * E * U) * ketBra ψ ψ * (K * E * U)ᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (c * star c) • ketBra ψ ψ := by
        rw [h, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.one_mul,
          Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_comm]

end C2

/-- Lemma 4, Eqs. (C8)-(C10), p. 38 (Stinespring dilation of the recovery channel): if
`U : ℋ_M → (ℂ²)^{⊗N}` is the encoding isometry of a code with distance `d ≥ 2t + 1`, there are a
Hilbert space `ℋ_S`, an isometry `R̂ : ℋ_N → ℋ_M ⊗ ℋ_S` and vectors `|ξ_E⟩ ∈ ℋ_S` with
`R̂ E U = 1_M ⊗ |ξ_E⟩` for every `E ∈ ℰ^{(N)}_t`; consequently `ℛ(·) = Tr_S(R̂(·)R̂†)` is a recovery
channel for all `t`-qubit errors. -/
theorem solution {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] (N t : ℕ)
    (U : Matrix (Fin N → Fin 2) M ℂ) (hU : IsIsometry U)
    (hd : ((2 * t + 1 : ℕ) : ℕ∞) ≤ codeDistance U) :
    ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (Rh : Matrix (M × S) (Fin N → Fin 2) ℂ)
      (ξ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ → S → ℂ),
      IsIsometry Rh ∧
      (∀ E ∈ errSpace (Fin N) t, Rh * E * U = idTensorKet (ξ E)) ∧
      IsCPTP (fun X : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ =>
        WildeQIT.partialTraceRight (Rh * X * Rhᴴ : Matrix (M × S) (M × S) ℂ)) ∧
      IsRecovery (fun X : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ =>
        WildeQIT.partialTraceRight (Rh * X * Rhᴴ : Matrix (M × S) (M × S) ℂ)) U
        (errSpace (Fin N) t : Set (Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ)) := by
  classical
  obtain ⟨S, _, _, K, ξ, hK, hKE⟩ :=
    C2.kl_kraus U hU (errSpace (Fin N) t) (C2.kl_of_distance N t U hU hd)
  let Rh : Matrix (M × S) (Fin N → Fin 2) ℂ := Matrix.of fun p y => K p.2 p.1 y
  have hRec : ∀ X : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ,
      WildeQIT.partialTraceRight (Rh * X * Rhᴴ : Matrix (M × S) (M × S) ℂ) =
        ∑ s, K s * X * (K s)ᴴ := by
    intro X
    ext m m'
    simp only [WildeQIT.partialTraceRight, Matrix.of_apply, Matrix.sum_apply]
    rfl
  refine ⟨S, inferInstance, inferInstance, Rh, ξ, ?_, ?_, ?_, ?_⟩
  · show Rhᴴ * Rh = 1
    rw [← hK]
    ext y y'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply, Rh, Matrix.of_apply]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  · intro E hE
    ext ⟨m, s⟩ j
    have h := congrFun (congrFun (hKE E hE s) m) j
    show (K s * E * U) m j = _
    rw [h]
    simp only [idTensorKet, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
  · refine ⟨{ ι := S, K := K, complete := hK }, fun X => ?_⟩
    beta_reduce
    rw [hRec]
    rfl
  · intro E hE
    refine ⟨∑ s, ξ E s * star (ξ E s), fun ψ hψ => ?_⟩
    beta_reduce
    rw [hRec]
    simp only [Finset.sum_smul]
    exact Finset.sum_congr rfl fun s _ =>
      C2.rec_term (S := S) (K s) E U ψ (ξ E s) (hKE E hE s)
