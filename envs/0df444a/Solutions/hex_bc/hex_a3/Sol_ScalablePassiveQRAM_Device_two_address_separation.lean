-- Prove2me | solution 1 for ScalablePassiveQRAM.Device.two_address_separation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:07:01.826023+00:00
-- url     : https://prove2.me/submissions/6fff3b33-4d84-41c9-9e01-5f1cac6f8631

import Theorems.hex_93.hex_5a.Thm_ScalablePassiveQRAM_Device_branch_separation
import Theorems.hex_f6.hex_ae.Thm_ScalablePassiveQRAM_Device_parameter_bounds
import Theorems.hex_55.hex_2c.Thm_ScalablePassiveQRAM_Device_valid_states
import Theorems.hex_90.hex_77.Thm_ScalablePassiveQRAM_Device_unique_predecessor
import Mathlib
open scoped BigOperators Matrix
set_option synthInstance.maxSize 10000
noncomputable section
namespace ScalablePassiveQRAM.Device
local instance BTDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance BTDecidableEq (a : Type) : DecidableEq a := Classical.decEq a

theorem BT_ket_apply {a : Type} [inst : DecidableEq a] (x y : a) :
    @ket a inst x y = if y = x then 1 else 0 := by
  unfold ket; split_ifs <;> simp_all

theorem BT_mulVec_ket {α : Type} [Fintype α] [DecidableEq α] (M : Matrix α α ℂ) (c y : α) :
    (M *ᵥ ket c) y = M y c := by
  simp [Matrix.mulVec, dotProduct, BT_ket_apply]

abbrev BTIdx (n : ℕ) (x y : Address n) := (Path n × Bool) × OutsideBasis n x y

def BTuo (n : ℕ) (D : Database n) (x y : Address n) (o : OutsideBasis n x y) : Basis n :=
  assemble n (fun _ => false) (outsideConfig n x y o) D

def BTcfg (n : ℕ) (D : Database n) (x y z : Address n) (k : BTIdx n x y) : Basis n :=
  assemble n (pairConfig n D x y z k.1.1 k.1.2 k.2).1 (pairConfig n D x y z k.1.1 k.1.2 k.2).2 D

theorem BT_assemble_inj {n : ℕ} {D : Database n} {p p' : PortBasis n} {a a' : AuxBasis n}
    (h : assemble n p a D = assemble n p' a' D) : p = p' ∧ a = a' := by
  constructor
  · funext q; exact congrFun h (.inl q)
  · funext q; exact congrFun h (.inr (.inl q))

theorem BT_V_apply {n : ℕ} (D : Database n) (x y z : Address n) (i : Sector n) (k : BTIdx n x y) :
    pairEmbedding n D x y z i k = if assemble n i.1 i.2 D = BTcfg n D x y z k then 1 else 0 := by
  unfold pairEmbedding BTcfg
  have : i = pairConfig n D x y z k.1.1 k.1.2 k.2 ↔ assemble n i.1 i.2 D =
      assemble n (pairConfig n D x y z k.1.1 k.1.2 k.2).1 (pairConfig n D x y z k.1.1 k.1.2 k.2).2 D := by
    constructor
    · intro h; rw [h]
    · intro h; obtain ⟨h1, h2⟩ := BT_assemble_inj h; exact Prod.ext h1 h2
  exact if_congr this rfl rfl

theorem BT_intertwine {n : ℕ} (D : Database n) (x y z : Address n) (A : Op (Basis n))
    (M : Op (BTIdx n x y))
    (h : ∀ k, A *ᵥ ket (BTcfg n D x y z k) = ∑ k', M k' k • ket (BTcfg n D x y z k')) :
    sectorMatrix n D A * pairEmbedding n D x y z = pairEmbedding n D x y z * M := by
  ext i k
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [BT_V_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
  have e1 : ∑ i' : Sector n, (if assemble n i'.1 i'.2 D = BTcfg n D x y z k then
      sectorMatrix n D A i i' else 0) = A (assemble n i.1 i.2 D) (BTcfg n D x y z k) := by
    rw [Finset.sum_eq_single ((pairConfig n D x y z k.1.1 k.1.2 k.2).1,
      (pairConfig n D x y z k.1.1 k.1.2 k.2).2)]
    · rw [if_pos (by rfl)]; rfl
    · intro i' _ hi'
      rw [if_neg]; intro h; apply hi'
      obtain ⟨h1, h2⟩ := BT_assemble_inj h; exact Prod.ext h1 h2
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [e1]
  have := congrFun (h k) (assemble n i.1 i.2 D)
  rw [BT_mulVec_ket, Finset.sum_apply] at this
  rw [this]
  apply Finset.sum_congr rfl
  intro k' _
  simp only [Pi.smul_apply, BT_ket_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

theorem BT_hist_vac {n : ℕ} (hn : 1 ≤ n) (z : Address n) (b : Bool) (D : Database n) (j : ℕ)
    (hj : j ≤ length n) (a : Auxiliary n) (ha : (.inr (.inl a) : Qubit n) ∉ footprint n z) :
    historyConfig n j z b D (.inr (.inl a)) = false := by
  obtain ⟨⟨s, hcar⟩, hsw, _, _⟩ := (valid_states n hn z b D).1 j hj
  rcases a with ⟨k, v, c⟩ | ⟨d, v, r, c⟩
  · rw [hcar]
    have : ¬ v = fun i => bits n z i.val := by
      intro h; apply ha; unfold footprint; simp [h]
    simp [this]
  · rw [hsw]
    have : ¬ v = fun i => bits n z i.val := by
      intro h; apply ha; unfold footprint; simp [h]
    simp [switchContents, this]

theorem BT_C1 {n : ℕ} (hn : 1 ≤ n) (D : Database n) (x y z : Address n)
    (hz : ∀ q, q ∈ footprint n z → q ∈ footprint n x ∪ footprint n y)
    (j : Path n) (b : Bool) (o : OutsideBasis n x y) :
    (fun q => if (∃ p, q = Sum.inl p) ∨ q ∈ footprint n z then
        historyConfig n j z b (fun a => BTuo n D x y o (memoryQ n a)) q else BTuo n D x y o q) =
      BTcfg n D x y z ((j, b), o) := by
  funext q
  rcases q with p | (a | m)
  · rw [if_pos (Or.inl ⟨p, rfl⟩)]; rfl
  · by_cases hf : (.inr (.inl a) : Qubit n) ∈ footprint n z
    · rw [if_pos (Or.inr hf)]
      have hxy := hz _ hf
      simp only [BTcfg, pairConfig, assemble]
      rw [dif_neg (not_not.2 hxy)]; rfl
    · have hnp : ¬ ((∃ p, (.inr (.inl a) : Qubit n) = Sum.inl p) ∨ (.inr (.inl a) : Qubit n) ∈ footprint n z) := by
        rintro (⟨p, hp⟩ | h)
        · simp at hp
        · exact hf h
      rw [if_neg hnp]
      simp only [BTcfg, pairConfig, assemble, BTuo, outsideConfig]
      by_cases hxy : (.inr (.inl a) : Qubit n) ∈ footprint n x ∪ footprint n y
      · rw [dif_neg (not_not.2 hxy), dif_neg (by simp only [Set.mem_setOf_eq, not_not]; exact hxy)]
        exact (BT_hist_vac hn z b D j (by omega) a hf).symm
      · rw [dif_pos hxy, dif_pos (by simp only [Set.mem_setOf_eq]; exact hxy)]
  · have hnp : ¬ ((∃ p, (.inr (.inr m) : Qubit n) = Sum.inl p) ∨ (.inr (.inr m) : Qubit n) ∈ footprint n z) := by
      rintro (⟨p, hp⟩ | h)
      · simp at hp
      · unfold footprint at h; simp at h
    rw [if_neg hnp]; rfl

theorem BT_fp_aux {n : ℕ} {z : Address n} {q : Qubit n} (h : q ∈ footprint n z) :
    ∃ a : Auxiliary n, q = .inr (.inl a) := by
  rcases q with p | (a | m)
  · unfold footprint at h; simp at h
  · exact ⟨a, rfl⟩
  · unfold footprint at h; simp at h

theorem BT_uo_vac {n : ℕ} (D : Database n) (x y : Address n) (o : OutsideBasis n x y)
    (q : Qubit n) (hq : q ∈ footprint n x ∪ footprint n y) : BTuo n D x y o q = false := by
  obtain ⟨a, rfl⟩ : ∃ a : Auxiliary n, q = .inr (.inl a) := by
    rcases Finset.mem_union.1 hq with h | h <;> exact BT_fp_aux h
  simp only [BTuo, assemble, outsideConfig]
  rw [dif_neg (by simp only [Set.mem_setOf_eq, not_not]; exact hq)]

theorem BT_uo_inj {n : ℕ} (D : Database n) (x y : Address n) :
    Function.Injective (BTuo n D x y) := by
  intro o o' h
  funext q
  have := congrFun h (.inr (.inl q.1))
  simp only [BTuo, assemble, outsideConfig] at this
  rwa [dif_pos (by simpa using q.2), dif_pos (by simpa using q.2)] at this

theorem BT_v_eq {n : ℕ} (D : Database n) (x y : Address n) (v : Basis n)
    (hv : ∀ q ∈ footprint n x ∪ footprint n y, v q = false) (hp : ∀ q : Ports n, v (.inl q) = false)
    (hm : ∀ a, v (memoryQ n a) = D a) :
    v = BTuo n D x y (fun q => v (.inr (.inl q.1))) := by
  funext q
  rcases q with p | (a | m)
  · exact hp p
  · simp only [BTuo, assemble, outsideConfig]
    by_cases ha : (.inr (.inl a) : Qubit n) ∈ footprint n x ∪ footprint n y
    · rw [dif_neg (by simp only [Set.mem_setOf_eq, not_not]; exact ha)]; exact hv _ ha
    · rw [dif_pos (by simp only [Set.mem_setOf_eq]; exact ha)]
  · exact hm m

theorem BT_sum_reindex {n : ℕ} {β : Type} [AddCommMonoid β] (D : Database n) (x y : Address n)
    (f : Basis n → β) (hf : ∀ v, f v ≠ 0 → ∃ o, v = BTuo n D x y o) :
    ∑ v, f v = ∑ o, f (BTuo n D x y o) := by
  rw [← Finset.sum_image (fun a _ b _ h => BT_uo_inj D x y h)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro v _ hv
  by_contra h
  obtain ⟨o, rfl⟩ := hf v h
  exact hv (Finset.mem_image_of_mem _ (Finset.mem_univ _))

theorem BT_onQubit_apply {n : ℕ} (q : Qubit n) (o i : Bool) [inst : DecidableEq Bool] (a c : Basis n) :
    onQubit q (outer (@ket Bool inst o) (@ket Bool inst i)) a c =
      if (∀ r, r ≠ q → a r = c r) ∧ a q = o ∧ c q = i then 1 else 0 := by
  unfold onQubit outer
  simp only [BT_ket_apply]
  split_ifs <;> simp_all

theorem BT_pinning_apply {n : ℕ} (Δ : ℝ) (a c : Basis n) :
    pinning n Δ a c = if a = c then ∑ q, (if c q then ((Δ * pinningWeight q : ℝ) : ℂ) else 0) else 0 := by
  unfold pinning
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, number, BT_onQubit_apply]
  by_cases hac : a = c
  · subst hac
    rw [if_pos rfl]
    apply Finset.sum_congr rfl
    intro q _
    cases hq : a q <;> simp [hq]
  · rw [if_neg hac]
    apply Finset.sum_eq_zero
    intro q _
    rw [if_neg, mul_zero]
    rintro ⟨h1, h2, h3⟩
    apply hac; funext r
    by_cases hr : r = q
    · subst hr; rw [h2, h3]
    · exact h1 r hr

theorem BT_ham_herm {n : ℕ} (Ω : ℝ) : (hamiltonian n Ω).conjTranspose = hamiltonian n Ω := by
  unfold hamiltonian
  rw [Matrix.conjTranspose_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  simp only [Function.comp_apply]
  rw [Matrix.conjTranspose_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_apply, interaction, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_conjTranspose, Complex.star_def, Complex.conj_ofReal]
  rw [add_comm]

theorem BT_ham_star {n : ℕ} (Ω : ℝ) (a c : Basis n) : star (hamiltonian n Ω a c) = hamiltonian n Ω c a := by
  conv_rhs => rw [← BT_ham_herm Ω]
  rfl

theorem BT_outer_ket {α : Type} [inst : DecidableEq α] (a b j' j : α) :
    outer (@ket α inst a) (@ket α inst b) j' j = if j' = a ∧ j = b then 1 else 0 := by
  unfold outer; simp only [BT_ket_apply]; split_ifs <;> simp_all

theorem BT_pathH_apply (L : ℕ) (Ω : ℝ) (j' j : Fin (L+1)) :
    pathHamiltonian L Ω j' j =
      (if j'.val = j.val + 1 then ((Ω / 2 * Real.sqrt (((j.val+1 : ℕ) : ℝ) * ((L - j.val : ℕ) : ℝ)) : ℝ) : ℂ)
        else 0) +
      (if j.val = j'.val + 1 then ((Ω / 2 * Real.sqrt (((j'.val+1 : ℕ) : ℝ) * ((L - j'.val : ℕ) : ℝ)) : ℝ) : ℂ)
        else 0) := by
  unfold pathHamiltonian
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, Matrix.add_apply, BT_outer_ket, smul_eq_mul, mul_add, mul_ite, mul_one,
    mul_zero, Finset.sum_add_distrib]
  congr 1
  · by_cases h : j'.val = j.val + 1
    · have hlt : j.val < L := by have := j'.2; omega
      rw [if_pos h, Finset.sum_eq_single ⟨j.val, hlt⟩]
      · rw [if_pos ⟨Fin.ext h, Fin.ext rfl⟩]
      · intro i _ hi
        rw [if_neg]; rintro ⟨_, hj⟩; apply hi; ext; simp only [Fin.ext_iff] at hj; simp; omega
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro i _
      rw [if_neg]; rintro ⟨h1, h2⟩; apply h; simp [Fin.ext_iff] at h1 h2; omega
  · by_cases h : j.val = j'.val + 1
    · have hlt : j'.val < L := by have := j.2; omega
      rw [if_pos h, Finset.sum_eq_single ⟨j'.val, hlt⟩]
      · rw [if_pos ⟨Fin.ext rfl, Fin.ext h⟩]
      · intro i _ hi
        rw [if_neg]; rintro ⟨hj, _⟩; apply hi; ext; simp only [Fin.ext_iff] at hj; simp; omega
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro i _
      rw [if_neg]; rintro ⟨h1, h2⟩; apply h; simp [Fin.ext_iff] at h1 h2; omega

theorem BT_C1n {n : ℕ} (hn : 1 ≤ n) (D : Database n) (x y z : Address n)
    (hz : ∀ q, q ∈ footprint n z → q ∈ footprint n x ∪ footprint n y)
    (j : ℕ) (hj : j < length n + 1) (b : Bool) (o : OutsideBasis n x y) :
    (fun q => if (∃ p, q = Sum.inl p) ∨ q ∈ footprint n z then
        historyConfig n j z b (fun a => BTuo n D x y o (memoryQ n a)) q else BTuo n D x y o q) =
      BTcfg n D x y z ((⟨j, hj⟩, b), o) :=
  BT_C1 hn D x y z hz ⟨j, hj⟩ b o

theorem BT_sum_path {n : ℕ} (x y : Address n) {M : Type} [AddCommMonoid M] (F : BTIdx n x y → M)
    (b : Bool) (o : OutsideBasis n x y) :
    ∑ k' : BTIdx n x y, (if k'.1.2 = b ∧ k'.2 = o then F k' else 0) = ∑ j', F ((j', b), o) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j' _
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single o]
    · simp
    · intro o' _ ho'; simp [ho']
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b' _ hb'; apply Finset.sum_eq_zero; intro o' _; simp [hb']
  · intro h; exact absurd (Finset.mem_univ _) h

theorem BT_sum_out {n : ℕ} (x y : Address n) {M : Type} [AddCommMonoid M]
    (F : BTIdx n x y → M) (jb : Path n × Bool) :
    ∑ k' : BTIdx n x y, (if k'.1 = jb then F k' else 0) = ∑ o', F (jb, o') := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single jb]
  · simp
  · intro jb' _ hjb; apply Finset.sum_eq_zero; intro o' _; simp [hjb]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem BT_col_H {n : ℕ} (hn : 1 ≤ n) (Ω Δ : ℝ) (D : Database n) (x y z w : Address n)
    (hzsub : ∀ q, q ∈ footprint n z → q ∈ footprint n x ∪ footprint n y)
    (hwsub : ∀ q, q ∈ footprint n w → q ∈ footprint n x ∪ footprint n y)
    (hzw : ∀ q, q ∈ footprint n x ∪ footprint n y → q ∈ footprint n z ∨ q ∈ footprint n w)
    (k : BTIdx n x y) :
    hamiltonian n Ω *ᵥ ket (BTcfg n D x y z k) =
      ∑ k', pairGenerator n Ω D x y k' k • ket (BTcfg n D x y z k') := by
  obtain ⟨⟨j, b⟩, o⟩ := k
  have hu : ∀ q ∈ footprint n z, BTuo n D x y o q = false := fun q hq => BT_uo_vac D x y o q (hzsub q hq)
  have huw : ∀ q ∈ footprint n w, BTuo n D x y o q = false := fun q hq => BT_uo_vac D x y o q (hwsub q hq)
  have hp : ∀ q : Ports n, BTuo n D x y o (.inl q) = false := fun q => rfl
  obtain ⟨h1, h2, -⟩ := branch_separation n hn Ω Δ z b (BTuo n D x y o) hu hp j.val (by omega)
  have h2w := (branch_separation n hn Ω Δ w b (BTuo n D x y o) huw hp 0 (Nat.zero_le _)).2.1
  beta_reduce at h1 h2
  rw [BT_C1 hn D x y z hzsub j b o] at h1
  rw [h1]
  rw [BT_sum_reindex D x y]
  swap
  · intro v hv
    have hne : hamiltonian n Ω v (BTuo n D x y o) ≠ 0 := fun h => hv (by rw [h, zero_smul])
    obtain ⟨hvz, hvp, hvm⟩ := h2 v hne
    obtain ⟨hvw, -, -⟩ := h2w v hne
    refine ⟨_, BT_v_eq D x y v (fun q hq => ?_) hvp (fun a => hvm a)⟩
    rcases hzw q hq with h | h
    · exact hvz q h
    · exact hvw q h
  simp only [BT_C1 hn D x y z hzsub j b]
  unfold pairGenerator
  simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul]
  rw [BT_sum_path x y (fun k' => pathHamiltonian (length n) Ω k'.1.1 j • ket (BTcfg n D x y z k')) b o]
  rw [BT_sum_out x y (fun k' => outsideH n Ω D x y k'.2 o • ket (BTcfg n D x y z k')) (j, b)]
  congr 1
  · simp only [BT_pathH_apply, add_smul, ite_smul, zero_smul, Finset.sum_add_distrib]
    congr 1
    · by_cases hjl : j.val < length n
      · rw [if_pos hjl, BT_C1n hn D x y z hzsub (j.val + 1) (by omega) b o,
          Finset.sum_eq_single ⟨j.val + 1, by omega⟩]
        · rw [if_pos rfl]; rfl
        · intro j' _ hj'; rw [if_neg]; intro h; exact hj' (Fin.ext h)
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hjl]; symm
        apply Finset.sum_eq_zero; intro j' _
        rw [if_neg]; intro h; have := j'.2; omega
    · by_cases hj0 : 0 < j.val
      · rw [if_pos hj0, BT_C1n hn D x y z hzsub (j.val - 1) (by omega) b o,
          Finset.sum_eq_single ⟨j.val - 1, by omega⟩]
        · rw [if_pos (by simp; omega)]
          congr 2
        · intro j' _ hj'; rw [if_neg]; intro h; apply hj'; exact Fin.ext (by simp; omega)
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hj0]; symm
        apply Finset.sum_eq_zero; intro j' _
        rw [if_neg]; omega

theorem BT_oc_pos {n : ℕ} (x y : Address n) (o : OutsideBasis n x y) (q : Outside n x y) :
    outsideConfig n x y o q.1 = o q := by
  simp only [outsideConfig]; rw [dif_pos (by simpa using q.2)]

theorem BT_oc_neg {n : ℕ} (x y : Address n) (o : OutsideBasis n x y) (a : Auxiliary n)
    (ha : (Sum.inr (Sum.inl a) : Qubit n) ∈ footprint n x ∪ footprint n y) :
    outsideConfig n x y o a = false := by
  simp only [outsideConfig]; rw [dif_neg (by simp only [Set.mem_setOf_eq, not_not]; exact ha)]

theorem BT_uo_aux {n : ℕ} (D : Database n) (x y : Address n) (o : OutsideBasis n x y) (a : Auxiliary n) :
    BTuo n D x y o (.inr (.inl a)) = outsideConfig n x y o a := rfl

theorem BT_P_diag {n : ℕ} (Δ : ℝ) (D : Database n) (x y : Address n) (o : OutsideBasis n x y) :
    pinning n Δ (BTuo n D x y o) (BTuo n D x y o) = outsideP n Δ x y o o := by
  rw [BT_pinning_apply, if_pos rfl]
  unfold outsideP
  rw [if_pos rfl]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hports : ∑ p : Ports n, (if BTuo n D x y o (Sum.inl p) then
      ((Δ * pinningWeight (Sum.inl p : Qubit n) : ℝ) : ℂ) else 0) = 0 := by
    apply Finset.sum_eq_zero; intro p _; rfl
  have hmem : ∑ a : Address n, (if BTuo n D x y o (Sum.inr (Sum.inr a)) then
      ((Δ * pinningWeight (Sum.inr (Sum.inr a) : Qubit n) : ℝ) : ℂ) else 0) = 0 := by
    apply Finset.sum_eq_zero; intro a _; simp [pinningWeight]
  rw [hports, hmem, zero_add, add_zero]
  set f : Auxiliary n → ℂ := fun a => if outsideConfig n x y o a then
    ((Δ * pinningWeight (Sum.inr (Sum.inl a) : Qubit n) : ℝ) : ℂ) else 0 with hf
  have e1 : ∀ q : Outside n x y, (if o q then (Δ * pinningWeight (Sum.inr (Sum.inl q.val) : Qubit n) : ℂ)
      else 0) = f q.val := by
    intro q
    simp only [hf, BT_oc_pos]
    push_cast; rfl
  rw [Finset.sum_congr rfl (fun q _ => e1 q)]
  rw [← Finset.sum_subtype (Finset.univ.filter fun a : Auxiliary n =>
    (Sum.inr (Sum.inl a) : Qubit n) ∉ footprint n x ∪ footprint n y) (by intro a; simp) f]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  simp only [BT_uo_aux]
  by_cases ha : (Sum.inr (Sum.inl a) : Qubit n) ∈ footprint n x ∪ footprint n y
  · simp [ha, BT_oc_neg x y o a ha]
  · simp [ha, hf]

theorem BT_col_P {n : ℕ} (hn : 1 ≤ n) (Ω Δ : ℝ) (D : Database n) (x y z : Address n)
    (hzsub : ∀ q, q ∈ footprint n z → q ∈ footprint n x ∪ footprint n y)
    (k : BTIdx n x y) :
    pinning n Δ *ᵥ ket (BTcfg n D x y z k) =
      ∑ k', pairPinning n Δ x y k' k • ket (BTcfg n D x y z k') := by
  obtain ⟨⟨j, b⟩, o⟩ := k
  have hu : ∀ q ∈ footprint n z, BTuo n D x y o q = false := fun q hq => BT_uo_vac D x y o q (hzsub q hq)
  have hp : ∀ q : Ports n, BTuo n D x y o (.inl q) = false := fun q => rfl
  obtain ⟨-, -, h3⟩ := branch_separation n hn Ω Δ z b (BTuo n D x y o) hu hp j.val (by omega)
  beta_reduce at h3
  rw [BT_C1 hn D x y z hzsub j b o] at h3
  rw [h3]
  unfold pairPinning
  simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  rw [BT_sum_out x y (fun k' => outsideP n Δ x y k'.2 o • ket (BTcfg n D x y z k')) (j, b)]
  rw [Finset.sum_eq_single o]
  · rw [BT_P_diag]; push_cast; rfl
  · intro o' _ ho'; simp only [outsideP]; rw [if_neg ho', zero_smul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem BT_history_eq (n j : ℕ) (x : Address n) (b : Bool) (D : Database n) :
    history n j x b D = ket (historyConfig n j x b D) := by
  funext y; unfold history; simp only [BT_ket_apply]

theorem BT_ket_inj {α : Type} [DecidableEq α] {a c : α} (h : (ket a : Vector α) = ket c) : a = c := by
  have := congrFun h a
  simp only [BT_ket_apply, if_pos rfl] at this
  by_contra hne
  rw [if_neg hne] at this
  exact one_ne_zero this

theorem BT_bus_inj {n : ℕ} (hn : 1 ≤ n) (z : Address n) (D : Database n) (b b' : Bool) :
    ∀ j, j ≤ length n → historyConfig n j z b D = historyConfig n j z b' D → b = b' := by
  intro j
  induction j with
  | zero =>
    intro _ h
    have e : ∀ c, historyConfig n 0 z c D = endpoint n 0 z c D := fun c => by simp [historyConfig]
    rw [e, e] at h
    have := congrFun h (.inl (⟨n, by omega⟩, true))
    simpa [endpoint] using this
  | succ j ih =>
    intro hle heq
    apply ih (by omega)
    obtain ⟨t, -, ht2, -⟩ := unique_predecessor n hn z b D j (by omega)
    obtain ⟨t', -, ht2', ht3'⟩ := unique_predecessor n hn z b' D j (by omega)
    simp only [BT_history_eq] at ht2 ht2' ht3'
    have htt : t = t' := by
      by_contra hne
      have h0 := ht3' t hne
      rw [← heq, ht2] at h0
      have := congrFun h0 (historyConfig n j z b D)
      simp [BT_ket_apply] at this
    subst htt
    rw [heq, ht2'] at ht2
    exact BT_ket_inj ht2.symm

theorem BT_cfg_inj {n : ℕ} (hn : 1 ≤ n) (D : Database n) (x y z : Address n)
    (hzsub : ∀ q, q ∈ footprint n z → q ∈ footprint n x ∪ footprint n y)
    {k k' : BTIdx n x y} (h : BTcfg n D x y z k = BTcfg n D x y z k') : k = k' := by
  obtain ⟨⟨j, b⟩, o⟩ := k
  obtain ⟨⟨j', b'⟩, o'⟩ := k'
  have ho : o = o' := by
    funext q
    have := congrFun h (.inr (.inl q.1))
    simp only [BTcfg, pairConfig, assemble] at this
    rwa [dif_pos q.2, dif_pos q.2] at this
  subst ho
  have hh : historyConfig n j z b D = historyConfig n j' z b' D := by
    funext q
    rcases q with p | (a | m)
    · exact congrFun h (.inl p)
    · by_cases ha : (.inr (.inl a) : Qubit n) ∈ footprint n x ∪ footprint n y
      · have := congrFun h (.inr (.inl a))
        simp only [BTcfg, pairConfig, assemble] at this
        rwa [dif_neg (not_not.2 ha), dif_neg (not_not.2 ha)] at this
      · have hz : (.inr (.inl a) : Qubit n) ∉ footprint n z := fun h' => ha (hzsub _ h')
        rw [BT_hist_vac hn z b D j (by omega) a hz, BT_hist_vac hn z b' D j' (by omega) a hz]
    · show historyConfig n j z b D (memoryQ n m) = historyConfig n j' z b' D (memoryQ n m)
      rw [((valid_states n hn z b D).1 j (by omega)).2.2.2 m,
        ((valid_states n hn z b' D).1 j' (by omega)).2.2.2 m]
  have hj : j = j' := by
    obtain ⟨s, hs⟩ := ((valid_states n hn z b D).1 j (by omega)).1
    obtain ⟨s', hs'⟩ := ((valid_states n hn z b' D).1 j' (by omega)).1
    have e1 := hs j (fun i => bits n z i.val) s
    have e2 := hs' j (fun i => bits n z i.val) s
    rw [hh] at e1
    rw [e1] at e2
    simp at e2
    exact Fin.ext e2.1
  subst hj
  have hb := BT_bus_inj hn z D b b' j (by omega) hh
  subst hb
  rfl

theorem BT_VV {n : ℕ} (hn : 1 ≤ n) (D : Database n) (x y z : Address n)
    (hzsub : ∀ q, q ∈ footprint n z → q ∈ footprint n x ∪ footprint n y) :
    (pairEmbedding n D x y z).conjTranspose * pairEmbedding n D x y z = 1 := by
  ext k k'
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply, BT_V_apply]
  have e : ∀ i : Sector n, star (if assemble n i.1 i.2 D = BTcfg n D x y z k then (1:ℂ) else 0) *
      (if assemble n i.1 i.2 D = BTcfg n D x y z k' then 1 else 0) =
      if assemble n i.1 i.2 D = BTcfg n D x y z k ∧ BTcfg n D x y z k = BTcfg n D x y z k' then 1 else 0 := by
    intro i
    split_ifs <;> simp_all
  simp only [e]
  rw [Finset.sum_eq_single ((pairConfig n D x y z k.1.1 k.1.2 k.2).1,
      (pairConfig n D x y z k.1.1 k.1.2 k.2).2)]
  · by_cases hk : k = k'
    · subst hk; rw [if_pos ⟨by rfl, rfl⟩, if_pos rfl]
    · rw [if_neg (fun h => hk (BT_cfg_inj hn D x y z hzsub h.2)), if_neg hk]
  · intro i _ hi
    rw [if_neg]; rintro ⟨h1, -⟩; apply hi
    obtain ⟨a1, a2⟩ := BT_assemble_inj h1; exact Prod.ext a1 a2
  · intro h; exact absurd (Finset.mem_univ _) h

theorem BT_sector_ct {n : ℕ} (D : Database n) (A : Op (Basis n)) :
    (sectorMatrix n D A).conjTranspose = sectorMatrix n D A.conjTranspose := by
  ext i j; rfl

theorem BT_star_real (c : Prop) [Decidable c] (r : ℝ) :
    star (if c then (r : ℂ) else 0) = if c then (r : ℂ) else 0 := by
  split_ifs <;> simp

theorem BT_pin_herm {n : ℕ} (Δ : ℝ) : (pinning n Δ).conjTranspose = pinning n Δ := by
  ext a c
  rw [Matrix.conjTranspose_apply, BT_pinning_apply, BT_pinning_apply]
  by_cases h : a = c
  · subst h
    rw [if_pos rfl, star_sum]
    apply Finset.sum_congr rfl
    intro q _
    exact BT_star_real _ _
  · rw [if_neg (Ne.symm h), if_neg h, star_zero]

theorem BT_pathH_star (L : ℕ) (Ω : ℝ) (a c : Fin (L+1)) :
    star (pathHamiltonian L Ω a c) = pathHamiltonian L Ω c a := by
  rw [BT_pathH_apply, BT_pathH_apply, star_add, BT_star_real, BT_star_real, add_comm]

theorem BT_G_herm {n : ℕ} (Ω : ℝ) (D : Database n) (x y : Address n) :
    (pairGenerator n Ω D x y).conjTranspose = pairGenerator n Ω D x y := by
  ext i k
  rw [Matrix.conjTranspose_apply]
  unfold pairGenerator
  rw [star_add]
  congr 1
  · by_cases h : k.1.2 = i.1.2 ∧ k.2 = i.2
    · rw [if_pos h, if_pos ⟨h.1.symm, h.2.symm⟩, BT_pathH_star]
    · rw [if_neg h, if_neg (fun h' => h ⟨h'.1.symm, h'.2.symm⟩), star_zero]
  · by_cases h : k.1 = i.1
    · rw [if_pos h, if_pos h.symm]
      unfold outsideH sectorMatrix
      exact BT_ham_star Ω _ _
    · rw [if_neg h, if_neg (Ne.symm h), star_zero]

theorem BT_Pp_herm {n : ℕ} (Δ : ℝ) (x y : Address n) :
    (pairPinning n Δ x y).conjTranspose = pairPinning n Δ x y := by
  ext i k
  rw [Matrix.conjTranspose_apply]
  unfold pairPinning
  rw [star_add]
  congr 1
  · by_cases h : k = i
    · subst h; rw [if_pos rfl]; simp
    · rw [if_neg h, if_neg (Ne.symm h), star_zero]
  · by_cases h : k.1 = i.1
    · rw [if_pos h, if_pos h.symm]
      unfold outsideP
      by_cases h2 : k.2 = i.2
      · rw [if_pos h2, if_pos h2.symm, star_sum, h2]
        apply Finset.sum_congr rfl
        intro q _
        split_ifs <;> simp
      · rw [if_neg h2, if_neg (Ne.symm h2), star_zero]
    · rw [if_neg h, if_neg (Ne.symm h), star_zero]

theorem BT_z {n : ℕ} (hn : 1 ≤ n) (Ω Δ : ℝ) (D : Database n) (x y z w : Address n)
    (hzsub : ∀ q, q ∈ footprint n z → q ∈ footprint n x ∪ footprint n y)
    (hwsub : ∀ q, q ∈ footprint n w → q ∈ footprint n x ∪ footprint n y)
    (hzw : ∀ q, q ∈ footprint n x ∪ footprint n y → q ∈ footprint n z ∨ q ∈ footprint n w) :
    ((pairEmbedding n D x y z).conjTranspose * pairEmbedding n D x y z = 1 ∧
      sectorMatrix n D (hamiltonian n Ω) * pairEmbedding n D x y z =
        pairEmbedding n D x y z * pairGenerator n Ω D x y ∧
      sectorHamiltonian n Ω Δ D * pairEmbedding n D x y z =
        pairEmbedding n D x y z * (pairGenerator n Ω D x y + pairPinning n Δ x y)) ∧
    ((pairEmbedding n D x y z).conjTranspose * sectorMatrix n D (hamiltonian n Ω) =
        pairGenerator n Ω D x y * (pairEmbedding n D x y z).conjTranspose ∧
      (pairEmbedding n D x y z).conjTranspose * sectorHamiltonian n Ω Δ D =
        (pairGenerator n Ω D x y + pairPinning n Δ x y) * (pairEmbedding n D x y z).conjTranspose) := by
  have hHV := BT_intertwine D x y z (hamiltonian n Ω) (pairGenerator n Ω D x y)
    (BT_col_H hn Ω Δ D x y z w hzsub hwsub hzw)
  have hPV := BT_intertwine D x y z (pinning n Δ) (pairPinning n Δ x y) (BT_col_P hn Ω Δ D x y z hzsub)
  have hS : sectorHamiltonian n Ω Δ D =
      sectorMatrix n D (hamiltonian n Ω) + sectorMatrix n D (pinning n Δ) := by
    ext i j; rfl
  have hSV : sectorHamiltonian n Ω Δ D * pairEmbedding n D x y z =
      pairEmbedding n D x y z * (pairGenerator n Ω D x y + pairPinning n Δ x y) := by
    rw [hS, Matrix.add_mul, hHV, hPV, Matrix.mul_add]
  have hSct : (sectorHamiltonian n Ω Δ D).conjTranspose = sectorHamiltonian n Ω Δ D := by
    rw [hS, Matrix.conjTranspose_add, BT_sector_ct, BT_sector_ct, BT_ham_herm, BT_pin_herm]
  refine ⟨⟨BT_VV hn D x y z hzsub, hHV, hSV⟩, ?_, ?_⟩
  · have := congrArg Matrix.conjTranspose hHV
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, BT_sector_ct, BT_ham_herm, BT_G_herm] at this
  · have := congrArg Matrix.conjTranspose hSV
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hSct, Matrix.conjTranspose_add, BT_G_herm,
      BT_Pp_herm] at this

theorem BT_main (n : ℕ) (hn : 1 ≤ n) (Ω Δ : ℝ) (hΩ : 0 < Ω)
    (D : Database n) (x y : Address n) :
    (∀ z : Address n, (footprint n z).card = footprintSize n) ∧
    (∀ z ∈ ({x,y} : Finset (Address n)),
      (pairEmbedding n D x y z).conjTranspose * pairEmbedding n D x y z = 1 ∧
      sectorMatrix n D (hamiltonian n Ω) * pairEmbedding n D x y z =
        pairEmbedding n D x y z * pairGenerator n Ω D x y ∧
      sectorHamiltonian n Ω Δ D * pairEmbedding n D x y z =
        pairEmbedding n D x y z * (pairGenerator n Ω D x y + pairPinning n Δ x y)) ∧
    (∀ z ∈ ({x,y} : Finset (Address n)),
      (pairEmbedding n D x y z).conjTranspose * sectorMatrix n D (hamiltonian n Ω) =
        pairGenerator n Ω D x y * (pairEmbedding n D x y z).conjTranspose ∧
      (pairEmbedding n D x y z).conjTranspose * sectorHamiltonian n Ω Δ D =
        (pairGenerator n Ω D x y + pairPinning n Δ x y) * (pairEmbedding n D x y z).conjTranspose) := by
  refine ⟨fun z => (parameter_bounds n hn).1 z, ?_, ?_⟩
  · intro z hz
    rw [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact (BT_z hn Ω Δ D z y z y (fun q h => Finset.mem_union_left _ h)
        (fun q h => Finset.mem_union_right _ h) (fun q h => Finset.mem_union.1 h)).1
    · exact (BT_z hn Ω Δ D x z z x (fun q h => Finset.mem_union_right _ h)
        (fun q h => Finset.mem_union_left _ h) (fun q h => (Finset.mem_union.1 h).symm)).1
  · intro z hz
    rw [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact (BT_z hn Ω Δ D z y z y (fun q h => Finset.mem_union_left _ h)
        (fun q h => Finset.mem_union_right _ h) (fun q h => Finset.mem_union.1 h)).2
    · exact (BT_z hn Ω Δ D x z z x (fun q h => Finset.mem_union_right _ h)
        (fun q h => Finset.mem_union_left _ h) (fun q h => (Finset.mem_union.1 h).symm)).2

end ScalablePassiveQRAM.Device

open ScalablePassiveQRAM.Device
local instance BTtopDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance BTtopDecidableEq (a : Type) : DecidableEq a := Classical.decEq a

theorem solution (n : ℕ) (hn : 1 ≤ n) (Ω Δ : ℝ) (hΩ : 0 < Ω)
    (D : Database n) (x y : Address n) :
    (∀ z : Address n, (footprint n z).card = footprintSize n) ∧
    (∀ z ∈ ({x,y} : Finset (Address n)),
      (pairEmbedding n D x y z).conjTranspose * pairEmbedding n D x y z = 1 ∧
      sectorMatrix n D (hamiltonian n Ω) * pairEmbedding n D x y z =
        pairEmbedding n D x y z * pairGenerator n Ω D x y ∧
      sectorHamiltonian n Ω Δ D * pairEmbedding n D x y z =
        pairEmbedding n D x y z * (pairGenerator n Ω D x y + pairPinning n Δ x y)) ∧
    (∀ z ∈ ({x,y} : Finset (Address n)),
      (pairEmbedding n D x y z).conjTranspose * sectorMatrix n D (hamiltonian n Ω) =
        pairGenerator n Ω D x y * (pairEmbedding n D x y z).conjTranspose ∧
      (pairEmbedding n D x y z).conjTranspose * sectorHamiltonian n Ω Δ D =
        (pairGenerator n Ω D x y + pairPinning n Δ x y) * (pairEmbedding n D x y z).conjTranspose) := by
  exact BT_main n hn Ω Δ hΩ D x y
