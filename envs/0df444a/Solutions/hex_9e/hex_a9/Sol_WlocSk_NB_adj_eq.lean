-- Prove2me | solution 1 for WlocSk.NB.adj_eq
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T01:08:18.895475+00:00
-- url     : https://prove2.me/submissions/9c6eb950-e000-48e2-b26b-ebce5b3cf7a0

import Definitions.hex_f3.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_DDMulApply
import Definitions.hex_3e.hex_b9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NilpotentChartRightInverse
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Matrix Formalism.QuantumDeterminants WlocSk WlocSk.NB

theorem aux_mk {k r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) (B : Matrix (Fin r) (Fin (k + 1)) ℂ) (C : Matrix (Fin r) (Fin r) ℂ)
    (E : Matrix (Fin (k + 1)) (Fin r) ℂ) (F : Matrix (Fin r) (Fin r) ℂ) (p q : WlocSk.NB.Ix k r) :
    mkM A B C E F (WlocSk.NB.pos k r p) (WlocSk.NB.pos k r q) = WlocSk.NB.blk A B C E F p q := by
  have h : ∀ s, (WlocSk.NB.posE k r).symm (WlocSk.NB.pos k r s) = s := fun s => (WlocSk.NB.posE k r).symm_apply_apply s
  unfold WlocSk.NB.mkM
  rw [h, h]

theorem aux_detcA {k r : ℕ} (x : CI k r → ℂ) : (cA x).det = 1 := by
  rw [Matrix.det_of_upperTriangular]
  · refine Finset.prod_eq_one (fun i _ => ?_)
    unfold WlocSk.NB.cA
    rw [dif_neg (lt_irrefl _), if_pos rfl]
  · intro i j hij
    have hij : j < i := hij
    unfold WlocSk.NB.cA
    rw [dif_neg (not_lt.2 hij.le), if_neg (ne_of_gt hij)]

theorem aux_AF {k r : ℕ} (x : CI k r → ℂ) : (cA x)ᴴ * cF x = 1 := by
  unfold WlocSk.NB.cF
  rw [← Matrix.conjTranspose_mul, Matrix.adjugate_mul, aux_detcA, one_smul, Matrix.conjTranspose_one]

theorem aux_FA {k r : ℕ} (x : CI k r → ℂ) : (cF x)ᴴ * cA x = 1 := by
  unfold WlocSk.NB.cF
  rw [Matrix.conjTranspose_conjTranspose, Matrix.adjugate_mul, aux_detcA, one_smul]

def hb (k r : ℕ) : Matrix (WlocSk.NB.Ix k r) (WlocSk.NB.Ix k r) ℂ :=
  Matrix.fromBlocks 0 (Matrix.fromCols 0 1) (Matrix.fromRows 0 1) (Matrix.fromBlocks (dD k) 0 0 0)

def gb {k r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) (B : Matrix (Fin r) (Fin (k + 1)) ℂ) (C : Matrix (Fin r) (Fin r) ℂ)
    (E : Matrix (Fin (k + 1)) (Fin r) ℂ) (F : Matrix (Fin r) (Fin r) ℂ) : Matrix (WlocSk.NB.Ix k r) (WlocSk.NB.Ix k r) ℂ :=
  Matrix.fromBlocks A (Matrix.fromCols B C) 0 (Matrix.fromBlocks 1 E 0 F)

theorem aux_mk_sub {k r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) (B : Matrix (Fin r) (Fin (k + 1)) ℂ) (C : Matrix (Fin r) (Fin r) ℂ)
    (E : Matrix (Fin (k + 1)) (Fin r) ℂ) (F : Matrix (Fin r) (Fin r) ℂ) :
    mkM A B C E F = (gb A B C E F).submatrix (WlocSk.NB.posE k r).symm (WlocSk.NB.posE k r).symm := by
  have e : ∀ p q, WlocSk.NB.blk A B C E F p q = gb A B C E F p q := by
    intro p q
    rcases p with a | j | a <;> rcases q with b | c | b <;> simp [WlocSk.NB.blk, gb, Matrix.one_apply]
  ext i j
  exact e _ _

theorem aux_H_sub (k r : ℕ) : Hpk k r = (hb k r).submatrix (WlocSk.NB.posE k r).symm (WlocSk.NB.posE k r).symm := by
  have key : ∀ p q, Hpk k r (WlocSk.NB.pos k r p) (WlocSk.NB.pos k r q) = hb k r p q := by
    intro p q
    have v1 : ∀ a : Fin r, (WlocSk.NB.pos k r (Sum.inl a)).val = a.val := fun _ => rfl
    have v2 : ∀ j : Fin (k+1), (WlocSk.NB.pos k r (Sum.inr (Sum.inl j))).val = r + j.val := fun _ => rfl
    have v3 : ∀ a : Fin r, (WlocSk.NB.pos k r (Sum.inr (Sum.inr a))).val = 2 * r + k - a.val := fun _ => rfl
    have inj : (WlocSk.NB.pos k r p = WlocSk.NB.pos k r q) ↔ p = q := (WlocSk.NB.pos_inj).eq_iff
    unfold Hpk
    beta_reduce
    simp only [inj]
    rcases p with a | j | a <;> rcases q with b | c | b <;>
      simp only [v1, v2, v3, hb, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.zero_apply, Matrix.one_apply,
        dD, Matrix.diagonal_apply]
    all_goals (try have ha := a.isLt)
    all_goals (try have hb' := b.isLt)
    all_goals (try have hj := j.isLt)
    all_goals (try have hc := c.isLt)
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by rintro ⟨h1, h2, h3⟩; first | omega | (simp at h3; done) | (have h4 := congrArg Fin.val h3; simp only [v1, v2, v3] at h4; omega))]
    · by_cases h : a = b
      · subst h; rw [if_pos rfl, if_pos (by omega)]
      · have : a.val ≠ b.val := fun e => h (Fin.ext e)
        rw [if_neg h, if_neg (by omega), if_neg (by omega), if_neg (by rintro ⟨h1, h2, h3⟩; first | omega | (simp at h3; done) | (have h4 := congrArg Fin.val h3; simp only [v1, v2, v3] at h4; omega))]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by rintro ⟨h1, h2, h3⟩; first | omega | (simp at h3; done) | (have h4 := congrArg Fin.val h3; simp only [v1, v2, v3] at h4; omega))]
    · by_cases h : j = c
      · subst h
        rw [if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, by omega, rfl⟩, if_pos rfl]
        by_cases hk : j.val = k
        · rw [if_pos (by omega), if_pos hk]
        · rw [if_neg (by omega), if_neg hk]
      · rw [if_neg (by omega), if_neg (by omega), if_neg (fun e => h (by simpa using e.2.2)), if_neg h]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by rintro ⟨h1, h2, h3⟩; first | omega | (simp at h3; done) | (have h4 := congrArg Fin.val h3; simp only [v1, v2, v3] at h4; omega))]
    · by_cases h : a = b
      · subst h; rw [if_neg (by omega), if_pos (by omega), if_pos rfl]
      · have : a.val ≠ b.val := fun e => h (Fin.ext e)
        rw [if_neg h, if_neg (by omega), if_neg (by omega), if_neg (by rintro ⟨h1, h2, h3⟩; first | omega | (simp at h3; done) | (have h4 := congrArg Fin.val h3; simp only [v1, v2, v3] at h4; omega))]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by rintro ⟨h1, h2, h3⟩; first | omega | (simp at h3; done) | (have h4 := congrArg Fin.val h3; simp only [v1, v2, v3] at h4; omega))]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by rintro ⟨h1, h2, h3⟩; first | omega | (simp at h3; done) | (have h4 := congrArg Fin.val h3; simp only [v1, v2, v3] at h4; omega))]
  ext i j
  obtain ⟨p, rfl⟩ := (WlocSk.NB.posE k r).surjective i
  obtain ⟨q, rfl⟩ := (WlocSk.NB.posE k r).surjective j
  rw [Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact key p q

theorem aux_block {k r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) (B : Matrix (Fin r) (Fin (k + 1)) ℂ) (C : Matrix (Fin r) (Fin r) ℂ)
    (E : Matrix (Fin (k + 1)) (Fin r) ℂ) (F : Matrix (Fin r) (Fin r) ℂ) :
    (gb A B C E F)ᴴ * hb k r * gb A B C E F
      = Matrix.fromBlocks 0 (Matrix.fromCols 0 (Aᴴ * F)) (Matrix.fromRows 0 (Fᴴ * A))
          (Matrix.fromBlocks (dD k) (Bᴴ * F + dD k * E) (Fᴴ * B + Eᴴ * dD k) (Fᴴ * C + Cᴴ * F + Eᴴ * dD k * E)) := by
  unfold gb hb
  simp only [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose, Matrix.fromBlocks_multiply,
    Matrix.fromRows_mul, Matrix.mul_fromCols, Matrix.fromCols_mul_fromRows, Matrix.fromRows_mul_fromCols, Matrix.fromCols_mul_fromBlocks,
    Matrix.fromBlocks_mul_fromRows, Matrix.conjTranspose_zero, Matrix.conjTranspose_one, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
    Matrix.one_mul, add_zero, zero_add, Matrix.fromCols_zero, Matrix.fromRows_zero, Matrix.add_mul, Matrix.mul_add, Matrix.fromBlocks_add]
  ext (a | j | a) (b | c | b) <;>
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.add_apply, Matrix.zero_apply] <;>
    ring

theorem aux_dD2 (k : ℕ) : dD k * dD k = 1 := by
  unfold dD
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext j
  split_ifs <;> ring

theorem aux_uh_iff {k r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) (B : Matrix (Fin r) (Fin (k + 1)) ℂ) (C : Matrix (Fin r) (Fin r) ℂ)
    (E : Matrix (Fin (k + 1)) (Fin r) ℂ) (F : Matrix (Fin r) (Fin r) ℂ) :
    mkM A B C E F ∈ UH (Hpk k r) ↔ (gb A B C E F)ᴴ * hb k r * gb A B C E F = hb k r := by
  show (mkM A B C E F)ᴴ * Hpk k r * mkM A B C E F = Hpk k r ↔ _
  rw [aux_mk_sub, aux_H_sub, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  constructor
  · intro h
    have := congrArg (fun M => M.submatrix (WlocSk.NB.posE k r) (WlocSk.NB.posE k r)) h
    simpa [Matrix.submatrix_submatrix] using this
  · intro h; rw [h]

theorem aux_uh_mk {k r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) (B : Matrix (Fin r) (Fin (k + 1)) ℂ) (C : Matrix (Fin r) (Fin r) ℂ)
    (E : Matrix (Fin (k + 1)) (Fin r) ℂ) (F : Matrix (Fin r) (Fin r) ℂ)
    (h2 : Aᴴ * F = 1) (h3 : E = -(dD k * (Bᴴ * F))) (h4 : Fᴴ * C + (Fᴴ * C)ᴴ + Eᴴ * dD k * E = 0) :
    mkM A B C E F ∈ UH (Hpk k r) := by
  rw [aux_uh_iff, aux_block]
  have a : Fᴴ * A = 1 := by
    have := congrArg Matrix.conjTranspose h2
    simpa [Matrix.conjTranspose_mul] using this
  have b : Bᴴ * F + dD k * E = 0 := by
    rw [h3, Matrix.mul_neg, ← Matrix.mul_assoc, aux_dD2, Matrix.one_mul, add_neg_cancel]
  have b' : Fᴴ * B + Eᴴ * dD k = 0 := by
    have := congrArg Matrix.conjTranspose b
    have hd : (dD k)ᴴ = dD k := by
      unfold dD; rw [Matrix.diagonal_conjTranspose]; congr 1; funext j; simp only [Pi.star_apply]; split_ifs <;> simp
    simpa [Matrix.conjTranspose_mul, hd] using this
  have c : Fᴴ * C + Cᴴ * F + Eᴴ * dD k * E = 0 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h4
    exact h4
  rw [h2, a, b, b', c]
  rfl

theorem aux_uh_eqs {k r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) (B : Matrix (Fin r) (Fin (k + 1)) ℂ) (C : Matrix (Fin r) (Fin r) ℂ)
    (E : Matrix (Fin (k + 1)) (Fin r) ℂ) (F : Matrix (Fin r) (Fin r) ℂ) (h : mkM A B C E F ∈ UH (Hpk k r)) :
    Aᴴ * F = 1 ∧ E = -(dD k * (Bᴴ * F)) ∧ Fᴴ * C + Cᴴ * F + Eᴴ * dD k * E = 0 := by
  rw [aux_uh_iff, aux_block] at h
  refine ⟨?_, ?_, ?_⟩
  · ext a b
    have := congrFun (congrFun h (Sum.inl a)) (Sum.inr (Sum.inr b))
    simpa [hb] using this
  · have : Bᴴ * F + dD k * E = 0 := by
      ext j b
      have := congrFun (congrFun h (Sum.inr (Sum.inl j))) (Sum.inr (Sum.inr b))
      simpa [hb] using this
    have e : dD k * E = -(Bᴴ * F) := eq_neg_of_add_eq_zero_right this
    have := congrArg (fun M => dD k * M) e
    simp only [← Matrix.mul_assoc, aux_dD2, Matrix.one_mul, Matrix.mul_neg] at this
    rw [this, Matrix.mul_assoc]
  · ext a b
    have := congrFun (congrFun h (Sum.inr (Sum.inr a))) (Sum.inr (Sum.inr b))
    simpa [hb] using this

theorem aux_cApsi {k r : ℕ} {g : Mx k r} (hc : ColB g) : cA (psiC g) = bA g := by
  funext a b
  unfold WlocSk.NB.cA
  split_ifs with h1 h2
  · rfl
  · subst h2
    show (1:ℂ) = g (eI k r a) (eI k r a)
    rw [hc.aa a a le_rfl, if_pos rfl]
  · have : b ≤ a := not_lt.1 h1
    show (0:ℂ) = g (eI k r a) (eI k r b)
    rw [hc.aa a b this, if_neg h2]

theorem aux_blocks {k r : ℕ} {g : Mx k r} (hc : ColB g) : mkM (bA g) (bB g) (bC g) (bE g) (bF g) = g := by
  have key : ∀ p q : WlocSk.NB.Ix k r, mkM (bA g) (bB g) (bC g) (bE g) (bF g) (WlocSk.NB.pos k r p) (WlocSk.NB.pos k r q)
      = g (WlocSk.NB.pos k r p) (WlocSk.NB.pos k r q) := by
    intro p q
    rw [aux_mk]
    rcases p with a | j | a <;> rcases q with b | c | b
    · rfl
    · rfl
    · rfl
    · exact (hc.wa j b).symm
    · exact (hc.ww j c).symm
    · rfl
    · exact (hc.sa a b).symm
    · exact (hc.sw a c).symm
    · rfl
  ext i j
  obtain ⟨p, rfl⟩ := (WlocSk.NB.posE k r).surjective i
  obtain ⟨q, rfl⟩ := (WlocSk.NB.posE k r).surjective j
  exact key p q

theorem aux_geqs {k r : ℕ} {g : Mx k r} (hc : ColB g) (hu : g ∈ UH (Hpk k r)) :
    (bA g)ᴴ * bF g = 1 ∧ bE g = -(dD k * ((bB g)ᴴ * bF g)) ∧ (bF g)ᴴ * bC g + (bC g)ᴴ * bF g + (bE g)ᴴ * dD k * bE g = 0 := by
  apply aux_uh_eqs
  rw [aux_blocks hc]; exact hu

theorem aux_cFpsi {k r : ℕ} {g : Mx k r} (hc : ColB g) (hu : g ∈ UH (Hpk k r)) : cF (psiC g) = bF g := by
  have h1 := (aux_geqs hc hu).1
  have h2 : (cA (psiC g))ᴴ * cF (psiC g) = 1 := aux_AF _
  rw [aux_cApsi hc] at h2
  have h3 : bF g * (bA g)ᴴ = 1 := mul_eq_one_comm.1 h1
  calc cF (psiC g) = (bF g * (bA g)ᴴ) * cF (psiC g) := by rw [h3, Matrix.one_mul]
    _ = bF g := by rw [Matrix.mul_assoc, h2, Matrix.mul_one]

theorem aux_cBpsi {k r : ℕ} (g : Mx k r) : cB (psiC g) = bB g := rfl

theorem aux_cEpsi {k r : ℕ} {g : Mx k r} (hc : ColB g) (hu : g ∈ UH (Hpk k r)) : cE (psiC g) = bE g := by
  unfold WlocSk.NB.cE
  rw [aux_cBpsi, aux_cFpsi hc hu]
  exact (aux_geqs hc hu).2.1.symm

theorem aux_cKpsi {k r : ℕ} (g : Mx k r) : cK (psiC g) (psiR g) = kof g := by
  funext a b
  unfold WlocSk.NB.cK
  split_ifs with h1 h2
  · rfl
  · show -star (kof g b a) = kof g a b
    unfold WlocSk.NB.kof
    rw [star_div₀, star_sub, star_star]
    have : star (2:ℂ) = 2 := by norm_num [Complex.ext_iff]
    rw [this]; ring
  · have e : a = b := le_antisymm (not_lt.1 h2) (not_lt.1 h1)
    subst e
    unfold WlocSk.NB.psiR WlocSk.NB.kof
    rw [Complex.ext_iff]
    simp

theorem aux_kof_mat {k r : ℕ} (g : Mx k r) : (kof g : Matrix (Fin r) (Fin r) ℂ) = (1/2 : ℂ) • (mof g - (mof g)ᴴ) := by
  ext a b
  rw [Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply, smul_eq_mul]
  unfold WlocSk.NB.kof
  ring

theorem aux_cMpsi {k r : ℕ} {g : Mx k r} (hc : ColB g) (hu : g ∈ UH (Hpk k r)) : cM (psiC g) (psiR g) = mof g := by
  unfold WlocSk.NB.cM
  rw [aux_cKpsi, aux_cEpsi hc hu, aux_kof_mat]
  have h := (aux_geqs hc hu).2.2
  have e : (mof g)ᴴ = (bC g)ᴴ * bF g := by
    unfold WlocSk.NB.mof; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have h' : mof g + (mof g)ᴴ + (bE g)ᴴ * dD k * bE g = 0 := by rw [e]; exact h
  have : (bE g)ᴴ * dD k * bE g = -(mof g + (mof g)ᴴ) := eq_neg_of_add_eq_zero_right h'
  rw [this]
  module

theorem aux_cCpsi {k r : ℕ} {g : Mx k r} (hc : ColB g) (hu : g ∈ UH (Hpk k r)) : cC (psiC g) (psiR g) = bC g := by
  unfold WlocSk.NB.cC
  rw [aux_cApsi hc, aux_cMpsi hc hu]
  unfold WlocSk.NB.mof
  have h1 := (aux_geqs hc hu).1
  have h2 : bA g * (bF g)ᴴ = 1 := by
    have := congrArg Matrix.conjTranspose (mul_eq_one_comm.1 h1 : bF g * (bA g)ᴴ = 1)
    simpa [Matrix.conjTranspose_mul] using this
  rw [← Matrix.mul_assoc, h2, Matrix.one_mul]

theorem aux_left {k r : ℕ} {g : Mx k r} (hc : ColB g) (hu : g ∈ UH (Hpk k r)) : phi0 (psiC g) (psiR g) = g := by
  unfold WlocSk.NB.phi0
  rw [aux_cApsi hc, aux_cBpsi, aux_cCpsi hc hu, aux_cEpsi hc hu, aux_cFpsi hc hu, aux_blocks hc]

theorem aux_NsetColB {k r : ℕ} {g : Mx k r} (hg : g ∈ Nset k r) : ColB g := by
  obtain ⟨_, h1, h2⟩ := hg
  have v1 : ∀ a : Fin r, (eI k r a).val = a.val := fun _ => rfl
  have v2 : ∀ j : Fin (k+1), (wI k r j).val = r + j.val := fun _ => rfl
  have v3 : ∀ a : Fin r, (esI k r a).val = 2 * r + k - a.val := fun _ => rfl
  refine ⟨fun a b hab => ?_, fun j b => ?_, fun a b => ?_, fun j c => ?_, fun a j => ?_⟩
  · rw [h1 b (eI k r a) (by rw [v1]; exact hab)]
    refine if_congr ?_ rfl rfl
    rw [Fin.ext_iff, v1, v1, ← Fin.ext_iff]
  · rw [h1 b (wI k r j) (by rw [v2]; have := b.isLt; omega), if_neg]
    intro e; rw [Fin.ext_iff, v2, v1] at e; have := b.isLt; omega
  · rw [h1 b (esI k r a) (by rw [v3]; have := a.isLt; have := b.isLt; omega), if_neg]
    intro e; rw [Fin.ext_iff, v3, v1] at e; have := a.isLt; have := b.isLt; omega
  · rw [h2 (wI k r j) (wI k r c) (by rw [v2]; omega) (by rw [v2]; have := c.isLt; omega) (by rw [v2]; omega)]
    refine if_congr ?_ rfl rfl
    rw [Fin.ext_iff, v2, v2, Fin.ext_iff]; omega
  · rw [h2 (esI k r a) (wI k r j) (by rw [v2]; omega) (by rw [v2]; have := j.isLt; omega) (by rw [v3]; have := a.isLt; omega), if_neg]
    intro e; rw [Fin.ext_iff, v3, v2] at e; have := a.isLt; have := j.isLt; omega
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants
noncomputable section
open WlocSk WlocSk.NB
variable {k r : ℕ}
theorem _root_.solution {g : Mx k r} (hc : ColB g) (hu : g ∈ UH (Hpk k r)) : (bA g).adjugate = (bF g)ᴴ  := by
  have h1 := (aux_geqs hc hu).1
  have h2 := aux_cFpsi hc hu
  unfold WlocSk.NB.cF at h2
  rw [aux_cApsi hc] at h2
  rw [← h2, Matrix.conjTranspose_conjTranspose]

