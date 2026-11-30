-- Prove2me | solution 1 for WlocSk.NB.lmul_coord
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T01:17:27.4164+00:00
-- url     : https://prove2.me/submissions/308c7908-1f3d-4a12-ac80-c0d834216f1b

import Definitions.hex_cd.hex_25.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NShear
import Definitions.hex_cd.hex_25.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NShear
import Definitions.hex_3e.hex_b9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NilpotentChartRightInverse
import Definitions.hex_b6.hex_8f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LowerShearHaar_MeasurePreservingOfCard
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

theorem aux_phiN {k r : ℕ} (x : CI k r → ℂ) (s : Fin r → ℝ) : phi0 x s ∈ Nset k r := by
  have cKsk : (cK x s : Matrix (Fin r) (Fin r) ℂ) + (cK x s : Matrix (Fin r) (Fin r) ℂ)ᴴ = 0 := by
    ext a b
    rw [Matrix.add_apply, Matrix.conjTranspose_apply, Matrix.zero_apply]
    unfold WlocSk.NB.cK
    rcases lt_trichotomy a b with h | h | h
    · rw [dif_pos h, dif_neg (lt_asymm h), dif_pos h, star_neg, star_star, add_neg_cancel]
    · subst h
      rw [dif_neg (lt_irrefl _), dif_neg (lt_irrefl _)]
      simp [Complex.ext_iff]
    · rw [dif_neg (lt_asymm h), dif_pos h, dif_pos h, neg_add_cancel]
  have hd : (dD k)ᴴ = dD k := by
    unfold dD; rw [Matrix.diagonal_conjTranspose]; congr 1; funext j; simp only [Pi.star_apply]; split_ifs <;> simp
  have hF : (cF x)ᴴ * cC x s = cM x s := by
    unfold WlocSk.NB.cC
    rw [← Matrix.mul_assoc, aux_FA, Matrix.one_mul]
  have uh : phi0 x s ∈ UH (Hpk k r) := by
    unfold WlocSk.NB.phi0
    refine aux_uh_mk _ _ _ _ _ (aux_AF x) rfl ?_
    rw [hF]
    have hQ : ((cE x)ᴴ * dD k * cE x)ᴴ = (cE x)ᴴ * dD k * cE x := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hd, Matrix.mul_assoc]
    have half : star (1/2 : ℂ) = 1/2 := by norm_num [Complex.ext_iff]
    unfold WlocSk.NB.cM
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hQ, half]
    have : (cK x s : Matrix (Fin r) (Fin r) ℂ)ᴴ = -cK x s := eq_neg_of_add_eq_zero_right cKsk
    rw [this]
    module
  have col : ColB (phi0 x s) := by
    unfold WlocSk.NB.phi0
    refine ⟨fun a b hab => ?_, fun j b => ?_, fun a b => ?_, fun j c => ?_, fun a j => ?_⟩
    · refine (aux_mk _ _ _ _ _ (Sum.inl a) (Sum.inl b)).trans ?_
      show cA x a b = _
      unfold WlocSk.NB.cA
      rw [dif_neg (not_lt.2 hab)]
    · exact aux_mk _ _ _ _ _ (Sum.inr (Sum.inl j)) (Sum.inl b)
    · exact aux_mk _ _ _ _ _ (Sum.inr (Sum.inr a)) (Sum.inl b)
    · exact aux_mk _ _ _ _ _ (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inl c))
    · exact aux_mk _ _ _ _ _ (Sum.inr (Sum.inr a)) (Sum.inr (Sum.inl j))
  refine ⟨uh, fun a i hai => ?_, fun i j hj1 hj2 hi => ?_⟩
  · have v1 : ∀ a : Fin r, (eI k r a).val = a.val := fun _ => rfl
    obtain ⟨p, rfl⟩ := (WlocSk.NB.posE k r).surjective i
    show phi0 x s (WlocSk.NB.pos k r p) (eI k r a) = if WlocSk.NB.pos k r p = eI k r a then 1 else 0
    have e : eI k r a = WlocSk.NB.pos k r (Sum.inl a) := rfl
    rcases p with c | j | c
    · have hac : a ≤ c := hai
      rw [e]
      have h0 := col.aa c a hac
      rw [show WlocSk.NB.pos k r (Sum.inl c) = eI k r c from rfl, ← e, h0]
      refine if_congr ?_ rfl rfl
      rw [Fin.ext_iff, Fin.ext_iff, v1, v1]
    · rw [show WlocSk.NB.pos k r (Sum.inr (Sum.inl j)) = wI k r j from rfl, col.wa, if_neg]
      intro h; rw [Fin.ext_iff] at h
      have h' : r + j.val = a.val := h
      have := a.isLt; omega
    · rw [show WlocSk.NB.pos k r (Sum.inr (Sum.inr c)) = esI k r c from rfl, col.sa, if_neg]
      intro h; rw [Fin.ext_iff] at h
      have h' : 2 * r + k - c.val = a.val := h
      have := a.isLt; have := c.isLt; omega
  · obtain ⟨p, rfl⟩ := (WlocSk.NB.posE k r).surjective i
    obtain ⟨q, rfl⟩ := (WlocSk.NB.posE k r).surjective j
    change r ≤ (WlocSk.NB.pos k r q).val at hj1
    change (WlocSk.NB.pos k r q).val ≤ r + k at hj2
    change r ≤ (WlocSk.NB.pos k r p).val at hi
    show phi0 x s (WlocSk.NB.pos k r p) (WlocSk.NB.pos k r q) = if WlocSk.NB.pos k r p = WlocSk.NB.pos k r q then 1 else 0
    rcases q with b | m | b
    · have h' : r ≤ b.val := hj1
      have := b.isLt; omega
    · rcases p with c | n | c
      · have h' : r ≤ c.val := hi
        have := c.isLt; omega
      · rw [show WlocSk.NB.pos k r (Sum.inr (Sum.inl n)) = wI k r n from rfl, show WlocSk.NB.pos k r (Sum.inr (Sum.inl m)) = wI k r m from rfl, col.ww]
        refine if_congr ?_ rfl rfl
        constructor
        · intro h; rw [h]
        · intro h; rw [Fin.ext_iff] at h; have h' : r + n.val = r + m.val := h; exact Fin.ext (by omega)
      · rw [show WlocSk.NB.pos k r (Sum.inr (Sum.inr c)) = esI k r c from rfl, show WlocSk.NB.pos k r (Sum.inr (Sum.inl m)) = wI k r m from rfl, col.sw, if_neg]
        intro h; rw [Fin.ext_iff] at h
        have h' : 2 * r + k - c.val = r + m.val := h
        have := c.isLt; have := m.isLt; omega
    · have h' : 2 * r + k - b.val ≤ r + k := hj2
      have := b.isLt; omega
theorem aux_ccA {k r : ℕ} : Continuous (cA (k := k) (r := r)) := by
  refine continuous_matrix (fun a b => ?_)
  unfold WlocSk.NB.cA
  split_ifs
  · exact continuous_apply _
  · exact continuous_const
  · exact continuous_const

theorem aux_ccB {k r : ℕ} : Continuous (cB (k := k) (r := r)) :=
  continuous_matrix (fun a j => continuous_apply _)

theorem aux_ccF {k r : ℕ} : Continuous (cF (k := k) (r := r)) := by
  unfold WlocSk.NB.cF
  exact (aux_ccA.matrix_adjugate).matrix_conjTranspose

theorem aux_ccE {k r : ℕ} : Continuous (cE (k := k) (r := r)) := by
  unfold WlocSk.NB.cE
  exact (continuous_const.matrix_mul ((aux_ccB.matrix_conjTranspose).matrix_mul aux_ccF)).neg

theorem aux_ccK {k r : ℕ} : Continuous fun t : (CI k r → ℂ) × (Fin r → ℝ) => cK t.1 t.2 := by
  refine continuous_matrix (fun a b => ?_)
  unfold WlocSk.NB.cK
  split_ifs
  · exact (continuous_apply _).comp continuous_fst
  · exact (continuous_star.comp ((continuous_apply _).comp continuous_fst)).neg
  · exact (Complex.continuous_ofReal.comp ((continuous_apply _).comp continuous_snd)).mul continuous_const

theorem aux_cphi {k r : ℕ} : Continuous fun t : (CI k r → ℂ) × (Fin r → ℝ) => phi0 t.1 t.2 := by
  have hA : Continuous fun t : (CI k r → ℂ) × (Fin r → ℝ) => cA t.1 := aux_ccA.comp continuous_fst
  have hB : Continuous fun t : (CI k r → ℂ) × (Fin r → ℝ) => cB t.1 := aux_ccB.comp continuous_fst
  have hF : Continuous fun t : (CI k r → ℂ) × (Fin r → ℝ) => cF t.1 := aux_ccF.comp continuous_fst
  have hE : Continuous fun t : (CI k r → ℂ) × (Fin r → ℝ) => cE t.1 := aux_ccE.comp continuous_fst
  have hM : Continuous fun t : (CI k r → ℂ) × (Fin r → ℝ) => cM t.1 t.2 := by
    unfold WlocSk.NB.cM
    exact aux_ccK.sub (((hE.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul hE).const_smul (1/2 : ℂ))
  have hC : Continuous fun t : (CI k r → ℂ) × (Fin r → ℝ) => cC t.1 t.2 := by
    unfold WlocSk.NB.cC; exact hA.matrix_mul hM
  refine continuous_pi (fun i => continuous_pi (fun j => ?_))
  obtain ⟨p, rfl⟩ := (WlocSk.NB.posE k r).surjective i
  obtain ⟨q, rfl⟩ := (WlocSk.NB.posE k r).surjective j
  have e : (fun t : (CI k r → ℂ) × (Fin r → ℝ) => phi0 t.1 t.2 ((WlocSk.NB.posE k r) p) ((WlocSk.NB.posE k r) q))
      = fun t => WlocSk.NB.blk (cA t.1) (cB t.1) (cC t.1 t.2) (cE t.1) (cF t.1) p q := by
    funext t; exact aux_mk _ _ _ _ _ p q
  rw [e]
  rcases p with a | j | a <;> rcases q with b | c | b <;> simp only [WlocSk.NB.blk]
  · exact hA.matrix_elem a b
  · exact hB.matrix_elem a c
  · exact hC.matrix_elem a b
  · exact continuous_const
  · exact continuous_const
  · exact hE.matrix_elem j b
  · exact continuous_const
  · exact continuous_const
  · exact hF.matrix_elem a b

theorem aux_cdlt {k r : ℕ} (m₀ : Mx k r) : Continuous (dlt m₀) := by
  have : dlt m₀ = fun x => (cF x)ᴴ * ((bF m₀)ᴴ * (bB m₀ * cE x + bC m₀ * cF x)) := rfl
  rw [this]
  exact aux_ccF.matrix_conjTranspose.matrix_mul (continuous_const.matrix_mul
    ((continuous_const.matrix_mul aux_ccE).add (continuous_const.matrix_mul aux_ccF)))

theorem aux_entry {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) : ‖M i j‖ ≤ Formalism.L2.SG.WuDecay.opn M := by
  unfold Formalism.L2.SG.WuDecay.opn
  have h := (Matrix.toEuclideanCLM (𝕜 := ℂ) M).le_opNorm (EuclideanSpace.single j (1:ℂ))
  rw [EuclideanSpace.norm_single, norm_one, mul_one] at h
  refine le_trans ?_ h
  have e : (Matrix.toEuclideanCLM (𝕜 := ℂ) M (EuclideanSpace.single j (1:ℂ))) i = M i j := by
    have : WithLp.ofLp (Matrix.toEuclideanCLM (𝕜 := ℂ) M (EuclideanSpace.single j (1:ℂ))) = M.mulVec (Pi.single j 1) := by
      rw [Matrix.ofLp_toEuclideanCLM]; rfl
    rw [this, Matrix.mulVec_single_one]; rfl
  rw [← e]
  exact PiLp.norm_apply_le _ i

theorem aux_one_opn {k r : ℕ} {g : Mx k r} (hg : g ∈ Nset k r) : 1 ≤ Formalism.L2.SG.WuDecay.opn g := by
  have h := (aux_NsetColB hg).ww 0 0
  rw [if_pos rfl] at h
  have := aux_entry g (wI k r 0) (wI k r 0)
  rw [h, norm_one] at this
  exact this

theorem aux_mofle {k r : ℕ} (g : Mx k r) (a b : Fin r) : ‖mof g a b‖ ≤ r * Formalism.L2.SG.WuDecay.opn g ^ 2 := by
  unfold WlocSk.NB.mof
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ c : Fin r, ‖(bF g)ᴴ a c * bC g c b‖ ≤ Formalism.L2.SG.WuDecay.opn g ^ 2 := by
    intro c
    rw [norm_mul, Matrix.conjTranspose_apply, norm_star, sq]
    exact mul_le_mul (aux_entry g _ _) (aux_entry g _ _) (norm_nonneg _) ((norm_nonneg _).trans (aux_entry g (esI k r c) (esI k r a)))
  refine (Finset.sum_le_sum (fun c _ => this c)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem aux_kofle {k r : ℕ} (g : Mx k r) (a b : Fin r) : ‖kof g a b‖ ≤ r * Formalism.L2.SG.WuDecay.opn g ^ 2 := by
  unfold WlocSk.NB.kof
  rw [norm_div]
  have h1 := aux_mofle g a b
  have h2 := aux_mofle g b a
  have h3 : ‖mof g a b - star (mof g b a)‖ ≤ ‖mof g a b‖ + ‖mof g b a‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_star]
  have two : ‖(2:ℂ)‖ = 2 := by norm_num
  rw [two, div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  linarith

theorem aux_psiRle {k r : ℕ} (g : Mx k r) (a : Fin r) : ‖psiR g a‖ ≤ ((r : ℝ) + 1) * Formalism.L2.SG.WuDecay.opn g ^ 2 := by
  unfold WlocSk.NB.psiR
  rw [Real.norm_eq_abs]
  refine (Complex.abs_im_le_norm _).trans ((aux_mofle g a a).trans ?_)
  nlinarith [sq_nonneg (Formalism.L2.SG.WuDecay.opn g)]

theorem aux_psiCle {k r : ℕ} {g : Mx k r} (hg : g ∈ Nset k r) (i : CI k r) : ‖psiC g i‖ ≤ ((r : ℝ) + 1) * Formalism.L2.SG.WuDecay.opn g ^ 2 := by
  have h1 := aux_one_opn hg
  have hr : (0:ℝ) ≤ r := Nat.cast_nonneg _
  have big : Formalism.L2.SG.WuDecay.opn g ≤ ((r : ℝ) + 1) * Formalism.L2.SG.WuDecay.opn g ^ 2 := by
    have a : Formalism.L2.SG.WuDecay.opn g ≤ Formalism.L2.SG.WuDecay.opn g ^ 2 := by nlinarith
    have b : (0:ℝ) ≤ r * Formalism.L2.SG.WuDecay.opn g ^ 2 := by positivity
    nlinarith
  rcases i with p | q | p
  · exact (aux_entry g _ _).trans big
  · exact (aux_entry g _ _).trans big
  · refine (aux_kofle g _ _).trans ?_
    nlinarith [sq_nonneg (Formalism.L2.SG.WuDecay.opn g)]

theorem aux_growth {k r : ℕ} (g : Mx k r) (hg : g ∈ Nset k r) :
    1 + ‖(psiC g, psiR g)‖ ≤ ((r : ℝ) + 2) * Formalism.L2.SG.WuDecay.opn (Matrix.of g) ^ 2 := by
  have e : Formalism.L2.SG.WuDecay.opn (Matrix.of g) = Formalism.L2.SG.WuDecay.opn g := rfl
  rw [e]
  have h1 := aux_one_opn hg
  have nn : (0:ℝ) ≤ ((r : ℝ) + 1) * Formalism.L2.SG.WuDecay.opn g ^ 2 := by positivity
  have : ‖(psiC g, psiR g)‖ ≤ ((r : ℝ) + 1) * Formalism.L2.SG.WuDecay.opn g ^ 2 := by
    rw [Prod.norm_def]
    exact max_le ((pi_norm_le_iff_of_nonneg nn).2 (fun i => aux_psiCle hg i)) ((pi_norm_le_iff_of_nonneg nn).2 (fun a => aux_psiRle g a))
  have : 1 ≤ Formalism.L2.SG.WuDecay.opn g ^ 2 := by nlinarith
  nlinarith

theorem aux_cKsk {k r : ℕ} (x : CI k r → ℂ) (s : Fin r → ℝ) : (cK x s : Matrix (Fin r) (Fin r) ℂ)ᴴ = -cK x s := by
  ext a b
  rw [Matrix.neg_apply, Matrix.conjTranspose_apply]
  unfold WlocSk.NB.cK
  rcases lt_trichotomy a b with h | h | h
  · simp only [dif_pos h, dif_neg (lt_asymm h), star_neg, star_star]
  · subst h
    simp only [dif_neg (lt_irrefl _)]
    simp [Complex.ext_iff]
  · simp only [dif_pos h, dif_neg (lt_asymm h), star_neg, star_star, neg_neg]

theorem aux_herm {k r : ℕ} (E : Matrix (Fin (k+1)) (Fin r) ℂ) : (Eᴴ * dD k * E)ᴴ = Eᴴ * dD k * E := by
  have hd : (dD k)ᴴ = dD k := by
    unfold dD; rw [Matrix.diagonal_conjTranspose]; congr 1; funext j; simp only [Pi.star_apply]; split_ifs <;> simp
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hd, Matrix.mul_assoc]

theorem aux_mofphi {k r : ℕ} (x : CI k r → ℂ) (s : Fin r → ℝ) : mof (phi0 x s) = cM x s := by
  unfold WlocSk.NB.mof WlocSk.NB.phi0
  have f : bF (mkM (cA x) (cB x) (cC x s) (cE x) (cF x)) = cF x := by
    ext a b; exact aux_mk _ _ _ _ _ (Sum.inr (Sum.inr a)) (Sum.inr (Sum.inr b))
  have c : bC (mkM (cA x) (cB x) (cC x s) (cE x) (cF x)) = cC x s := by
    ext a b; exact aux_mk _ _ _ _ _ (Sum.inl a) (Sum.inr (Sum.inr b))
  rw [f, c]
  unfold WlocSk.NB.cC
  rw [← Matrix.mul_assoc, aux_FA, Matrix.one_mul]

theorem aux_kofphi {k r : ℕ} (x : CI k r → ℂ) (s : Fin r → ℝ) : (kof (phi0 x s) : Matrix (Fin r) (Fin r) ℂ) = cK x s := by
  rw [aux_kof_mat, aux_mofphi]
  unfold WlocSk.NB.cM
  have half : star (1/2 : ℂ) = 1/2 := by norm_num [Complex.ext_iff]
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, aux_herm, half, aux_cKsk]
  module

theorem aux_imM {k r : ℕ} (x : CI k r → ℂ) (s : Fin r → ℝ) (a : Fin r) : (cM x s a a).im = s a := by
  unfold WlocSk.NB.cM
  have h := congrFun (congrFun (aux_herm (cE x)) a) a
  rw [Matrix.conjTranspose_apply] at h
  have him : (((cE x)ᴴ * dD k * cE x) a a).im = 0 := by
    have := congrArg Complex.im h
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.sub_im, Complex.mul_im, him]
  have : (cK x s a a).im = s a := by
    unfold WlocSk.NB.cK
    rw [dif_neg (lt_irrefl _), dif_neg (lt_irrefl _)]
    simp
  rw [this]
  norm_num

theorem aux_right {k r : ℕ} (x : CI k r → ℂ) (s : Fin r → ℝ) : psiC (phi0 x s) = x ∧ psiR (phi0 x s) = s := by
  constructor
  · funext i
    rcases i with p | q | p
    · have h : phi0 x s (eI k r p.1.1) (eI k r p.1.2) = cA x p.1.1 p.1.2 := aux_mk _ _ _ _ _ (Sum.inl p.1.1) (Sum.inl p.1.2)
      show phi0 x s (eI k r p.1.1) (eI k r p.1.2) = _
      rw [h]
      unfold WlocSk.NB.cA
      rw [dif_pos p.2]
    · show phi0 x s (eI k r q.1) (wI k r q.2) = _
      exact aux_mk _ _ _ _ _ (Sum.inl q.1) (Sum.inr (Sum.inl q.2))
    · show kof (phi0 x s) p.1.1 p.1.2 = _
      rw [aux_kofphi]
      unfold WlocSk.NB.cK
      rw [dif_pos p.2]
  · funext a
    show (mof (phi0 x s) a a).im = s a
    rw [aux_mofphi, aux_imM]

theorem aux_prod {k r : ℕ} {m g : Mx k r} (hm : ColB m) (hg : ColB g) :
    bA (m * g) = bA m * bA g ∧ bB (m * g) = bA m * bB g + bB m ∧
    bC (m * g) = bA m * bC g + bB m * bE g + bC m * bF g ∧ bF (m * g) = bF m * bF g := by
  have e : m * g = (gb (bA m) (bB m) (bC m) (bE m) (bF m) * gb (bA g) (bB g) (bC g) (bE g) (bF g)).submatrix
      (WlocSk.NB.posE k r).symm (WlocSk.NB.posE k r).symm := by
    conv_lhs => rw [← aux_blocks hm, ← aux_blocks hg, aux_mk_sub, aux_mk_sub]
    rw [Matrix.submatrix_mul_equiv]
  have v : ∀ p q : WlocSk.NB.Ix k r, (m * g) (WlocSk.NB.pos k r p) (WlocSk.NB.pos k r q)
      = (gb (bA m) (bB m) (bC m) (bE m) (bF m) * gb (bA g) (bB g) (bC g) (bE g) (bF g)) p q := by
    intro p q
    have h : ∀ s, (WlocSk.NB.posE k r).symm (WlocSk.NB.pos k r s) = s := fun s => (WlocSk.NB.posE k r).symm_apply_apply s
    rw [e, Matrix.submatrix_apply, h, h]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext a b
    refine (v (Sum.inl a) (Sum.inl b)).trans ?_
    simp [gb, Matrix.mul_apply, Fintype.sum_sum_type]
  · ext a j
    refine (v (Sum.inl a) (Sum.inr (Sum.inl j))).trans ?_
    simp [gb, Matrix.mul_apply, Matrix.add_apply, Fintype.sum_sum_type, Matrix.one_apply]
  · ext a b
    refine (v (Sum.inl a) (Sum.inr (Sum.inr b))).trans ?_
    simp [gb, Matrix.mul_apply, Matrix.add_apply, Fintype.sum_sum_type, add_assoc]
  · ext a b
    refine (v (Sum.inr (Sum.inr a)) (Sum.inr (Sum.inr b))).trans ?_
    simp [gb, Matrix.mul_apply, Fintype.sum_sum_type]

theorem aux_mofmul {k r : ℕ} {m₀ g : Mx k r} (h0 : m₀ ∈ Nset k r) (hg : g ∈ Nset k r) :
    mof (m₀ * g) = mof g + (bF g)ᴴ * ((bF m₀)ᴴ * (bB m₀ * bE g + bC m₀ * bF g)) := by
  have c0 := aux_NsetColB h0
  have c1 := aux_NsetColB hg
  obtain ⟨_, _, hC, hF⟩ := aux_prod c0 c1
  have u := (aux_geqs c0 h0.1).1
  have u' : (bF m₀)ᴴ * bA m₀ = 1 := by
    have := congrArg Matrix.conjTranspose u
    simpa [Matrix.conjTranspose_mul] using this
  unfold WlocSk.NB.mof
  rw [hC, hF, Matrix.conjTranspose_mul, add_assoc, Matrix.mul_add, Matrix.mul_assoc, ← Matrix.mul_assoc ((bF m₀)ᴴ), u', Matrix.one_mul, Matrix.mul_assoc]
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants MeasureTheory
noncomputable section
open WlocSk WlocSk.NB
variable {k r : ℕ}
theorem _root_.solution {m₀ : Mx k r} (h0 : m₀ ∈ Nset k r) (x : CI k r → ℂ) (s : Fin r → ℝ) :
    psiC (m₀ * phi0 x s) = x + shG m₀ x ∧ psiR (m₀ * phi0 x s) = s + shH m₀ x  := by
  have c0 := aux_NsetColB h0
  have gN := aux_phiN x s
  have c1 := aux_NsetColB gN
  obtain ⟨hA, hB, _, _⟩ := aux_prod c0 c1
  have gA : bA (phi0 x s) = cA x := by ext a b; exact aux_mk _ _ _ _ _ (Sum.inl a) (Sum.inl b)
  have gB : bB (phi0 x s) = cB x := by ext a j; exact aux_mk _ _ _ _ _ (Sum.inl a) (Sum.inr (Sum.inl j))
  have gE : bE (phi0 x s) = cE x := by ext j b; exact aux_mk _ _ _ _ _ (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr b))
  have gF : bF (phi0 x s) = cF x := by ext a b; exact aux_mk _ _ _ _ _ (Sum.inr (Sum.inr a)) (Sum.inr (Sum.inr b))
  have unip : ∀ (a c : Fin r), c ≤ a → bA m₀ a c = if a = c then 1 else 0 := fun a c h => c0.aa a c h
  have split : ∀ (a : Fin r) (f : Fin r → ℂ), ∑ c, bA m₀ a c * f c = f a + ∑ c, if a < c then bA m₀ a c * f c else 0 := by
    intro a f
    have : ∀ c, bA m₀ a c * f c = (if a = c then f c else 0) + (if a < c then bA m₀ a c * f c else 0) := by
      intro c
      rcases lt_trichotomy c a with h | h | h
      · rw [unip a c h.le, if_neg (ne_of_gt h), if_neg (ne_of_gt h), if_neg (lt_asymm h)]; ring
      · subst h; rw [unip c c le_rfl, if_pos rfl, if_pos rfl, if_neg (lt_irrefl _)]; ring
      · rw [if_neg (ne_of_lt h), if_pos h, zero_add]
    rw [Finset.sum_congr rfl (fun c _ => this c), Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  have hmof : mof (m₀ * phi0 x s) = cM x s + dlt m₀ x := by
    rw [aux_mofmul h0 gN, aux_mofphi, gF, gE]
    rfl
  constructor
  · funext i
    rcases i with p | q | p
    · show bA (m₀ * phi0 x s) p.1.1 p.1.2 = x (Sum.inl p) + ∑ c, if p.1.1 < c then bA m₀ p.1.1 c * cA x c p.1.2 else 0
      rw [hA, gA, Matrix.mul_apply, split p.1.1 (fun c => cA x c p.1.2)]
      congr 1
      unfold WlocSk.NB.cA
      rw [dif_pos p.2]
    · show bB (m₀ * phi0 x s) q.1 q.2 = x (Sum.inr (Sum.inl q)) + ((∑ c, if q.1 < c then bA m₀ q.1 c * cB x c q.2 else 0) + bB m₀ q.1 q.2)
      rw [hB, gB, Matrix.add_apply, Matrix.mul_apply, split q.1 (fun c => cB x c q.2), add_assoc]
      rfl
    · show kof (m₀ * phi0 x s) p.1.1 p.1.2 = x (Sum.inr (Sum.inr p)) + (dlt m₀ x p.1.1 p.1.2 - star (dlt m₀ x p.1.2 p.1.1)) / 2
      have k1 : kof (m₀ * phi0 x s) p.1.1 p.1.2 = kof (phi0 x s) p.1.1 p.1.2 + (dlt m₀ x p.1.1 p.1.2 - star (dlt m₀ x p.1.2 p.1.1)) / 2 := by
        unfold WlocSk.NB.kof
        rw [hmof, aux_mofphi, Matrix.add_apply, Matrix.add_apply, star_add]
        ring
      have k2 : kof (phi0 x s) p.1.1 p.1.2 = x (Sum.inr (Sum.inr p)) := by
        have := congrFun (aux_right x s).1 (Sum.inr (Sum.inr p))
        exact this
      rw [k1, k2]
  · funext a
    show (mof (m₀ * phi0 x s) a a).im = s a + (dlt m₀ x a a).im
    rw [hmof, Matrix.add_apply, Complex.add_im, aux_imM]

