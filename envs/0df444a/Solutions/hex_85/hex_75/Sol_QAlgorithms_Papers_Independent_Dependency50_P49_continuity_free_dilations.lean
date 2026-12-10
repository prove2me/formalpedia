-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Dependency50.P49.continuity_free_dilations
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T18:13:21.115216+00:00
-- url     : https://prove2.me/submissions/b44d5285-c9be-4238-8086-50a98f36c9bb
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

/-
Copyright (c) 2026 Max Petersen (@mvp593). Released under Apache 2.0 license.
-/
import Definitions.hex_93.hex_69.Def_QAlgorithms_Papers_Independent_Dependency50_P49
import Theorems.hex_f7.hex_88.Thm_QAlgorithms_Papers_Independent_Dependency50_P49_sharp_dilation_epsilon
import Theorems.hex_3d.hex_91.Thm_QAlgorithms_Papers_Independent_Dependency50_P49_cbNorm_le_two_dilation

noncomputable section
open scoped Matrix ComplexConjugate ComplexOrder Kronecker Topology ENNReal
open Filter
open QAlgorithms.Papers.Independent.Information100.P75 (Mat)
open QAlgorithms.Papers.Independent.Information100.P30 (MatrixMap)
open QAlgorithms.Papers.Independent.Information100.P50 (coefficientMap)
open QAlgorithms.Papers.Independent.Information100.P08 (maximallyMixed)

attribute [local instance] Classical.propDecidable
attribute [local instance] Classical.decEq

open QAlgorithms.Papers.Independent.Dependency50.P49 in
lemma specNorm_nonneg' {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) :
    0 ≤ QAlgorithms.specNorm A := by
  unfold QAlgorithms.specNorm
  letI := Matrix.instL2OpNormedAddCommGroup (m := m) (n := n) (𝕜 := ℂ)
  exact norm_nonneg A

open QAlgorithms.Papers.Independent.Dependency50.P49 in
lemma specNorm_zero' {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] :
    QAlgorithms.specNorm (0 : Matrix m n ℂ) = 0 := by
  unfold QAlgorithms.specNorm
  letI := Matrix.instL2OpNormedAddCommGroup (m := m) (n := n) (𝕜 := ℂ)
  exact norm_zero

lemma schattenTop_eq {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ) :
    QAlgorithms.Papers.Independent.Information100.P50.schattenNorm (⊤:ℝ≥0∞) A =
      QAlgorithms.specNorm A := by
  simp [QAlgorithms.Papers.Independent.Information100.P50.schattenNorm]

open QAlgorithms.Papers.Independent.Dependency50.P49 in
lemma zero_mem_cbSet {a b : ℕ}
    (T1 T2 : MatrixMap (Fin b) (Fin a)) :
    (0:ℝ) ∈ {v : ℝ | ∃ (m : ℕ) (X : Matrix (Fin m × Fin b) (Fin m × Fin b) ℂ),
      QAlgorithms.Papers.Independent.Information100.P50.schattenNorm (⊤:ℝ≥0∞) X ≤ 1 ∧
      v = QAlgorithms.Papers.Independent.Information100.P50.schattenNorm (⊤:ℝ≥0∞)
        (QAlgorithms.Papers.Independent.Information100.P50.amplify (T1-T2) m X)} := by
  refine ⟨1, 0, ?_, ?_⟩
  · have : QAlgorithms.Papers.Independent.Information100.P50.schattenNorm (⊤:ℝ≥0∞)
        (0 : Matrix (Fin 1 × Fin b) (Fin 1 × Fin b) ℂ) = 0 := by
      simp [schattenTop_eq, specNorm_zero']
    rw [this]; norm_num
  · have h0 : QAlgorithms.idTensorSuperop
        ((T1 - T2) : MatrixMap (Fin b) (Fin a))
        (0 : Matrix (Fin 1 × Fin b) (Fin 1 × Fin b) ℂ) = 0 := by
      have hz : (fun X : Matrix (Fin 1 × Fin b) (Fin 1 × Fin b) ℂ =>
          QAlgorithms.idTensorSuperop
            ((T1 - T2) : MatrixMap (Fin b) (Fin a)) X) 0 = 0 := by
        simp only [QAlgorithms.idTensorSuperop]
        ext p q
        simp only [Matrix.of_apply]
        have hzi : (Matrix.of fun i i' => (0 : Matrix (Fin 1 × Fin b) (Fin 1 × Fin b) ℂ) (p.1, i) (q.1, i')) = (0 : Matrix (Fin b) (Fin b) ℂ) := by
          ext i i'; simp
        change (T1 - T2) (Matrix.of fun i i' => (0 : Matrix (Fin 1 × Fin b) (Fin 1 × Fin b) ℂ) (p.1, i) (q.1, i')) p.2 q.2 = 0
        rw [hzi]; simp
      exact hz
    simp [schattenTop_eq, QAlgorithms.Papers.Independent.Information100.P50.amplify,
      specNorm_zero', h0]

open QAlgorithms.Papers.Independent.Dependency50.P49 in
lemma cbNorm_nonneg' {a b : ℕ} (T1 T2 : MatrixMap (Fin b) (Fin a)) :
    0 ≤ QAlgorithms.Papers.Independent.Information100.P50.cbNorm (⊤:ℝ≥0∞) (T1 - T2) := by
  unfold QAlgorithms.Papers.Independent.Information100.P50.cbNorm
  by_cases hbd : BddAbove {v : ℝ | ∃ (m : ℕ) (X : Matrix (Fin m × Fin b) (Fin m × Fin b) ℂ),
      QAlgorithms.Papers.Independent.Information100.P50.schattenNorm (⊤:ℝ≥0∞) X ≤ 1 ∧
      v = QAlgorithms.Papers.Independent.Information100.P50.schattenNorm (⊤:ℝ≥0∞)
        (QAlgorithms.Papers.Independent.Information100.P50.amplify (T1-T2) m X)}
  · exact le_csSup hbd (zero_mem_cbSet T1 T2)
  · rw [Real.sSup_of_not_bddAbove hbd]

theorem solution {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (T1 T2 : MatrixMap (Fin b) (Fin a))
    (hT1 : QAlgorithms.Papers.Independent.Dependency50.P49.IsQuantumChannel T1)
    (hT2 : QAlgorithms.Papers.Independent.Dependency50.P49.IsQuantumChannel T2) :
    QAlgorithms.Papers.Independent.Dependency50.P49.dilationDistance T1 T2 ^ 2 ≤
        QAlgorithms.Papers.Independent.Information100.P50.cbNorm (⊤:ℝ≥0∞) (T1 - T2) ∧
      QAlgorithms.Papers.Independent.Information100.P50.cbNorm (⊤:ℝ≥0∞) (T1 - T2) ≤
        2 * QAlgorithms.Papers.Independent.Dependency50.P49.dilationDistance T1 T2 := by
  set S := {d : ℝ | ∃ (e : ℕ), 0 < e ∧
    ∃ V1 V2 : Matrix (Fin b × Fin e) (Fin a) ℂ,
      QAlgorithms.Papers.Independent.Information100.P71.IsStinespring
        (QAlgorithms.Papers.Independent.Dependency50.P49.traceDual T1) V1 ∧
      QAlgorithms.Papers.Independent.Information100.P71.IsStinespring
        (QAlgorithms.Papers.Independent.Dependency50.P49.traceDual T2) V2 ∧
      d = QAlgorithms.specNorm (V1 - V2)} with hS
  have hSnn : ∀ d ∈ S, 0 ≤ d := by
    rintro d ⟨e, he, V1, V2, h1, h2, rfl⟩
    exact specNorm_nonneg' _
  have hSbdd : BddBelow S := ⟨0, fun d hd => hSnn d hd⟩
  have hcbnn := cbNorm_nonneg' T1 T2
  obtain ⟨e0, he0, V10, V20, h10, h20, -⟩ :=
    QAlgorithms.Papers.Independent.Dependency50.P49.sharp_dilation_epsilon
      ha hb T1 T2 hT1 hT2 1 one_pos
  have hSne : S.Nonempty :=
    ⟨QAlgorithms.specNorm (V10 - V20),
      e0, he0, V10, V20, h10, h20, rfl⟩
  have hle2 : QAlgorithms.Papers.Independent.Information100.P50.cbNorm (⊤:ℝ≥0∞) (T1 - T2) ≤
      2 * QAlgorithms.Papers.Independent.Dependency50.P49.dilationDistance T1 T2 := by
    have hall : ∀ d ∈ S,
        QAlgorithms.Papers.Independent.Information100.P50.cbNorm (⊤:ℝ≥0∞) (T1 - T2) ≤ 2 * d := by
      rintro d ⟨e, he, V1, V2, h1, h2, rfl⟩
      exact QAlgorithms.Papers.Independent.Dependency50.P49.cbNorm_le_two_dilation
        he T1 T2 hT1 hT2 V1 V2 h1 h2
    have := le_csInf hSne (s := S)
      (a := QAlgorithms.Papers.Independent.Information100.P50.cbNorm (⊤:ℝ≥0∞) (T1 - T2) / 2) (by
      rintro d hd; linarith [hall d hd])
    have hdd : QAlgorithms.Papers.Independent.Dependency50.P49.dilationDistance T1 T2 = sInf S := rfl
    rw [hdd]; linarith
  have hdnn : 0 ≤ QAlgorithms.Papers.Independent.Dependency50.P49.dilationDistance T1 T2 := by
    rw [show QAlgorithms.Papers.Independent.Dependency50.P49.dilationDistance T1 T2 = sInf S from rfl]
    exact Real.sInf_nonneg (fun d hd => hSnn d hd)
  have hdsqrt : QAlgorithms.Papers.Independent.Dependency50.P49.dilationDistance T1 T2 ≤
      Real.sqrt (QAlgorithms.Papers.Independent.Information100.P50.cbNorm (⊤:ℝ≥0∞) (T1 - T2)) := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨e, he, V1, V2, h1, h2, hle⟩ :=
      QAlgorithms.Papers.Independent.Dependency50.P49.sharp_dilation_epsilon
        ha hb T1 T2 hT1 hT2 ε hε
    have hmem : QAlgorithms.specNorm (V1 - V2) ∈ S :=
      ⟨e, he, V1, V2, h1, h2, rfl⟩
    have hdd : QAlgorithms.Papers.Independent.Dependency50.P49.dilationDistance T1 T2 = sInf S := rfl
    rw [hdd]
    exact le_trans (csInf_le hSbdd hmem) hle
  refine ⟨?_, hle2⟩
  have hsq : QAlgorithms.Papers.Independent.Dependency50.P49.dilationDistance T1 T2 ^ 2 ≤
      Real.sqrt (QAlgorithms.Papers.Independent.Information100.P50.cbNorm (⊤:ℝ≥0∞) (T1 - T2)) ^ 2 :=
    pow_le_pow_left₀ hdnn hdsqrt 2
  rwa [Real.sq_sqrt hcbnn] at hsq

end
