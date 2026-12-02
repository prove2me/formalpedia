-- Prove2me | solution 1 for SparseSDP.TwoSided.gap_regret_eq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T15:01:28.356344+00:00
-- url     : https://prove2.me/submissions/3a2092e4-7f58-437c-ad00-9dae4900f8b6

import Definitions.hex_ff.hex_66.Def_SparseSDP_TwoSided_Trajectory
open Matrix
namespace SparseSDP.TwoSided
lemma eigset_eq_spectrum {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι 𝕜) :
    {μ : ℝ | ∃ v : ι → 𝕜, v ≠ 0 ∧ A *ᵥ v = (μ : 𝕜) • v} = spectrum ℝ A := by
  ext μ
  rw [← spectrum.algebraMap_mem_iff 𝕜, ← Matrix.spectrum_toLin',
    ← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · rintro ⟨v, hv, he⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr he, hv⟩
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    exact ⟨v, hv.2, hv.apply_eq_smul⟩

lemma lamMax_eq_sSup_spectrum {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι 𝕜) : lamMax A = sSup (spectrum ℝ A) := by
  rw [lamMax, eigset_eq_spectrum]

lemma hs_smul_l {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι]
    (a : ℝ) (A X : Matrix ι ι 𝕜) : hs (a • A) X = a * hs A X := by
  simp [hs, Matrix.smul_mul, RCLike.smul_re]

end SparseSDP.TwoSided
open Matrix
open scoped Matrix.Norms.L2Operator
namespace SparseSDP.TwoSided
lemma lamMax_smul_pos {d : ℕ} [NeZero d] (A : Mat d) (hA : A.IsHermitian)
    (a : ℝ) (ha : 0 < a) : lamMax (a • A)=a*lamMax A := by
  rw [lamMax_eq_sSup_spectrum,lamMax_eq_sSup_spectrum,
    spectrum.smul_eq_smul a A ⟨_,hA.eigenvalues_mem_spectrum_real (0 : Fin d)⟩,
    Real.sSup_smul_of_nonneg ha.le]
  rfl

lemma minOver_mul {k : ℕ} [NeZero k] (a : ℝ) (ha : 0 ≤ a) (f : Fin k → ℝ) :
    minOver (fun j => a*f j)=a*minOver f := by
  unfold minOver
  apply le_antisymm
  · obtain ⟨j,hj,he⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
    rw [he]
    exact Finset.inf'_le _ hj
  · apply Finset.le_inf'
    intro j hj
    exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ hj) ha

lemma hs_add_r_real {d : ℕ} (A X Y : Mat d) : hs A (X+Y)=hs A X+hs A Y := by
  simp [hs,Matrix.mul_add]
lemma hs_smul_r_real {d : ℕ} (a : ℝ) (A X : Mat d) : hs A (a • X)=a*hs A X := by
  simp [hs,Matrix.mul_smul,Matrix.trace_smul]
lemma hs_list_sum {d : ℕ} {α : Type} (A : Mat d) (xs : List α) (f : α → Mat d) :
    hs A (xs.map f).sum=(xs.map (fun x => hs A (f x))).sum := by
  induction xs with
  | nil => simp [hs]
  | cons i xs ih => simpa [hs_add_r_real] using congrArg (fun z => hs A (f i)+z) ih

lemma adj_basis {d k : ℕ} (M : Fin k → Mat d) (j : Fin k) :
    adj M (Pi.single j 1)=M j := by
  simp [adj,Pi.single_apply,ite_smul]

lemma adj_add {d k : ℕ} (M : Fin k → Mat d) (x y : Vec k) : adj M (x+y)=adj M x+adj M y := by
  simp [adj,add_smul,Finset.sum_add_distrib]
lemma adj_smul {d k : ℕ} (M : Fin k → Mat d) (a : ℝ) (y : Vec k) :
    adj M (a • y)=a • adj M y := by
  simp [adj,mul_smul,Finset.smul_sum]
lemma adj_list_sum {d k : ℕ} {α : Type} (M : Fin k → Mat d) (xs : List α) (f : α → Vec k) :
    adj M (xs.map f).sum=(xs.map (fun x => adj M (f x))).sum := by
  induction xs with
  | nil => simp [adj]
  | cons i xs ih => simpa [adj_add] using congrArg (fun z => adj M (f i)+z) ih

lemma gap_regret_identity {d k : ℕ} [NeZero d] [NeZero k] (M : Fin k → Mat d)
    (hM : ∀ j,(M j).IsHermitian) (R r : ℝ) (rs : List (Round d k)) (hT : 0 < rs.length) :
    gap M R r (Xout R rs) (zout r rs)=(EX M R r rs+Ey M R r rs)/rs.length := by
  have hN : (0 : ℝ) < rs.length := by exact_mod_cast hT
  have hA : ((rs.map (gain M r)).sum).IsHermitian := by
    have hh : ∀ ys : List (Round d k), ((ys.map (gain M r)).sum).IsHermitian := by
      intro ys
      induction ys with
      | nil => simp
      | cons x ys ih =>
        change (r • M x.J+(ys.map (gain M r)).sum).IsHermitian
        exact ((hM x.J).smul (IsSelfAdjoint.all r)).add ih
    exact hh rs
  have hadj : adj M (zout r rs)=(1/(rs.length : ℝ)) • (rs.map (gain M r)).sum := by
    rw [zout,adj_smul,adj_list_sum]
    simp_rw [adj_basis]
    rw [show r/(rs.length : ℝ)=(1/(rs.length : ℝ))*r by ring,← smul_smul]
    congr 1
    rw [List.smul_sum]
    simp only [List.map_map,Function.comp_def]
    rfl
  have hmin : minOver (fun j => hs (M j) (Xout R rs))=
      (1/(rs.length : ℝ))*minOver (fun j => (rs.map (fun x => cTil M R x j)).sum) := by
    simp_rw [Xout,hs_smul_r_real,hs_list_sum]
    exact minOver_mul _ (by positivity) _
  rw [gap,hadj,lamMax_smul_pos _ hA _ (by positivity),hmin]
  unfold EX Ey
  have he : (rs.map (fun x => hs (gain M r x) (Xtil R x))).sum=
      r*(rs.map (fun x => cTil M R x x.J)).sum := by
    simp_rw [gain,hs_smul_l]
    rw [← List.sum_map_mul_left]
    rfl
  rw [he]
  ring
end SparseSDP.TwoSided

theorem solution {d k : ℕ} [NeZero d] [NeZero k]
    (M : Fin k → SparseSDP.TwoSided.Mat d) (hM : ∀ j, (M j).IsHermitian) (R r : ℝ)
    (rs : List (SparseSDP.TwoSided.Round d k)) (hT : 0 < rs.length) :
    SparseSDP.TwoSided.gap M R r (SparseSDP.TwoSided.Xout R rs)
      (SparseSDP.TwoSided.zout r rs) =
      (SparseSDP.TwoSided.EX M R r rs + SparseSDP.TwoSided.Ey M R r rs) / rs.length  := by
  exact SparseSDP.TwoSided.gap_regret_identity M hM R r rs hT
