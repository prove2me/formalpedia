-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P36.forgetting_outcome
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:46:52.188503+00:00
-- url     : https://prove2.me/submissions/966a693a-e868-4ee4-aec3-3af87dc2cd39

import Definitions.hex_08.hex_e8.Def_QAlgorithms_Papers_Independent_Intakethird100_P36

noncomputable section

open scoped BigOperators ENNReal ComplexConjugate ComplexOrder
open QAlgorithms.Papers.Independent.Intakethird100.P36
open QAlgorithms.Papers.Independent.Information100.P56 (IsLaw)

attribute [local instance] Classical.propDecidable

variable {d r s df rf sf m : ℕ}

private lemma total_of_common {A : AssemblageBlocks d r s} (hs : 0 < s)
    {B : Matrix (Fin d) (Fin d) ℂ} (h : ∀ x, ∑ a, A a x = B) :
    bobTotal A = B := by
  have hn : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  simp only [bobTotal, h, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hn, one_smul]

private lemma norm_sum {A : AssemblageBlocks d r s} (h : IsNormalized A) (x : Fin s) :
    ∑ a, A a x = bobTotal A :=
  (total_of_common h.1.2.2.1 (fun y => h.1.2.2.2.2.1 y x)).symm

private lemma normalized_of_common {A : AssemblageBlocks d r s}
    (hd : 0 < d) (hr : 0 < r) (hs : 0 < s) (hp : ∀ a x, (A a x).PosSemidef)
    {B : Matrix (Fin d) (Fin d) ℂ} (h : ∀ x, ∑ a, A a x = B) (ht : B.trace.re = 1) :
    IsNormalized A := by
  have hm : assemblageMass A = 1 := by
    rw [assemblageMass, total_of_common hs h, ht]
  exact ⟨⟨hd, hr, hs, hp, fun x y => (h x).trans (h y).symm,
    hm.symm ▸ zero_le_one, hm.le⟩, hm⟩

private lemma convex_measure {S : SteeringMeasure} (hc : MeasureConvexity S) :
    ConvexOn ℝ {A : AssemblageBlocks d r s | IsNormalized A} (S d r s) := by
  constructor
  · intro A hA B hB u v hu hv huv
    change IsNormalized A at hA
    change IsNormalized B at hB
    refine normalized_of_common hA.1.1 hA.1.2.1 hA.1.2.2.1 ?_
      (B := u • bobTotal A + v • bobTotal B) ?_ ?_
    · intro a x
      exact ((hA.1.2.2.2.1 a x).smul hu).add ((hB.1.2.2.2.1 a x).smul hv)
    · intro x
      simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, ← Finset.smul_sum,
        norm_sum hA, norm_sum hB]
    · simp only [Matrix.trace_add, Matrix.trace_smul, Complex.add_re, Complex.smul_re]
      change u * assemblageMass A + v * assemblageMass B = 1
      rw [hA.2, hB.2, mul_one, mul_one, huv]
  · intro A hA B hB u v hu hv huv
    have hv' : v = 1 - u := by linarith
    rw [hv']
    exact hc d r s A B u hA hB hu (by linarith)

private lemma law_smul {n : ℕ} {p : Fin n → ℝ} (hp : IsLaw p)
    (B : Matrix (Fin d) (Fin d) ℂ) : ∑ i, (p i : ℂ) • B = B := by
  rw [← Finset.sum_smul, ← Complex.ofReal_sum, hp.2, Complex.ofReal_one, one_smul]

private lemma branch_sum (P : SteeringProtocol d r s df rf sf m)
    {rho : AssemblageBlocks d r s} (hrho : IsNormalized rho) (w : Fin m) (xf : Fin sf) :
    ∑ af, protocolBranch P rho w af xf =
      P.kraus w * bobTotal rho * (P.kraus w).conjTranspose := by
  unfold protocolBranch
  rw [Finset.sum_comm]
  refine Eq.trans ?_ (law_smul (P.input_law w xf) _)
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm, ← norm_sum hrho x, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  exact law_smul (P.output_law w a x xf) _

private lemma branch_info (P : SteeringProtocol d r s df rf sf m)
    {rho : AssemblageBlocks d r s} (hrho : IsNormalized rho) (w : Fin m) :
    let A := protocolBranch P rho w
    let p := steeringBranchProbability P rho w
    0 ≤ p ∧ (p = 0 → A = 0) ∧
      (0 < p → IsNormalized (normalizeAssemblage A) ∧ p • normalizeAssemblage A = A) := by
  intro A p
  let B := P.kraus w * bobTotal rho * (P.kraus w).conjTranspose
  obtain ⟨_, _, _, hd, hr, hs⟩ := P.dimensions
  have hsum : ∀ x, ∑ a, A a x = B := branch_sum P hrho w
  have hmass : assemblageMass A = p := by
    rw [assemblageMass, total_of_common hs hsum]; rfl
  have hpsd : ∀ a x, (A a x).PosSemidef := by
    intro af xf
    refine Matrix.posSemidef_sum _ fun x _ => Matrix.posSemidef_sum _ fun a _ => ?_
    exact (((hrho.1.2.2.2.1 a x).mul_mul_conjTranspose_same (P.kraus w)).smul
      (Complex.zero_le_real.mpr ((P.input_law w xf).1 x))).smul
        (Complex.zero_le_real.mpr ((P.output_law w a x xf).1 af))
  have hB : B.PosSemidef := by
    rw [← hsum ⟨0, hs⟩]
    exact Matrix.posSemidef_sum _ fun a _ => hpsd a _
  refine ⟨(Complex.nonneg_iff.mp hB.trace_nonneg).1, ?_, ?_⟩
  · intro hz
    funext a x
    have ht : ∑ b, (A b x).trace = 0 := by
      rw [← Matrix.trace_sum, hsum]
      exact Complex.ext hz (Complex.nonneg_iff.mp hB.trace_nonneg).2.symm
    exact (hpsd a x).trace_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun b _ => (hpsd b x).trace_nonneg)).mp ht a
        (Finset.mem_univ a))
  · intro hp
    have hn : normalizeAssemblage A = p⁻¹ • A := by
      funext a x
      rw [normalizeAssemblage, hmass, ← Complex.ofReal_inv]
      rfl
    rw [hn]
    refine ⟨normalized_of_common hd hr hs ?_ (B := p⁻¹ • B) ?_ ?_, smul_inv_smul₀ hp.ne' A⟩
    · exact fun a x => (hpsd a x).smul (inv_nonneg.mpr hp.le)
    · intro x
      simp only [Pi.smul_apply, ← Finset.smul_sum, hsum]
    · rw [Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
      exact inv_mul_cancel₀ hp.ne'

private lemma prob_sum (P : SteeringProtocol d r s df rf sf m) (hc : P.Complete)
    {rho : AssemblageBlocks d r s} (hrho : IsNormalized rho) :
    ∑ w, steeringBranchProbability P rho w = 1 := by
  calc
    _ = ∑ w, ((P.kraus w).conjTranspose * P.kraus w * bobTotal rho).trace.re := by
      apply Finset.sum_congr rfl
      intro w _
      rw [steeringBranchProbability, Matrix.trace_mul_cycle]
    _ = 1 := by
      unfold SteeringProtocol.Complete at hc
      rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, hc, Matrix.one_mul]
      exact hrho.2

theorem solution (S : SteeringMeasure) (hmono : StrongMonotonicity S)
    (hconv : MeasureConvexity S) (P : SteeringProtocol d r s df rf sf m)
    (hcomplete : P.Complete) (rho : AssemblageBlocks d r s) (hrho : IsNormalized rho) :
    S df rf sf (protocolAction P rho) ≤ S d r s rho := by
  let p := steeringBranchProbability P rho
  let A := protocolBranch P rho
  let N := fun w => normalizeAssemblage (A w)
  let t := Finset.univ.filter (fun w => 0 < p w)
  have pos : ∀ w ∈ t, 0 < p w := fun w hw => (Finset.mem_filter.mp hw).2
  have hz (w : Fin m) (hw : ¬ 0 < p w) : p w = 0 :=
    le_antisymm (not_lt.mp hw) (branch_info P hrho w).1
  have hp : ∑ w ∈ t, p w = 1 := by
    rw [Finset.sum_filter]
    refine Eq.trans ?_ (prob_sum P hcomplete hrho)
    apply Finset.sum_congr rfl
    intro w _
    split
    · rfl
    · exact (hz w ‹_›).symm
  have hout : protocolAction P rho = ∑ w ∈ t, p w • N w := by
    rw [Finset.sum_filter]
    calc
      _ = ∑ w, A w := by
        funext a x
        simp only [Finset.sum_apply, protocolAction, A]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro w _
        split
        · exact ((branch_info P hrho w).2.2 ‹_›).2.symm
        · exact (branch_info P hrho w).2.1 (hz w ‹_›)
  rw [hout]
  calc
    _ ≤ ∑ w ∈ t, p w • S df rf sf (N w) :=
      (convex_measure hconv).map_sum_le (fun w hw => (pos w hw).le) hp
        (fun w hw => ((branch_info P hrho w).2.2 (pos w hw)).1)
    _ = ∑ w, measureBranch S P rho w := by
      rw [Finset.sum_filter]
      rfl
    _ ≤ _ := hmono d r s df rf sf m P rho hrho hcomplete

end
