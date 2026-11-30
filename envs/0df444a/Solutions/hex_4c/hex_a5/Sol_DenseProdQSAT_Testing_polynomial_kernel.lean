-- Prove2me | solution 1 for DenseProdQSAT.Testing.polynomial_kernel
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:32:17.512596+00:00
-- url     : https://prove2.me/submissions/ab6c0a5b-e134-44c5-a66d-a60e070d3307

import Definitions.hex_12.hex_75.Def_DenseProdQSAT_Testing_Extension
import Definitions.hex_4f.hex_6a.Def_DenseProdQSAT_Testing_Algebra
set_option autoImplicit false

open DenseProdQSAT.Testing

namespace PK

/-- Supports relevant to the extension space on `X` over `F`. -/
abbrev RelSupp (n k : ℕ) (F X : Finset (Fin n)) :=
  {S : Supports n k // X ⊆ S.val ∧ S.val ⊆ F ∪ X}

abbrev RowIdx (n k d : ℕ) (F X : Finset (Fin n)) := Σ S : RelSupp n k F X, Config d S.1.val

def restr {n d : ℕ} {X S : Finset (Fin n)} (h : X ⊆ S) (a : Config d S) : Config d X :=
  fun x => a ⟨x.1, h x.2⟩

lemma mem_F_of {n : ℕ} {F X S : Finset (Fin n)} (hS : S ⊆ F ∪ X) (z : ↥(S \ X)) :
    (z : Fin n) ∈ F := by
  have h := Finset.mem_sdiff.mp z.2
  rcases Finset.mem_union.mp (hS h.1) with h' | h'
  · exact h'
  · exact absurd h' h.2

noncomputable def linForm {n d : ℕ} {F : Finset (Fin n)} (z : F) (j : Fin d) :
    MvPolynomial (AmplitudeIndex d F) ℂ :=
  MvPolynomial.X (z, j, false) + MvPolynomial.C Complex.I * MvPolynomial.X (z, j, true)

noncomputable def amp {n d : ℕ} {F X S : Finset (Fin n)} (hS : S ⊆ F ∪ X) (a : Config d S) :
    MvPolynomial (AmplitudeIndex d F) ℂ :=
  ∏ z : ↥(S \ X), linForm ⟨z.1, mem_F_of hS z⟩ (a ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩)

noncomputable def entry {n k d : ℕ} (Φ : Instance n k d) (F X : Finset (Fin n))
    (row : RowIdx n k d F X) (b : Config d X) : MvPolynomial (AmplitudeIndex d F) ℂ :=
  ∑ a : Config d row.1.1.val, MvPolynomial.C (Φ.projector row.1.1 row.2 a) *
    (if restr row.1.2.1 a = b then amp row.1.2.2 a else 0)

lemma linForm_homog {n d : ℕ} {F : Finset (Fin n)} (z : F) (j : Fin d) :
    (linForm z j).IsHomogeneous 1 :=
  (MvPolynomial.isHomogeneous_X ℂ _).add ((MvPolynomial.isHomogeneous_X ℂ _).C_mul _)

lemma amp_homog {n d : ℕ} {F X S : Finset (Fin n)} (hS : S ⊆ F ∪ X) (a : Config d S) :
    (amp hS a).IsHomogeneous (S \ X).card := by
  have h := MvPolynomial.IsHomogeneous.prod (Finset.univ : Finset ↥(S \ X))
    (fun z => linForm ⟨z.1, mem_F_of hS z⟩ (a ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩))
    (fun _ => 1) (fun z _ => linForm_homog _ _)
  simpa [amp] using h

lemma entry_homog {n k d : ℕ} (Φ : Instance n k d) (F X : Finset (Fin n))
    (row : RowIdx n k d F X) (b : Config d X) :
    (entry Φ F X row b).IsHomogeneous (row.1.1.val \ X).card := by
  unfold entry
  apply MvPolynomial.IsHomogeneous.sum
  intro a _
  apply MvPolynomial.IsHomogeneous.C_mul
  split_ifs
  · exact amp_homog _ _
  · exact MvPolynomial.isHomogeneous_zero _ _ _

lemma eval_linForm {n d : ℕ} (F : Finset (Fin n)) (ψ : States n d) (z : F) (j : Fin d) :
    MvPolynomial.eval (fun a => (RealAmplitudes F ψ a : ℂ)) (linForm z j) = ψ z j := by
  simp only [linForm, MvPolynomial.eval_add, MvPolynomial.eval_X, MvPolynomial.eval_mul,
    MvPolynomial.eval_C, RealAmplitudes]
  simp only [Bool.false_eq_true, if_false, if_true]
  rw [mul_comm]
  exact Complex.re_add_im _

lemma eval_amp {n d : ℕ} {F X S : Finset (Fin n)} (hS : S ⊆ F ∪ X) (ψ : States n d)
    (a : Config d S) :
    MvPolynomial.eval (fun a => (RealAmplitudes F ψ a : ℂ)) (amp hS a) =
      ∏ z : ↥(S \ X), ψ z (a ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩) := by
  simp only [amp, MvPolynomial.eval_prod, eval_linForm]

/-- The row identity: evaluating the polynomial matrix and applying it to `u` yields the
coordinates of `Π_S (u ⊗ ψ_{S∖X})`. -/
lemma row_identity {n k d : ℕ} (Φ : Instance n k d) (F X : Finset (Fin n)) (ψ : States n d)
    (row : RowIdx n k d F X) (u : QVector d X) :
    ∑ b, MvPolynomial.eval (fun a => (RealAmplitudes F ψ a : ℂ)) (entry Φ F X row b) * u b =
      ((Φ.projector row.1.1).mulVec (MixedTensor X row.1.1.val row.1.2.1 ψ u)) row.2 := by
  classical
  simp only [entry, MvPolynomial.eval_sum, MvPolynomial.eval_mul, MvPolynomial.eval_C,
    apply_ite (MvPolynomial.eval _), MvPolynomial.eval_zero, eval_amp, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [Matrix.mulVec, dotProduct, MixedTensor, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  simp only [mul_ite, ite_mul, map_zero, mul_zero, zero_mul]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true]
  unfold restr
  ring

end PK

theorem solution {n k d : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) (hd : 1 ≤ d)
    (Φ : Instance n k d) (F X : Finset (Fin n))
    (hXF : X ⊆ Finset.univ \ F) (hX : X.Nonempty) (hXk : X.card ≤ k - 1) :
    ∃ (r : ℕ) (M : Matrix (Fin r) (Config d X)
      (MvPolynomial (AmplitudeIndex d F) ℂ)),
      (∀ a b, ∃ e : ℕ, e ≤ k ∧ (M a b).IsHomogeneous e) ∧
      ∀ ψ : States n d, SatisfiesOn Φ F ψ →
        ExtensionSpace Φ F X ψ = LinearMap.ker (Matrix.toLin'
          (M.map (MvPolynomial.eval (fun a => (RealAmplitudes F ψ a : ℂ))))) := by
  classical
  obtain ⟨eq⟩ : Nonempty (PK.RowIdx n k d F X ≃ Fin (Fintype.card (PK.RowIdx n k d F X))) :=
    ⟨Fintype.equivFin _⟩
  refine ⟨Fintype.card (PK.RowIdx n k d F X),
    Matrix.of fun i b => PK.entry Φ F X (eq.symm i) b, ?_, ?_⟩
  · intro i b
    refine ⟨((eq.symm i).1.1.val \ X).card, ?_, ?_⟩
    · exact (Finset.card_le_card Finset.sdiff_subset).trans (eq.symm i).1.1.2.2
    · simp only [Matrix.of_apply]; exact PK.entry_homog Φ F X _ b
  · intro ψ _
    ext u
    rw [LinearMap.mem_ker, Matrix.toLin'_apply]
    unfold ExtensionSpace
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply, Matrix.toLin'_apply]
    constructor
    · intro h
      funext i
      have hrow := PK.row_identity Φ F X ψ (eq.symm i) u
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, Pi.zero_apply]
      rw [hrow, h (eq.symm i).1.1 (eq.symm i).1.2.1 (eq.symm i).1.2.2]
      rfl
    · intro h S hXS hSF
      funext c
      have hrow := PK.row_identity Φ F X ψ ⟨⟨S, hXS, hSF⟩, c⟩ u
      have hi := congrFun h (eq ⟨⟨S, hXS, hSF⟩, c⟩)
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, Pi.zero_apply,
        Equiv.symm_apply_apply] at hi
      rw [← hrow]
      exact hi
