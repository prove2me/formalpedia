-- Prove2me | solution 1 for Noncomputability.Advances.Strong.pauli_transfer
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-14T07:19:15.465239+00:00
-- url     : https://prove2.me/submissions/a8d3e3e3-fdff-4dcf-8876-5d5ab477d3eb

import Definitions.hex_3f.hex_ca.Def_NCCode06
import Mathlib.Algebra.Star.Rat
import Mathlib.Tactic.NoncommRing
import Definitions.hex_66.hex_80.Def_NCInterfaces
import Definitions.hex_aa.hex_8a.Def_NCOverlap
import Mathlib.Data.Nat.Log

/- Advances.Strong.Padding -/
section
/-!
# Zero padding of channel outputs

The same coordinate injection acts on every Kraus operator. It preserves
the original entries of the Choi matrix and adds only zero entries.
At every block length the padded output is an isometric image of the
original output, including for entangled inputs.
-/

open Nonadditivity.Channels Nonadditivity.Entropy Nonadditivity.RegularizedHolevo
open scoped Kronecker Matrix

namespace Noncomputability.Advances.Strong

/-- The matrix whose column `a` is the computational basis vector at `e a`. -/
noncomputable def outputInclusion {ο D : Type} [DecidableEq D] (e : ο ↪ D) :
    Matrix D ο ℂ :=
  (1 : Matrix D D ℂ).submatrix id e

theorem outputInclusion_isometry {ο D : Type} [DecidableEq ο] [Fintype D]
    [DecidableEq D] (e : ο ↪ D) :
    (outputInclusion e)ᴴ * outputInclusion e = 1 := by
  rw [outputInclusion, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one,
    ← Matrix.submatrix_mul _ _ e id e Function.bijective_id,
    Matrix.one_mul, Matrix.submatrix_one_embedding]

variable {ι ο D κ : Type} [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]
  [Fintype D] [DecidableEq D] [Fintype κ]

/-- Embed a channel's output in the coordinates selected by `e`. -/
noncomputable def padOutput (T : KrausChannel ι ο κ) (e : ο ↪ D) : KrausChannel ι D κ where
  kraus k := outputInclusion e * T.kraus k
  complete := by
    have h (k : κ) : (outputInclusion e * T.kraus k)ᴴ * (outputInclusion e * T.kraus k) =
        (T.kraus k)ᴴ * T.kraus k := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (outputInclusion e)ᴴ, outputInclusion_isometry, Matrix.one_mul]
    simp only [h, T.complete]

theorem padOutput_map (T : KrausChannel ι ο κ) (e : ο ↪ D) (X : Matrix ι ι ℂ) :
    (padOutput T e).map X = outputInclusion e * T.map X * (outputInclusion e)ᴴ := by
  simp only [KrausChannel.map, padOutput, Matrix.conjTranspose_mul, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.mul_assoc]

theorem padOutput_map_apply (T : KrausChannel ι ο κ) (e : ο ↪ D) (X : Matrix ι ι ℂ)
    (a b : ο) : (padOutput T e).map X (e a) (e b) = T.map X a b := by
  rw [padOutput_map]
  simp [Matrix.mul_apply, outputInclusion, Matrix.one_apply]

theorem padOutput_map_eq_zero (T : KrausChannel ι ο κ) (e : ο ↪ D) (X : Matrix ι ι ℂ)
    (a b : D) (h : a ∉ Set.range e ∨ b ∉ Set.range e) :
    (padOutput T e).map X a b = 0 := by
  have hz (d : D) (hd : d ∉ Set.range e) (k : ο) : outputInclusion e d k = 0 := by
    have hdk : d ≠ e k := fun heq => hd ⟨k, heq.symm⟩
    simp only [outputInclusion, Matrix.submatrix_apply, id_eq, Matrix.one_apply, if_neg hdk]
  rw [padOutput_map]
  rcases h with ha | hb
  · simp [Matrix.mul_apply, hz a ha]
  · simp [Matrix.mul_apply, hz b hb]

/-- Apply the same coordinate injection to each of the `j+1` output factors. -/
def outputPowerEmbedding {ο D : Type} (e : ο ↪ D) : (j : ℕ) →
    PositiveTensorIndex ο j ↪ PositiveTensorIndex D j
  | 0 => e
  | j + 1 => (outputPowerEmbedding e j).prodMap e

private theorem outputInclusion_prodMap {ο₁ ο₂ D₁ D₂ : Type}
    [DecidableEq D₁] [DecidableEq D₂] (e : ο₁ ↪ D₁) (f : ο₂ ↪ D₂) :
    outputInclusion (e.prodMap f) = outputInclusion e ⊗ₖ outputInclusion f :=
  congrArg (fun M : Matrix (D₁ × D₂) (D₁ × D₂) ℂ => M.submatrix id (e.prodMap f))
    Matrix.one_kronecker_one.symm

theorem padOutput_power (T : KrausChannel ι ο κ) (e : ο ↪ D) (j : ℕ) :
    positiveTensorPower (padOutput T e) j =
      padOutput (positiveTensorPower T j) (outputPowerEmbedding e j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [positiveTensorPower, ih, outputPowerEmbedding]
    apply KrausChannel.ext
    funext k
    simp only [KrausChannel.tensor, padOutput, Matrix.mul_kronecker_mul]
    exact congrArg (· * ((positiveTensorPower T j).kraus k.1 ⊗ₖ T.kraus k.2))
      (outputInclusion_prodMap (outputPowerEmbedding e j) e).symm


theorem padOutput_entropy (T : KrausChannel ι ο κ) (e : ο ↪ D) (ρ : DensityMatrix ι) :
    ((padOutput T e).output ρ).vonNeumann = (T.output ρ).vonNeumann := by
  apply DensityMatrix.entropy_eq_of_padded_charpoly _ _ (Fintype.card ο) (Fintype.card D)
  let V := outputInclusion e
  have h : Vᴴ * (V * (T.output ρ).matrix) = (T.output ρ).matrix := by
    rw [← Matrix.mul_assoc, show Vᴴ * V = 1 from outputInclusion_isometry e, Matrix.one_mul]
  have hσ : ((padOutput T e).output ρ).matrix = V * (T.output ρ).matrix * Vᴴ :=
    padOutput_map T e ρ.matrix
  rw [hσ]
  simpa only [h] using Matrix.charpoly_mul_comm' (A := V * (T.output ρ).matrix) (B := Vᴴ)

end Noncomputability.Advances.Strong
end


/- Advances.Strong.Orbit -/
section
/-!
# The Holevo bound attained by a complete orbit

At each length the orbit of every data output occurs in the output set
of the controlled channel. Its average is uniform and all its entropies
are equal. Taking a minimum or assuming an optimizer is unnecessary.
-/

set_option autoImplicit false
open Nonadditivity Nonadditivity.Entropy Nonadditivity.StateEnsembles
open Nonadditivity.Channels Nonadditivity.Channels.KrausChannel
open Nonadditivity.RegularizedHolevo Nonadditivity.NonadditiveEntropy

namespace Noncomputability.Advances.Strong
open Channel

variable {ι ο κ ζ : Type} [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]
  [Fintype κ] [Fintype ζ] [DecidableEq ζ] [Nonempty ο] [Nonempty ζ]

noncomputable def powerBasis (B : ErrorBasis ο ζ) : (j : ℕ) →
    ErrorBasis (PositiveTensorIndex ο j) (PositiveTensorIndex ζ j)
  | 0 => B
  | j + 1 => (powerBasis B j).tensor B

omit [Fintype ζ] [Nonempty ο] [Nonempty ζ] in
theorem branch_power_basis (T : KrausChannel ι ο κ) (B : ErrorBasis ο ζ) (j : ℕ)
    (z : PositiveTensorIndex ζ j) :
    branchPower (fun a => T.outputUnitary (B.U a)) j z =
      (positiveTensorPower T j).outputUnitary ((powerBasis B j).U z) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [branchPower, ih z.1, positiveTensorPower]
    apply KrausChannel.ext
    exact funext fun _ => Matrix.mul_kronecker_mul _ _ _ _

theorem holevo_ge_of_orbit (S : KrausChannel ι ο κ) (B : ErrorBasis ο ζ)
    (σ : DensityMatrix ο)
    (h : ∀ z, σ.unitaryConjugate (B.U z) ∈ S.outputs) :
    Real.log (Fintype.card ο) - σ.vonNeumann ≤ S.holevo := by
  let w (_ : ζ) := 1 / (Fintype.card ζ : ℝ)
  have hw : ∀ z, 0 ≤ w z := fun _ => by dsimp [w]; positivity
  have hs : ∑ z, w z = 1 := by simp [w, Fintype.card_ne_zero]
  let s z := σ.unitaryConjugate (B.U z)
  have hav : DensityMatrix.mixture w hw hs s = maximallyMixed ο := B.orbit_average σ
  have ent : ∑ z, w z * (s z).vonNeumann = σ.vonNeumann := by
    simp only [s, DensityMatrix.unitaryConjugate_entropy, ← Finset.sum_mul, hs, one_mul]
  have info := Ensemble.ofFinite_information w hw hs s h
  rw [hav, maximallyMixed_entropy, ent] at info
  exact info.symm.le.trans (le_csSup (information_bddAbove S.outputs)
    ⟨Ensemble.ofFinite w hw hs s h, rfl⟩)

theorem log_dimension_power (ο : Type) [Fintype ο] (j : ℕ) :
    Scalar.log2 (Fintype.card (PositiveTensorIndex ο j)) =
      ((j + 1 : ℕ) : ℝ) * Scalar.log2 (Fintype.card ο) := by
  rw [positiveTensorIndex_card, Nat.cast_pow, Scalar.log2, Real.log_pow, mul_div_assoc]
  rfl


theorem extension_holevo [Nonempty ι] (T : KrausChannel ι ο κ) (B : ErrorBasis ο ζ) :
    (T.covariantExtension B.U).holevo = Real.log (Fintype.card ο) - T.minimumEntropy := by
  apply le_antisymm
  · exact (T.covariantExtension B.U).holevo_le_of_output_entropy
      (T.covariantExtension_entropy_lower B.U (fun ρ =>
        StateEnsembles.minimumEntropy_le (outputs := T.outputs) ⟨ρ,rfl⟩))
  · apply sub_le_comm.mp
    apply le_csInf (T.outputs_nonempty.image _)
    rintro _ ⟨σ,⟨ρ,rfl⟩,rfl⟩
    apply sub_le_comm.mp
    apply holevo_ge_of_orbit _ B
    intro z
    refine ⟨labelledState z ρ, ?_⟩
    rw [covariantExtension, controlled_output_labelled, outputUnitary_output]

omit [Nonempty ο] in
theorem pad_minimum {D : Type} [Fintype D] [DecidableEq D] [Nonempty ι]
    (T : KrausChannel ι ο κ) (e : ο ↪ D) :
    (padOutput T e).minimumEntropy = T.minimumEntropy := by
  apply le_antisymm
  · apply le_csInf (T.outputs_nonempty.image _)
    rintro _ ⟨σ,⟨ρ,rfl⟩,rfl⟩
    rw [← padOutput_entropy T e ρ]
    exact StateEnsembles.minimumEntropy_le (outputs := (padOutput T e).outputs) ⟨ρ,rfl⟩
  · apply le_csInf ((padOutput T e).outputs_nonempty.image _)
    rintro _ ⟨σ,⟨ρ,rfl⟩,rfl⟩
    rw [padOutput_entropy T e ρ]
    exact StateEnsembles.minimumEntropy_le (outputs := T.outputs) ⟨ρ,rfl⟩

/-- A change of coordinates on each register as a simultaneous relabeling. -/
noncomputable def relabel_of_reindex {μ ν η : Type}
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν] [Fintype η]
    (T : KrausChannel ι ο κ) (S : KrausChannel μ ν η)
    (f : ι ≃ μ) (g : ο ≃ ν) (k : κ ≃ η) (h : (T.reindex f g).reindexKraus k = S) :
    Relabel T S where
  input := f
  output := g
  env := k
  eq i a b := by
    rw [← h]
    simp [KrausChannel.reindexKraus, KrausChannel.reindex]

/-- At every length all label words select one tensor Pauli. -/
noncomputable def orbit_power (T : KrausChannel ι ο κ) (B : ErrorBasis ο ζ) (j : ℕ) :
    Relabel (positiveTensorPower (T.covariantExtension B.U) j)
      ((positiveTensorPower T j).covariantExtension (powerBasis B j).U) :=
  relabel_of_reindex _ _ (zipSplit ζ ι j) (Equiv.refl _) (zipSplit ζ κ j) (by
    unfold covariantExtension
    rw [control_power_split, funext (branch_power_basis T B j)])

end Noncomputability.Advances.Strong
end


/- Advances.Strong.Extension -/
section
/-! # The Pauli extension realizes the complement of output entropy -/

noncomputable section
namespace Noncomputability.Advances.Strong
open Nonadditivity Entropy Channels RegularizedHolevo NonadditiveEntropy Channel
open Filter Topology

abbrev bits (T : Channel) : ℕ := Nat.clog 2 T.output
abbrev size (T : Channel) : ℕ := 2 ^ bits T

def embedding (T : Channel) : Fin T.output ↪ Fin (size T) :=
  Fin.castLEEmb (Nat.le_pow_clog (by decide : 1 < 2) T.output)

abbrev Label (q : ℕ) := Fin (2 ^ q) × Fin (2 ^ q)

def number (q d : ℕ) : Label q × Fin d ≃ Fin ((2 ^ q * 2 ^ q) * d) :=
  (finProdFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv

def labelled (T : Channel) :=
  (padOutput T.kraus (embedding T)).covariantExtension (pauliBasis (bits T)).U

def extension (T : Channel) : Channel where
  input := (size T * size T) * T.input
  output := size T
  env := (size T * size T) * T.env
  input_pos := Nat.mul_pos (by unfold size; positivity) T.input_pos
  output_pos := by unfold size; positivity
  kraus := ((labelled T).reindex (number (bits T) _) (Equiv.refl _)).reindexKraus
    (number (bits T) _)

def labelled_base (T : Channel) : Relabel (extension T).kraus (labelled T) :=
  (relabel_of_reindex (labelled T) (extension T).kraus
    (number (bits T) _) (Equiv.refl _) (number (bits T) _) rfl).symm

def labelled_power (T : Channel) : (n : ℕ) →
    Relabel (positiveTensorPower (extension T).kraus n)
      (positiveTensorPower (labelled T) n)
  | 0 => labelled_base T
  | n + 1 => (labelled_power T n).tensor (labelled_base T)

def extension_power (T : Channel) (n : ℕ) :
    Relabel (positiveTensorPower (extension T).kraus n)
      ((padOutput (positiveTensorPower T.kraus n)
        (outputPowerEmbedding (embedding T) n)).covariantExtension
          (powerBasis (pauliBasis (bits T)) n).U) := by
  rw [← padOutput_power]
  exact (labelled_power T n).trans (orbit_power _ _ n)

theorem extension_c (T : Channel) (n : ℕ) :
    (extension T).c n = (bits T : ℝ) - T.h n := by
  let _ : NeZero T.input := ⟨T.input_pos.ne'⟩
  let _ : NeZero (extension T).input := ⟨(extension T).input_pos.ne'⟩
  let _ : NeZero (extension T).output := ⟨(extension T).output_pos.ne'⟩
  have hd : Scalar.log2 (Fintype.card (Fin (size T))) = bits T := by
    rw [Fintype.card_fin, size, Nat.cast_pow, Nat.cast_ofNat, Scalar.log2,
      Real.log_pow, mul_div_cancel_right₀ _ Scalar.log_two_pos.ne']
  rw [Channel.c, normalizedPowerHolevo, (extension_power T n).holevo_eq,
    KrausChannel.holevoBits, extension_holevo, pad_minimum, sub_div, sub_div]
  change Scalar.log2 (Fintype.card (PositiveTensorIndex (Fin (size T)) n)) / _ - _ = _
  rw [log_dimension_power, hd, mul_div_cancel_left₀ _ (by positivity), Channel.h]

theorem extension_C (T : Channel) : (extension T).C = (bits T : ℝ) - T.hInf :=
  tendsto_nhds_unique (extension T).c_tendsto_C
    ((tendsto_const_nhds.sub T.h_tendsto_hInf).congr fun n => (extension_c T n).symm)

end Noncomputability.Advances.Strong
end
end


/- Advances.Strong.CodeSound -/
section
/-! # Verification of the Pauli Choi table -/

noncomputable section
namespace Noncomputability.Advances.Strong
open Nonadditivity Entropy Channels Channels.KrausChannel
open scoped Matrix Kronecker

section Measurement
variable {ζ ι : Type} [Fintype ζ] [DecidableEq ζ] [Fintype ι] [DecidableEq ι]

theorem selector_tensor (z : ζ) (A : Matrix ζ ζ ℂ) (X : Matrix ι ι ℂ) :
    selector z * (A ⊗ₖ X) * (selector z)ᴴ = A z z • X := by
  ext i j : 1
  simp [Matrix.mul_apply, selector, Matrix.conjTranspose_apply]

variable {ο κ : Type} [Fintype ο] [DecidableEq ο] [Fintype κ]

omit [DecidableEq ο] in
theorem controlled_single (T : ζ → KrausChannel ι ο κ) (a b : ζ) (i j : ι) :
    (controlled T).map (Matrix.single (a, i) (b, j) 1) =
      if a = b then (T a).map (Matrix.single i j 1) else 0 := by
  have e := Matrix.single_kronecker_single a b i j (1 : ℂ) 1
  rw [one_mul] at e
  rw [← e, controlled_map]
  simp only [selector_tensor, KrausChannel.map_smul]
  rw [Finset.sum_eq_single a]
  · by_cases h : a = b
    · subst b
      simp
    · rw [Matrix.single_apply_of_ne _ _ _ _ _ (by simp [Ne.symm h]), zero_smul, if_neg h]
  · intro z _ hz
    rw [Matrix.single_apply_of_ne _ _ _ _ _ (by simp [Ne.symm hz]), zero_smul]
  · simp


end Measurement

private theorem relabel_single {α β : Type} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (i j : α) :
    Matrix.single (e i) (e j) (1 : ℂ) =
      Matrix.reindex e e (Matrix.single i j (1 : ℂ)) := by
  ext x y
  simp [Matrix.single_apply, Matrix.reindex_apply, ← e.eq_symm_apply]

variable {s : MatrixCode} {T : Channel}

theorem conjugateEntry_val (h : Encodes s T)
    (z w : Fin (size T)) (i j : Fin T.input) (a b : Fin (size T)) :
    entryVal (conjugateEntry (bits T) z w i j a b s) =
      ((padOutput T.kraus (embedding T)).outputUnitary
        ((pauliBasis (bits T)).U (z,w))).map (Matrix.single i j 1) a b := by
  let U : Matrix (Fin (size T)) (Fin (size T)) ℂ := (pauliBasis (bits T)).U (z,w)
  let V := outputInclusion (embedding T)
  let X := T.kraus.map (Matrix.single i j 1)
  have he (a : Fin (size T)) (k : Fin T.output) :
      entryVal (pauliEntry (bits T) z w a k) = (U * V) a k := by
    have hpa := pauliEntry_val (bits T) z w a (embedding T k)
    change entryVal (pauliEntry (bits T) z w a (embedding T k)) = U a (embedding T k) at hpa
    exact hpa.trans (by simp [V, outputInclusion, Matrix.mul_apply, Matrix.one_apply])
  have hx (k l : Fin T.output) : entryVal (s.entry i k j l) = X k l := (h.entry i j k l).symm
  rw [outputUnitary_map, padOutput_map]
  change _ = (U * (V * X * Vᴴ) * Uᴴ) a b
  have hu : U * (V * X * Vᴴ) * Uᴴ = (U * V) * X * (U * V)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hu, conjugateEntry, h.dims.2, entryVal_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [entryVal_times, entryVal_sum, Matrix.conjTranspose_apply, ← he, Matrix.mul_apply]
  simp only [entryVal_times, he, hx]
  rw [← he b l, entryVal, star_ratCast]

private theorem prod_div {d e : ℕ} (x : Fin d × Fin e) :
    (finProdFinEquiv x).val / e = x.1.val :=
  congrArg (fun z : Fin d × Fin e => z.1.val) (finProdFinEquiv.symm_apply_apply x)

private theorem prod_mod {d e : ℕ} (x : Fin d × Fin e) :
    (finProdFinEquiv x).val % e = x.2.val :=
  congrArg (fun z : Fin d × Fin e => z.2.val) (finProdFinEquiv.symm_apply_apply x)

theorem labelledEntry_val (h : Encodes s T)
    (z w : Label (bits T)) (i j : Fin T.input) (a b : Fin (size T)) :
    entryVal (labelledEntry (bits T) T.input s
      (number (bits T) _ (z,i)) a (number (bits T) _ (w,j)) b) =
    (labelled T).map (Matrix.single (z,i) (w,j) 1) a b := by
  have he : (finProdFinEquiv z).val = (finProdFinEquiv w).val ↔ z = w :=
    Fin.ext_iff.symm.trans finProdFinEquiv.apply_eq_iff_eq
  rw [labelled, covariantExtension, controlled_single, labelledEntry]
  simp only [number, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply,
    prod_div, prod_mod, he]
  split
  · exact conjugateEntry_val h z.1 z.2 i j a b
  · exact entryVal_zero

theorem encodes_extension (h : Encodes s T) : Encodes (code s) (extension T) := by
  unfold code
  dsimp only
  rw [h.dims.1, h.dims.2, MatrixCode.pack_eq]
  refine ⟨fun i a j b => labelledEntry (bits T) T.input s i a j b, rfl, ?_⟩
  change ∀ (i : Fin ((size T * size T) * T.input)) (a : Fin (size T))
    (j : Fin ((size T * size T) * T.input)) (b : Fin (size T)), _
  intro u a v b
  let p := number (bits T) T.input
  obtain ⟨⟨z,i⟩,rfl⟩ := p.surjective u
  obtain ⟨⟨w,j⟩,rfl⟩ := p.surjective v
  change (((labelled T).reindex p (Equiv.refl _)).reindexKraus (number (bits T) _)).map
    (Matrix.single (p (z,i)) (p (w,j)) 1) a b = _
  rw [KrausChannel.reindexKraus_map, relabel_single, KrausChannel.reindex_map]
  exact (labelledEntry_val h z w i j a b).symm

end Noncomputability.Advances.Strong
end
end


/- Advances.Strong.Counts -/
section
/-! # The two message counts

For output dimension `2 ^ D`, the dyadic count multiplied by the rank
budget is exactly the block output dimension. The actual count lies
between one half of the dyadic count and the dyadic count.
-/

noncomputable section
namespace Noncomputability.Advances.Strong

def dyadic (D : ℕ) (R : ℝ) (n : ℕ) : ℕ :=
  2 ^ ((n + 1) * D - ⌊(↑(n + 1 : ℕ) : ℝ) * R⌋₊)

theorem count_pos (r : ℝ) (n : ℕ) : 0 < count r n :=
  Nat.one_le_ceil_iff.mpr (by positivity)

theorem counts {D : ℕ} {R : ℝ} (hr : 0 ≤ R) (hd : R ≤ D) (n : ℕ) :
    dyadic D R n * rankBudget R n = (2 ^ D) ^ (n+1) ∧
      count (D - R) n ≤ dyadic D R n ∧ dyadic D R n < 2 * count (D - R) n := by
  let x : ℝ := (↑(n + 1 : ℕ) : ℝ) * R
  let y : ℝ := (↑(n + 1 : ℕ) : ℝ) * (D - R)
  have hx : 0 ≤ x := by unfold x; positivity
  have hfloor : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  have he : ⌊x⌋₊ ≤ (n+1) * D := by
    rw [← Nat.cast_le (α := ℝ), Nat.cast_mul]
    exact hfloor.trans (mul_le_mul_of_nonneg_left hd (by positivity))
  have hval : (dyadic D R n : ℝ) =
      (2 : ℝ) ^ ((↑(n+1 : ℕ) : ℝ) * D - (⌊x⌋₊ : ℝ)) := by
    rw [← Nat.cast_mul, ← Nat.cast_sub he, Real.rpow_natCast, dyadic, Nat.cast_pow,
      Nat.cast_ofNat]
  have hy : y = (↑(n+1 : ℕ) : ℝ) * D - x := mul_sub _ _ _
  refine ⟨?_,?_,?_⟩
  · change 2 ^ ((n+1) * D - ⌊x⌋₊) * 2 ^ ⌊x⌋₊ = _
    rw [← pow_add, Nat.sub_add_cancel he, ← pow_mul, mul_comm]
  · apply Nat.ceil_le.mpr
    change (2 : ℝ) ^ y ≤ _
    rw [hval, hy]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (sub_le_sub_left hfloor _)
  · rw [← Nat.cast_lt (α := ℝ), Nat.cast_mul, Nat.cast_ofNat, hval]
    calc
      _ < (2 : ℝ) ^ (y + 1) := by
        apply Real.rpow_lt_rpow_of_exponent_lt one_lt_two
        rw [hy]
        linarith [Nat.lt_floor_add_one x]
      _ = 2 * (2 : ℝ) ^ y := by rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num)

end Noncomputability.Advances.Strong
end
end


/- Advances.Strong.Success -/
section
/-! # From effects to operational success -/

noncomputable section
namespace Noncomputability.Advances.Strong
open Nonadditivity Entropy Channels Finset
open scoped Matrix MatrixOrder ComplexOrder
variable {O : Type} [Fintype O] [DecidableEq O]

def pay (A B : Matrix O O ℂ) : ℝ := (A * B).trace.re

omit [DecidableEq O] in
theorem pay_comm (A B : Matrix O O ℂ) : pay A B = pay B A :=
  congrArg Complex.re (Matrix.trace_mul_comm A B)

theorem pay_nonneg {A B : Matrix O O ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    0 ≤ pay A B := (Complex.nonneg_iff.mp (AdjointPurity.trace_mul_nonneg ha hb)).1

theorem pay_mono {A B E : Matrix O O ℂ} (he : E.PosSemidef) (h : A ≤ B) :
    pay A E ≤ pay B E := by
  have ht := pay_nonneg (Matrix.le_iff.mp h) he
  simpa only [pay, sub_mul, Matrix.trace_sub, Complex.sub_re, sub_nonneg] using ht

theorem pay_effect {A E : Matrix O O ℂ} (ha : A.PosSemidef) (he : E ≤ 1) :
    pay A E ≤ A.trace.re := by
  rw [pay_comm]
  simpa [pay] using pay_mono ha he

omit [DecidableEq O] in
theorem pay_sum {ι : Type} [Fintype ι] (A : Matrix O O ℂ) (E : ι → Matrix O O ℂ) :
    pay A (∑ i, E i) = ∑ i, pay A (E i) := by
  simp only [pay, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]

section Codes
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K]
  {N : KrausChannel I O K} {m : ℕ} {E : Fin m → Matrix O O ℂ}

omit [Fintype O] in
theorem effect_le_one (he : ∀ i, (E i).PosSemidef) (hi : ∑ i, E i = 1) (i : Fin m) :
    E i ≤ 1 := by
  rw [← hi]
  exact single_le_sum (fun j _ => (he j).nonneg) (mem_univ i)

theorem Achievable.le_one {p : ℝ} (h : Achievable N m p) (hm : 0 < m) : p ≤ 1 := by
  obtain ⟨ρ,E,he,hi,rfl⟩ := h
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < m)).mpr
  have hb (i : Fin m) : pay (N.output (ρ i)).matrix (E i) ≤ 1 := by
    simpa only [DensityMatrix.normalized, Complex.one_re] using
      pay_effect (N.output (ρ i)).positive (effect_le_one he hi i)
  simpa only [pay, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, one_mul]
    using sum_le_sum (s := univ) (fun i _ => hb i)

theorem Achievable.le {p : ℝ} (h : Achievable N m p) (hm : 0 < m) : p ≤ success N m :=
  le_csSup (s := {p | Achievable N m p}) ⟨1, fun _ hu => Achievable.le_one hu hm⟩ h

theorem success_le [Nonempty I] (N : KrausChannel I O K) (hm : 0 < m) {u : ℝ}
    (h : ∀ p, Achievable N m p → p ≤ u) : success N m ≤ u := by
  refine csSup_le (s := {p | Achievable N m p}) ?_ (fun p => h p)
  refine ⟨_,fun _ => maximallyMixed I,
    fun i => if i = ⟨0,hm⟩ then 1 else 0, ?_, by simp,rfl⟩
  intro i
  dsimp only
  split
  · exact Matrix.PosSemidef.one
  · exact Matrix.PosSemidef.zero

/-- Add the unused effect to one outcome to complete the decoder. -/
theorem decoder_le (N : KrausChannel I O K) (hm : 0 < m)
    (ρ : Fin m → DensityMatrix I) (he : ∀ i, (E i).PosSemidef) (hi : ∑ i, E i ≤ 1) :
    (∑ i, pay (N.output (ρ i)).matrix (E i)) / m ≤ success N m := by
  let H := 1 - ∑ i, E i
  let F := fun i : Fin m => if i = ⟨0,hm⟩ then H else 0
  have hf (i : Fin m) : (F i).PosSemidef := by
    unfold F
    split
    · exact Matrix.le_iff.mp hi
    · exact Matrix.PosSemidef.zero
  refine le_trans ?_ (Achievable.le (N := N) (m := m)
    ⟨ρ, fun i => E i + F i, fun i => (he i).add (hf i), ?_, rfl⟩ hm)
  · apply div_le_div_of_nonneg_right _ (by positivity)
    refine sum_le_sum fun i _ => ?_
    change pay _ _ ≤ pay _ _
    rw [pay_comm, pay_comm _ (E i + F i)]
    exact pay_mono (N.output (ρ i)).positive (le_add_of_nonneg_right (hf i).nonneg)
  · rw [sum_add_distrib]
    simp [F, H]

end Codes
end Noncomputability.Advances.Strong
end
end


/- Advances.Strong.Measurement -/
section
/-!
# A decoder with an ordinary inverse

Given positive tests `P i`, write `W = ∑ i, P i` and `R = (2 + W)⁻¹`.
The effects `8 R (P i) R` sum to at most the identity by positivity
of `(2 - W)²`. Two further positive squares give a lower bound
on every substate fixed by the corresponding test.
-/

noncomputable section
namespace Noncomputability.Advances.Strong
open Nonadditivity Entropy Channels Finset
open scoped Matrix MatrixOrder ComplexOrder
variable {O : Type} [Fintype O] [DecidableEq O]

private theorem pay_smul (Q A : Matrix O O ℂ) (n : ℕ) :
    pay Q (n • A) = (n : ℝ) * pay Q A := by
  rw [pay, mul_smul_comm, Matrix.trace_smul, Complex.re_nsmul, nsmul_eq_mul, pay]

omit [DecidableEq O] in
private theorem pay_sub (Q A B : Matrix O O ℂ) :
    pay Q (A - B) = pay Q A - pay Q B := by
  simp only [pay, mul_sub, Matrix.trace_sub, Complex.sub_re]

private theorem pay_add (Q A B : Matrix O O ℂ) :
    pay Q (A + B) = pay Q A + pay Q B := by
  simp only [pay, mul_add, Matrix.trace_add, Complex.add_re]

private theorem first_square {W R Q : Matrix O O ℂ} (hq : Q.PosSemidef)
    (hr : R.IsHermitian) (hp : (2 + W).PosSemidef)
    (hl : R * (2 + W) = 1) (hu : (2 + W) * R = 1) :
    6 * Q.trace.re ≤ pay Q W + 16 * pay Q R := by
  let D := 1 - (4 : ℕ) • R
  have hd : Dᴴ = D := by
    simp only [D, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, star_trivial, hr.eq]
  have ha := hp.mul_mul_conjTranspose_same D
  rw [hd] at ha
  have h : D * (2 + W) * D = W + (16 : ℕ) • R - (6 : ℕ) • (1 : Matrix O O ℂ) := by
    calc
      _ = (2 + W) - (4 : ℕ) • (R * (2 + W)) - (4 : ℕ) • ((2 + W) * R) +
        (16 : ℕ) • (R * ((2 + W) * R)) := by
          unfold D
          rw [← one_add_one_eq_two]
          noncomm_ring
      _ = _ := by rw [hl, hu, ← one_add_one_eq_two]; noncomm_ring
  have ht := pay_nonneg hq ha
  rw [h, pay_sub, pay_add, pay_smul, pay_smul, sub_nonneg] at ht
  simpa only [pay, mul_one, Nat.cast_ofNat] using ht

private theorem second_square {P R Q : Matrix O O ℂ} (hq : Q.PosSemidef)
    (hr : R.IsHermitian) (hp : P.PosSemidef) (hf : P * Q = Q) :
    8 * pay Q R ≤ Q.trace.re + 16 * pay Q (R * P * R) := by
  let D := 1 - (4 : ℕ) • R
  have hd : Dᴴ = D := by
    simp only [D, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, star_trivial, hr.eq]
  have hf' : Q * P = Q := by
    simpa only [Matrix.conjTranspose_mul, hp.isHermitian.eq, hq.isHermitian.eq] using
      congrArg Matrix.conjTranspose hf
  have ha := hp.mul_mul_conjTranspose_same D
  rw [hd] at ha
  have h : D * P * D =
      P - (4 : ℕ) • (R * P) - (4 : ℕ) • (P * R) + (16 : ℕ) • (R * P * R) := by
    unfold D
    noncomm_ring
  have h₀ : pay Q P = Q.trace.re := by rw [pay, hf']
  have h₁ : pay Q (R * P) = pay Q R := by
    rw [pay, ← mul_assoc, Matrix.trace_mul_cycle, hf, pay]
  have h₂ : pay Q (P * R) = pay Q R := by rw [pay, ← mul_assoc, hf', pay]
  have ht := pay_nonneg hq ha
  rw [h, pay_add, pay_sub, pay_sub, h₀, pay_smul, pay_smul, pay_smul, h₁, h₂] at ht
  norm_num only [Nat.cast_ofNat] at ht
  linarith

private theorem decoder_sum {W R : Matrix O O ℂ} (hw : W.PosSemidef)
    (hr : R.IsHermitian) (hl : R * (2 + W) = 1) (hu : (2 + W) * R = 1) :
    (8 : ℕ) • (R * W * R) ≤ 1 := by
  have hs : (2 - W)ᴴ = 2 - W := by simp [hw.isHermitian.eq]
  have h := (Matrix.posSemidef_self_mul_conjTranspose (2 - W)).mul_mul_conjTranspose_same R
  have hsq : (2 - W) * (2 - W) = (2 + W) * (2 + W) - (8 : ℕ) • W := by noncomm_ring
  rw [hr.eq, hs, hsq, mul_sub, sub_mul, ← mul_assoc R, hl, one_mul, hu,
    mul_smul_comm, smul_mul_assoc] at h
  exact Matrix.le_iff.mpr h

/-- One measurement works simultaneously for every message substate. -/
theorem decoder {m : ℕ} (P : Fin m → Matrix O O ℂ) (hp : ∀ i, (P i).PosSemidef) :
    ∃ E : Fin m → Matrix O O ℂ, (∀ i, (E i).PosSemidef) ∧ ∑ i, E i ≤ 1 ∧
      ∀ i (Q : Matrix O O ℂ), Q.PosSemidef → P i * Q = Q →
        Q.trace.re - pay Q (∑ j, P j) / 4 ≤ pay Q (E i) := by
  let W := ∑ i, P i
  let H := 2 + W
  let R := H⁻¹
  have hw : W.PosSemidef := Matrix.posSemidef_sum _ (fun i _ => hp i)
  have h2 : (2 : Matrix O O ℂ).PosDef := by
    simpa using (Matrix.PosDef.natCast (n := O) (R := ℂ) 2 (by decide))
  have hh : H.PosDef := h2.add_posSemidef hw
  have hr : R.IsHermitian := hh.inv.isHermitian
  have hdet := (Matrix.isUnit_iff_isUnit_det H).mp hh.isUnit
  have hl : R * H = 1 := Matrix.nonsing_inv_mul H hdet
  have hu : H * R = 1 := Matrix.mul_nonsing_inv H hdet
  refine ⟨fun i => (8 : ℕ) • (R * P i * R), ?_, ?_, ?_⟩
  · intro i
    have hi := (hp i).mul_mul_conjTranspose_same R
    rw [hr.eq] at hi
    exact Matrix.nonneg_iff_posSemidef.mp (nsmul_nonneg hi.nonneg _)
  · rw [← smul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum]
    exact decoder_sum hw hr hl hu
  · intro i Q hq hf
    have h₁ := first_square hq hr hh.posSemidef hl hu
    have h₂ := second_square hq hr (hp i) hf
    change Q.trace.re - pay Q W / 4 ≤ pay Q ((8 : ℕ) • (R * P i * R))
    rw [pay_smul, Nat.cast_ofNat]
    linarith

end Noncomputability.Advances.Strong
end
end


/- Advances.Strong.Selection -/
section
/-! # Selecting independent labels by finite averaging

Swapping one coordinate with a fresh label proves the only independence
identity used in the decoding argument. Repeated labels are allowed.
-/

namespace Noncomputability.Advances.Strong
open Finset
variable {G : Type} [Fintype G] [Nonempty G] {m : ℕ}

private def swapLabel (j : Fin m) :
    ((Fin m → G) × G) ≃ ((Fin m → G) × G) :=
  let f := fun z : (Fin m → G) × G => (Function.update z.1 j z.2, z.1 j)
  have h : Function.Involutive f := by
    rintro ⟨g,a⟩
    simp [f]
  ⟨f,f,h,h⟩

private theorem pair_bound (cost : G → G → ℝ) (a : ℝ)
    (h : ∀ g, ∑ b, cost g b ≤ Fintype.card G * a)
    (i j : Fin m) (hne : i ≠ j) :
    ∑ f : Fin m → G, cost (f i) (f j) ≤ ∑ _f : Fin m → G, a := by
  have hsum := (swapLabel (G := G) j).sum_comp
    (fun z => cost (z.1 i) (z.1 j))
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hsum
  simp only [swapLabel, Equiv.coe_fn_mk, Function.update_of_ne hne,
    Function.update_self, sum_const, card_univ, nsmul_eq_mul] at hsum
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < Fintype.card G by positivity)
  rw [mul_sum, ← hsum, mul_sum]
  exact sum_le_sum fun g _ => h (g i)

theorem select_labels (cost : G → G → ℝ) (t : ℝ) (ht : 0 ≤ t) (hm : 0 < m)
    (hself : ∀ g, cost g g = t)
    (havg : ∀ g, ∑ b, cost g b ≤ Fintype.card G * (t / m)) :
    ∃ f : Fin m → G, ∑ i, ∑ j, cost (f i) (f j) ≤ (m : ℝ) * (t + t) := by
  have hpair (i j : Fin m) :
      ∑ f : Fin m → G, cost (f i) (f j) ≤
        ∑ _f : Fin m → G, ((if j = i then t else 0) + t / m) := by
    by_cases h : j = i
    · subst j
      refine sum_le_sum fun f _ => ?_
      rw [hself, if_pos rfl]
      exact le_add_of_nonneg_right (by positivity)
    · rw [if_neg h, zero_add]
      exact pair_bound cost _ havg i j (Ne.symm h)
  have hrow (i : Fin m) :
      ∑ f : Fin m → G, ∑ j, cost (f i) (f j) ≤ ∑ _f : Fin m → G, (t + t) := by
    rw [sum_comm]
    refine (sum_le_sum (s := univ) fun j _ => hpair i j).trans_eq ?_
    rw [sum_comm]
    refine sum_congr rfl fun _ _ => ?_
    rw [sum_add_distrib, sum_ite_eq' _ i, if_pos (mem_univ _), sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity : (m : ℝ) ≠ 0)]
  by_contra! h
  have hlt := sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset (Fin m → G)).Nonempty)
    (fun f _ => h f)
  apply hlt.not_ge
  rw [sum_comm]
  refine (sum_le_sum (s := univ) fun i _ => hrow i).trans_eq ?_
  rw [sum_comm]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

end Noncomputability.Advances.Strong
end


/- Advances.Strong.Twirl -/
section
/-! # Pauli averaging against an arbitrary test -/

noncomputable section
namespace Noncomputability.Advances.Strong
open Nonadditivity Entropy NonadditiveEntropy Finset
open scoped Matrix MatrixOrder ComplexOrder
variable {O G : Type} [Fintype O] [DecidableEq O] [Fintype G] [DecidableEq G]
  {P Q : Matrix O O ℂ}

abbrev rotate (U : unitary (Matrix O O ℂ)) := Unitary.conjStarAlgAut ℂ _ U

theorem rotate_trace (U : unitary (Matrix O O ℂ)) (A : Matrix O O ℂ) :
    (rotate U A).trace = A.trace := by
  rw [rotate, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul]

theorem rotate_pos (U : unitary (Matrix O O ℂ)) (hp : P.PosSemidef) :
    (rotate U P).PosSemidef := by
  rw [rotate, Unitary.conjStarAlgAut_apply]
  exact hp.mul_mul_conjTranspose_same _

theorem rotate_mono (U : unitary (Matrix O O ℂ)) (h : P ≤ Q) :
    rotate U P ≤ rotate U Q := by
  rw [Matrix.le_iff, ← map_sub]
  exact rotate_pos U (Matrix.le_iff.mp h)

omit [DecidableEq O] in
theorem pay_scale (r : ℝ) (A E : Matrix O O ℂ) :
    pay ((r : ℂ) • A) E = r * pay A E := by
  simp only [pay, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

omit [DecidableEq G] in
theorem pay_mixture (p : G → ℝ) (hp : ∀ g, 0 ≤ p g) (hs : ∑ g, p g = 1)
    (ρ : G → DensityMatrix O) (E : Matrix O O ℂ) :
    pay (DensityMatrix.mixture p hp hs ρ).matrix E = ∑ g, p g * pay (ρ g).matrix E := by
  rw [DensityMatrix.mixture_matrix, pay_comm, pay_sum]
  exact sum_congr rfl fun i _ => (pay_comm _ _).trans (pay_scale _ _ _)

omit [DecidableEq G] in
theorem pay_mixture_le (p : G → ℝ) (hp : ∀ g, 0 ≤ p g) (hs : ∑ g, p g = 1)
    (ρ : G → DensityMatrix O) (E : Matrix O O ℂ) {a : ℝ}
    (h : ∀ g, pay (ρ g).matrix E ≤ a) :
    pay (DensityMatrix.mixture p hp hs ρ).matrix E ≤ a := by
  rw [pay_mixture]
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp i)).trans_eq ?_
  rw [← sum_mul, hs, one_mul]

variable [Nonempty O] [Nonempty G]

theorem test_average (B : ErrorBasis O G) (hp : P.PosSemidef) (E : Matrix O O ℂ) :
    ∑ g, pay (rotate (B.U g) P) E =
      (Fintype.card G : ℝ) * (P.trace.re / Fintype.card O * E.trace.re) := by
  let ρ := normalizePositive P hp
  have h : pay (maximallyMixed O).matrix E =
      ∑ g, (1 / (Fintype.card G : ℝ)) * pay (rotate (B.U g) ρ.matrix) E := by
    rw [← B.orbit_average ρ, pay_mixture]
    rfl
  rw [← mul_sum, maximallyMixed, pay_scale] at h
  have he : pay (1 : Matrix O O ℂ) E = E.trace.re := by simp [pay]
  rw [he] at h
  have hx (g : G) : pay (rotate (B.U g) P) E =
      P.trace.re * pay (rotate (B.U g) ρ.matrix) E := by
    rw [← pay_scale, ← map_smul]
    exact congrArg (fun A => pay (rotate (B.U g) A) E) (trace_smul_normalizePositive P hp).symm
  simp_rw [hx]
  rw [← mul_sum]
  have hg : (Fintype.card G : ℝ) ≠ 0 := by positivity
  have hd : (Fintype.card O : ℝ) ≠ 0 := by positivity
  field_simp at h ⊢
  linear_combination -P.trace.re * h

end Noncomputability.Advances.Strong
end
end


/- Advances.Strong.Spectral -/
section
/-!
# Spectral truncation after an isometry

The leading coordinates give a test and a positive substate fixed by it.
For the upper bound it suffices to keep eigenvalues larger than the
allowed spectral mass divided by the rank budget.
-/

noncomputable section
namespace Noncomputability.Advances.Strong
open Nonadditivity Entropy Finset
open scoped Matrix MatrixOrder ComplexOrder
variable {O D : Type} [Fintype O] [DecidableEq O] [Fintype D] [DecidableEq D]

private def liftDiag (V : Matrix D O ℂ) (w : O → ℝ) :=
  V * Matrix.diagonal (fun i => (w i : ℂ)) * Vᴴ

omit [DecidableEq D] in
private theorem lift_pos (V : Matrix D O ℂ) {w : O → ℝ} (h : ∀ i, 0 ≤ w i) :
    (liftDiag V w).PosSemidef :=
  (Matrix.posSemidef_diagonal_iff.mpr fun i => by simpa using h i).mul_mul_conjTranspose_same _

omit [DecidableEq D] in
private theorem lift_mono (V : Matrix D O ℂ) {u w : O → ℝ} (h : ∀ i, u i ≤ w i) :
    liftDiag V u ≤ liftDiag V w := by
  have hd : (Matrix.diagonal (fun i => (w i : ℂ)) -
      Matrix.diagonal (fun i => (u i : ℂ))).PosSemidef := by
    rw [Matrix.diagonal_sub, Matrix.posSemidef_diagonal_iff]
    intro i
    apply sub_nonneg.mpr
    simpa using h i
  apply Matrix.le_iff.mpr
  unfold liftDiag
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  exact hd.mul_mul_conjTranspose_same _

omit [DecidableEq D] in
private theorem lift_trace {V : Matrix D O ℂ} (hv : Vᴴ * V = 1) (w : O → ℝ) :
    (liftDiag V w).trace.re = ∑ i, w i := by
  rw [liftDiag, Matrix.trace_mul_cycle, hv, one_mul, Matrix.trace_diagonal, Complex.re_sum]
  simp

omit [DecidableEq D] in
private theorem spectral_factor (ρ : DensityMatrix O) {V : Matrix D O ℂ} (hv : Vᴴ * V = 1) :
    ∃ W : Matrix D O ℂ, Wᴴ * W = 1 ∧ V * ρ.matrix * Vᴴ = liftDiag W ρ.weights := by
  let U := ρ.positive.isHermitian.eigenvectorUnitary
  refine ⟨V * (U : Matrix O O ℂ), ?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hv,
      Matrix.one_mul]
    exact Unitary.coe_star_mul_self U
  · have h : ρ.matrix = (U : Matrix O O ℂ) * Matrix.diagonal (fun i => (ρ.weights i : ℂ)) *
        (U : Matrix O O ℂ)ᴴ := ρ.positive.isHermitian.spectral_theorem
    rw [h, liftDiag, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]

omit [DecidableEq D] in
theorem spectral_test (ρ : DensityMatrix O) {V : Matrix D O ℂ} (hv : Vᴴ * V = 1)
    (s : Finset O) :
    ∃ P Q : Matrix D D ℂ, P.PosSemidef ∧ Q.PosSemidef ∧ P * Q = Q ∧
      Q ≤ V * ρ.matrix * Vᴴ ∧ P.trace.re = s.card ∧ Q.trace.re = ∑ i ∈ s, ρ.weights i := by
  obtain ⟨W,hw,he⟩ := spectral_factor ρ hv
  let p (i : O) : ℝ := if i ∈ s then 1 else 0
  let q (i : O) := if i ∈ s then ρ.weights i else 0
  refine ⟨liftDiag W p, liftDiag W q, lift_pos W ?_, lift_pos W ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    unfold p
    split <;> simp
  · intro i
    unfold q
    split <;> simp [ρ.weights_nonneg]
  · unfold liftDiag
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ W, hw, Matrix.one_mul]
    rw [← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
    congr 3
    funext i
    by_cases hi : i ∈ s <;> simp [p,q,hi]
  · rw [he]
    apply lift_mono
    intro i
    unfold q
    split <;> simp [ρ.weights_nonneg]
  · rw [lift_trace hw]
    simp [p]
  · rw [lift_trace hw]
    simp [q]

private theorem lift_constant {V : Matrix D O ℂ} (hv : Vᴴ * V = 1) {a : ℝ} (ha : 0 ≤ a) :
    liftDiag V (fun _ => a) ≤ (a : ℂ) • (1 : Matrix D D ℂ) := by
  have hs := Matrix.posSemidef_self_mul_conjTranspose (1 - V * Vᴴ)
  have hp : V * Vᴴ * (V * Vᴴ) = V * Vᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hv, Matrix.one_mul]
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, sub_mul, one_mul, mul_sub, mul_one, hp,
    sub_self, sub_zero] at hs
  have hd : (Matrix.diagonal (fun _ : O => (a : ℂ))) = (a : ℂ) • 1 := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [liftDiag, hd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.le_iff, ← smul_sub]
  exact hs.smul (show 0 ≤ (a : ℂ) by simpa using ha)

theorem spectral_upper (ρ : DensityMatrix O) {V : Matrix D O ℂ} (hv : Vᴴ * V = 1)
    {k : ℕ} (hk : 0 < k) {b : ℝ} (hb : 0 ≤ b)
    (hm : ∀ s : Finset O, s.card ≤ k → ∑ i ∈ s, ρ.weights i ≤ b) {E : Matrix D D ℂ}
    (he : E.PosSemidef) (hi : E ≤ 1) :
    pay (V * ρ.matrix * Vᴴ) E ≤ b + (b / k) * E.trace.re := by
  let a := b / k
  have ha : 0 ≤ a := by unfold a; positivity
  let s := univ.filter fun i => a < ρ.weights i
  have hs : s.card ≤ k := by
    by_contra! h
    obtain ⟨t,ht,ht'⟩ := exists_subset_card_eq h.le
    have hlt : ∑ _i ∈ t, a < ∑ i ∈ t, ρ.weights i :=
      sum_lt_sum_of_nonempty (card_pos.mp (ht'.symm ▸ hk)) fun i h => (mem_filter.mp (ht h)).2
    rw [sum_const, ht', nsmul_eq_mul, show (k : ℝ) * a = b from
      mul_div_cancel₀ b (by positivity : (k : ℝ) ≠ 0)] at hlt
    exact (hm t ht'.le).not_gt hlt
  obtain ⟨W,hw,hw'⟩ := spectral_factor ρ hv
  let q (i : O) := if i ∈ s then ρ.weights i else 0
  have hq : (liftDiag W q).PosSemidef := by
    apply lift_pos
    intro i
    unfold q
    split <;> simp [ρ.weights_nonneg]
  have ht : (liftDiag W q).trace.re ≤ b := by
    rw [lift_trace hw]
    simpa [q] using hm s hs
  have hle : V * ρ.matrix * Vᴴ ≤ liftDiag W q + (a : ℂ) • (1 : Matrix D D ℂ) := by
    rw [hw']
    refine le_trans ?_ (add_le_add le_rfl (lift_constant hw ha))
    have heq : liftDiag W q + liftDiag W (fun _ => a) = liftDiag W (fun i => q i + a) := by
      simp only [liftDiag, Complex.ofReal_add, Matrix.diagonal_add, ← Matrix.add_mul, ← Matrix.mul_add]
    rw [heq]
    apply lift_mono
    intro i
    unfold q
    split
    · exact le_add_of_nonneg_right ha
    · rename_i h
      simpa [s] using h
  refine (pay_mono he hle).trans ?_
  have hp := (pay_effect hq hi).trans ht
  simpa only [pay, add_mul, smul_mul_assoc, one_mul, Matrix.trace_add, Matrix.trace_smul,
    Complex.add_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, a] using
    add_le_add_left hp (a * E.trace.re)

end Noncomputability.Advances.Strong
end
end


/- Advances.Strong.Lower -/
section
/-! # Decoding a Pauli orbit of the leading spectral mass -/

noncomputable section
namespace Noncomputability.Advances.Strong
open Nonadditivity Entropy Channels Channels.KrausChannel NonadditiveEntropy Finset
open scoped Matrix MatrixOrder ComplexOrder
variable {I O D K G : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype K]
  [Fintype G] [DecidableEq G] [Nonempty G]

private theorem orbit_decoding (T : KrausChannel I D K) (B : ErrorBasis D G)
    {m : ℕ} (hm : 0 < m) (ρ : DensityMatrix I) {P Q : Matrix D D ℂ}
    (hp : P.PosSemidef) (hq : Q.PosSemidef) (hf : P * Q = Q)
    (hs : Q ≤ (T.output ρ).matrix) (hc : P.trace.re * m ≤ Fintype.card D) :
    Q.trace.re / 2 ≤ success (T.covariantExtension B.U) m := by
  let X (g : G) := rotate (B.U g) P
  let Y (g : G) := rotate (B.U g) Q
  let cost (g h : G) := pay (Y g) (X h)
  have hfix (g : G) : X g * Y g = Y g := by
    unfold X Y
    rw [← map_mul, hf]
  have hy (g : G) : (Y g).trace.re = Q.trace.re := by unfold Y; rw [rotate_trace]
  have ht := positive_trace_re_nonneg _ hq
  have hself (g : G) : cost g g = Q.trace.re := by
    unfold cost
    rw [pay_comm, pay, hfix, hy]
  have havg (g : G) : ∑ b, cost g b ≤ Fintype.card G * (Q.trace.re / m) := by
    simp only [cost, pay_comm (Y g)]
    rw [show (∑ b, pay (X b) (Y g)) = _ from test_average B hp (Y g), hy]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h : P.trace.re / Fintype.card D ≤ (1 : ℝ) / m := by
      rwa [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    simpa only [one_div, inv_mul_eq_div] using mul_le_mul_of_nonneg_right h ht
  obtain ⟨f, hcost⟩ := select_labels cost _ ht hm hself havg
  obtain ⟨E,he,hi,hdecode⟩ := decoder (fun i => X (f i)) (fun i => rotate_pos _ hp)
  let N := T.covariantExtension B.U
  let σ (i : Fin m) := labelledState (f i) ρ
  have hone (i : Fin m) : Q.trace.re - (∑ j, cost (f i) (f j)) / 4 ≤
      pay (N.output (σ i)).matrix (E i) := by
    have hu := hdecode i (Y (f i)) (rotate_pos _ hq) (hfix _)
    rw [hy, pay_sum] at hu
    refine hu.trans (pay_mono (he i) ?_)
    unfold N σ
    rw [covariantExtension, controlled_output_labelled, outputUnitary_output]
    exact rotate_mono (B.U (f i)) hs
  refine le_trans ?_ (decoder_le N hm σ he hi)
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < m)).mpr
  refine le_trans ?_ (sum_le_sum (s := univ) fun i _ => hone i)
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_div]
  linarith

/-- A single pure block input and its conjugates suffice for the lower
bound. The supremum over such inputs need not be attained. -/
theorem decoding_lower [Nonempty I] (T : KrausChannel I O K)
    (e : O ↪ D) (B : ErrorBasis D G) {m k : ℕ} (hm : 0 < m)
    (hc : m * k ≤ Fintype.card D) :
    maxMass T k / 2 ≤ success ((padOutput T e).covariantExtension B.U) m := by
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  apply maxMass_le
  intro v hv s hs
  let ρ := pureState v hv
  obtain ⟨P,Q,hp,hq,hf,hσ,ht,hw⟩ :=
    spectral_test (T.output ρ) (outputInclusion_isometry e) s
  have h : Q ≤ ((padOutput T e).output ρ).matrix := by
    rw [output_matrix, padOutput_map]
    exact hσ
  have hd : P.trace.re * m ≤ Fintype.card D := by
    rw [ht, mul_comm]
    exact_mod_cast (Nat.mul_le_mul_left m hs).trans hc
  have hdec := orbit_decoding (padOutput T e) B hm ρ hp hq hf h hd
  rw [hw, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)] at hdec
  exact hdec

end Noncomputability.Advances.Strong
end
end


/- Advances.Strong.Upper -/
section
/-!
# Converse for arbitrary inputs across all data and control registers

Conditioning on the measured label leaves a joint input on the data.
Its spectral decomposition suffices because each fixed decoding effect
has linear expectation.
-/

noncomputable section
namespace Noncomputability.Advances.Strong
open Nonadditivity Entropy Channels Channels.KrausChannel NonadditiveEntropy Channel Finset StateEnsembles
open scoped Matrix MatrixOrder ComplexOrder
variable {I O D K G : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype O] [DecidableEq O] [Fintype D] [DecidableEq D] [Fintype K]
  [Fintype G] [DecidableEq G]

omit [Nonempty I] in
private theorem pay_of_pure (N : KrausChannel I D K)
    (E : Matrix D D ℂ) {b : ℝ}
    (h : ∀ (v : I → ℂ) (hv : ∑ i, Complex.normSq (v i) = 1),
      pay (N.output (pureState v hv)).matrix E ≤ b) (ρ : DensityMatrix I) :
    pay (N.output ρ).matrix E ≤ b := by
  let f := imageEnsemble N (spectralSignals ρ)
  have hf : f.average = N.output ρ := by unfold f; rw [average_image, spectral_average]
  rw [← hf, Ensemble.average]
  apply pay_mixture_le
  intro i
  exact h _ (EntropyMixtures.unitaryWeights_col_sum ρ.positive.isHermitian.eigenvectorUnitary
    ((Fintype.equivFin I).symm i))

theorem pay_upper (T : KrausChannel I O K) (e : O ↪ D) (B : ErrorBasis D G)
    {k : ℕ} (hk : 0 < k) {E : Matrix D D ℂ} (he : E.PosSemidef) (hi : E ≤ 1)
    (ρ : DensityMatrix (G × I)) :
    pay (((padOutput T e).covariantExtension B.U).output ρ).matrix E ≤
      maxMass T k + (maxMass T k / k) * E.trace.re := by
  rw [covariantExtension, controlled_output_mixture]
  apply pay_mixture_le
  intro z
  apply pay_of_pure
  intro v hv
  let U := (B.U z : Matrix D D ℂ)
  let V := outputInclusion e
  have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self (B.U z)
  have hV : (U * V)ᴴ * (U * V) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hu,
      Matrix.one_mul]
    exact outputInclusion_isometry e
  have hs := spectral_upper (T.output (pureState v hv)) hV hk (maxMass_pos T k hk).le
    (mass_le_maxMass T k v hv) he hi
  rw [output_matrix, outputUnitary_map, padOutput_map]
  simpa only [output_matrix, Matrix.conjTranspose_mul, Matrix.mul_assoc, U, V] using hs

/-- A dimension bound on the average trace controls the tail of the
output spectrum, including for arbitrary entangled codewords. -/
theorem decoding_upper [Nonempty G] (T : KrausChannel I O K)
    (e : O ↪ D) (B : ErrorBasis D G) {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    {a : ℝ} (hc : (Fintype.card D : ℝ) ≤ a * (m : ℝ) * k) :
    success ((padOutput T e).covariantExtension B.U) m ≤ (1 + a) * maxMass T k := by
  apply success_le _ hm
  rintro p ⟨ρ,E,he,hi,rfl⟩
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < m)).mpr
  refine (sum_le_sum (s := univ) fun i _ =>
    pay_upper T e B hk (he i) (effect_le_one he hi i) (ρ i)).trans ?_
  have htr : ∑ i, (E i).trace.re = (Fintype.card D : ℝ) := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, hi, Matrix.trace_one, Complex.natCast_re]
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_sum, htr]
  have hw := maxMass_pos T k hk
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc
    (show 0 ≤ maxMass T k / k by positivity))).trans_eq ?_
  have hkn : (k : ℝ) ≠ 0 := by positivity
  field_simp

end Noncomputability.Advances.Strong
end
end


/- Advances.Strong.Transfer -/
section
/-!
# Classical capacity and decoding after Pauli randomization

Both finite estimates hold at every length. At the prescribed count we
use the actual number of messages in the two decoding arguments. This
avoids discarding any codewords and gives factors `1/2` and `3`.
-/

noncomputable section
namespace Noncomputability.Advances.Strong
open Nonadditivity RegularizedHolevo

private theorem bounds (T : Channel) (R : ℝ) (n : ℕ) {m : ℕ} (hm : 0 < m)
    (hc : m * rankBudget R n ≤ (size T) ^ (n + 1))
    {a : ℝ} (hd : (↑((size T) ^ (n+1) : ℕ) : ℝ) ≤ a * m * rankBudget R n) :
    overlap T R n / 2 ≤ success (positiveTensorPower (extension T).kraus n) m ∧
      success (positiveTensorPower (extension T).kraus n) m ≤ (1 + a) * overlap T R n := by
  let _ : NeZero T.input := ⟨T.input_pos.ne'⟩
  have hcard : Fintype.card (PositiveTensorIndex (Fin (size T)) n) = (size T) ^ (n+1) := by
    rw [positiveTensorIndex_card, Fintype.card_fin]
  rw [success_relabel (extension_power T n)]
  constructor
  · apply decoding_lower _ _ _ hm
    rw [hcard]
    exact hc
  · apply decoding_upper _ _ _ hm (rankBudget_pos R n)
    rw [hcard]
    exact hd

theorem dyadic_bounds (T : Channel) (R : ℝ) (hr : 0 ≤ R) (hd : R ≤ bits T) (n : ℕ) :
    overlap T R n / 2 ≤
      success (positiveTensorPower (extension T).kraus n) (dyadic (bits T) R n) ∧
      success (positiveTensorPower (extension T).kraus n) (dyadic (bits T) R n) ≤
        2 * overlap T R n := by
  obtain ⟨he,_,_⟩ := counts hr hd n
  have hu := bounds T R n (m := dyadic (bits T) R n) (by unfold dyadic; positivity)
    he.le (a := 1) (by rw [size, ← he, Nat.cast_mul, one_mul])
  simpa only [one_add_one_eq_two] using hu

theorem prescribed_bounds (T : Channel) (R : ℝ) (hr : 0 ≤ R) (hd : R ≤ bits T) (n : ℕ) :
    overlap T R n / 2 ≤ block (extension T) ((bits T : ℝ) - R) n ∧
      block (extension T) ((bits T : ℝ) - R) n ≤ 3 * overlap T R n := by
  obtain ⟨he,hl,hu⟩ := counts hr hd n
  have hc := (Nat.mul_le_mul_right (rankBudget R n) hl).trans_eq he
  have h := bounds T R n (count_pos _ _) hc (a := 2) (by
    rw [size, ← he]
    exact_mod_cast Nat.mul_le_mul_right (rankBudget R n) hu.le)
  norm_num only [show (1:ℝ) + 2 = 3 by norm_num] at h
  exact h

theorem pauli_transfer :
    ∃ (M : Channel → Channel) (f : MatrixCode → MatrixCode), Computable f ∧
      (∀ s T, Encodes s T → Encodes (f s) (M T)) ∧ ∀ T,
        (M T).output = 2^(Nat.clog 2 T.output) ∧
        (∀ n, (M T).c n = (Nat.clog 2 T.output : ℝ) - T.h n) ∧
        (M T).C = (Nat.clog 2 T.output : ℝ) - T.hInf ∧
        ∀ R : ℝ, 0 ≤ R → R ≤ (Nat.clog 2 T.output : ℝ) → ∀ n,
          overlap T R n / 2 ≤ block (M T) ((Nat.clog 2 T.output : ℝ) - R) n ∧
          block (M T) ((Nat.clog 2 T.output : ℝ) - R) n ≤ 3 * overlap T R n := by
  exact ⟨extension, code, code_rec.to_comp, fun _ _ h => encodes_extension h,
    fun T => ⟨rfl, extension_c T, extension_C T, prescribed_bounds T⟩⟩

end Noncomputability.Advances.Strong
end
end

open Noncomputability Noncomputability.Advances Noncomputability.Advances.Strong

theorem solution :
    ∃ (M : Channel → Channel) (f : MatrixCode → MatrixCode), Computable f ∧
      (∀ s T, Encodes s T → Encodes (f s) (M T)) ∧ ∀ T,
        (M T).output = 2^(Nat.clog 2 T.output) ∧
        (∀ n, (M T).c n = (Nat.clog 2 T.output : ℝ) - T.h n) ∧
        (M T).C = (Nat.clog 2 T.output : ℝ) - T.hInf ∧
        ∀ R : ℝ, 0 ≤ R → R ≤ (Nat.clog 2 T.output : ℝ) → ∀ n,
          overlap T R n / 2 ≤ block (M T) ((Nat.clog 2 T.output : ℝ) - R) n ∧
          block (M T) ((Nat.clog 2 T.output : ℝ) - R) n ≤ 3 * overlap T R n :=
  @Noncomputability.Advances.Strong.pauli_transfer
