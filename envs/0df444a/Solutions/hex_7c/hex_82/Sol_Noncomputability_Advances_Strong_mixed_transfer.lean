-- Prove2me | solution 1 for Noncomputability.Advances.Strong.mixed_transfer
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-14T07:18:27.366881+00:00
-- url     : https://prove2.me/submissions/2aca11f7-611a-4f2c-8767-e1fbf2b7d284

import Definitions.hex_89.hex_ac.Def_NCCode05
import Definitions.hex_b4.hex_45.Def_NCSharing04
import Definitions.hex_07.hex_5b.Def_NCCriterion
import Definitions.hex_ab.hex_3d.Def_NCOperators
import Definitions.hex_e2.hex_6b.Def_NCModel

/- Advances.Strong.Mixed -/
section
/-!
# Appending a maximally mixed qubit

A fair public flag independent of the input adds exactly one bit per use
to minimum output entropy. The rational Choi matrix consists of two copies
of the original matrix scaled by one half, with zero off-diagonal blocks.
-/

noncomputable section
namespace Noncomputability.Advances.Strong
open Nonadditivity Entropy Channels RegularizedHolevo StateEnsembles
open Noncomputability.Sharing Channel
open Filter Topology

namespace Mixed

def fair (F : Type) [Fintype F] [Nonempty F] : FlagLaw F where
  weight _ := 1 / Fintype.card F
  nonneg _ := by positivity
  sum_one := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp

lemma fair_state (F : Type) [Fintype F] [DecidableEq F] [Nonempty F] :
    (fair F).state = maximallyMixed F := by
  apply DensityMatrix.ext
  ext i j
  by_cases h : i = j <;> simp [FlagLaw.state, fair, maximallyMixed, h]

section
variable (F G : Type) [Fintype F] [DecidableEq F] [Nonempty F]
    [Fintype G] [DecidableEq G] [Nonempty G]
variable {I O K J P L : Type} [Fintype I] [DecidableEq I] [Fintype O] [Fintype K]
    [Fintype J] [DecidableEq J] [Fintype P] [Fintype L]
    (N : KrausChannel I O K) (M : KrausChannel J P L)

def tag := flagged (fair F) (fun _ => N)

lemma tag_entropy [DecidableEq O] (ρ : DensityMatrix I) :
    ((tag F N).output ρ).vonNeumann =
      (N.output ρ).vonNeumann + Real.log (Fintype.card F) := by
  rw [tag, flagged_output (fair F) (fun _ => N) ρ (N.output ρ) (fun _ => rfl),
    fair_state, DensityMatrix.tensor_entropy, maximallyMixed_entropy, add_comm]

lemma tag_minimum [DecidableEq O] [Nonempty I] :
    (tag F N).minimumEntropy = N.minimumEntropy + Real.log (Fintype.card F) := by
  apply le_antisymm
  · rw [← sub_le_iff_le_add]
    refine le_csInf (N.outputs_nonempty.image DensityMatrix.vonNeumann) ?_
    rintro _ ⟨_, ⟨ρ, rfl⟩, rfl⟩
    rw [sub_le_iff_le_add, ← tag_entropy]
    exact minimumEntropy_le (show (tag F N).output ρ ∈ (tag F N).outputs from ⟨ρ,rfl⟩)
  · refine le_csInf ((tag F N).outputs_nonempty.image DensityMatrix.vonNeumann) ?_
    rintro _ ⟨_, ⟨ρ,rfl⟩, rfl⟩
    rw [tag_entropy]
    exact add_le_add_left (minimumEntropy_le (show N.output ρ ∈ N.outputs from ⟨ρ,rfl⟩)) _

private def shuffle (A B C D : Type) : ((A × B) × C × D) ≃ ((A × C) × B × D) where
  toFun x := ((x.1.1,x.2.1),(x.1.2,x.2.2))
  invFun x := ((x.1.1,x.2.1),(x.1.2,x.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Independent uniform flags regroup into a uniform flag on the product.
The input registers do not change. -/
def tag_tensor : Relabel ((tag F N).tensor (tag G M)) (tag (F × G) (N.tensor M)) where
  input := Equiv.refl _
  output := shuffle _ _ _ _
  env := shuffle _ _ _ _
  eq := by
    rintro ⟨⟨f,k⟩,⟨g,l⟩⟩ ⟨⟨x,b⟩,⟨y,c⟩⟩ ⟨i,j⟩
    change (tag F N).kraus (f,k) (x,b) i * (tag G M).kraus (g,l) (y,c) j =
      (tag (F × G) (N.tensor M)).kraus ((f,g),(k,l)) ((x,y),(b,c)) (i,j)
    simp only [tag, flagged_kraus, Prod.mk.injEq]
    by_cases hx : x = f
    · by_cases hy : y = g
      · have h : (fair (F × G)).weight (f,g) = (fair F).weight f * (fair G).weight g := by
          simp [fair, Fintype.card_prod, one_div, mul_comm]
        rw [if_pos hx, if_pos hy, if_pos ⟨hx,hy⟩, h,
          Real.sqrt_mul ((fair F).nonneg _), Complex.ofReal_mul]
        change _ = _ * (N.kraus k b i * M.kraus l c j)
        ring
      · simp [hy]
    · simp [hx]

end

/-- The high output digit stores the fair qubit. -/
def channel (T : Channel) : Channel where
  input := T.input
  output := 2 * T.output
  env := 2 * T.env
  input_pos := T.input_pos
  output_pos := Nat.mul_pos (by decide) T.output_pos
  kraus := ((tag (Fin 2) T.kraus).reindex (Equiv.refl _) finProdFinEquiv).reindexKraus
    finProdFinEquiv

def base (T : Channel) : Relabel (channel T).kraus (tag (Fin 2) T.kraus) where
  input := Equiv.refl _
  output := finProdFinEquiv.symm
  env := finProdFinEquiv.symm
  eq _ _ _ := rfl

def power (T : Channel) : (n : ℕ) → Relabel (positiveTensorPower (channel T).kraus n)
    (tag (PositiveTensorIndex (Fin 2) n) (positiveTensorPower T.kraus n))
  | 0 => base T
  | n+1 => ((power T n).tensor (base T)).trans (tag_tensor _ _ _ _)

theorem block (T : Channel) (n : ℕ) : (channel T).h n = T.h n + 1 := by
  let _ : NeZero T.input := ⟨T.input_pos.ne'⟩
  let _ : NeZero (channel T).input := ⟨(channel T).input_pos.ne'⟩
  rw [Channel.h, (power T n).minimum_eq, tag_minimum, positiveTensorIndex_card,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, add_div, add_div,
    mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne', div_self (by positivity), Channel.h]

theorem limit (T : Channel) : (channel T).hInf = T.hInf + 1 :=
  tendsto_nhds_unique (channel T).h_tendsto_hInf
    ((T.h_tendsto_hInf.add tendsto_const_nhds).congr fun n => (block T n).symm)

def entry (x : MatrixCode) (i a j b : ℕ) : Fraction :=
  if a / x.2.1 = b / x.2.1 then
    (x.entry i (a % x.2.1) j (b % x.2.1)).over 2
  else (0,0,0)

def code (x : MatrixCode) : MatrixCode := MatrixCode.pack x.1 (2 * x.2.1) (entry x)

open Primrec in
theorem code_rec : Primrec code := by
  unfold code
  refine MatrixCode.pack_rec fst (nat_mul.comp (const 2) (fst.comp snd)) ?_
  let P := (((MatrixCode × ℕ) × ℕ) × ℕ) × ℕ
  have hx : Primrec (fun p : P => p.1.1.1.1) := fst.comp (fst.comp (fst.comp fst))
  have hi : Primrec (fun p : P => p.1.1.1.2) := snd.comp (fst.comp (fst.comp fst))
  have ha : Primrec (fun p : P => p.1.1.2) := snd.comp (fst.comp fst)
  have hj : Primrec (fun p : P => p.1.2) := snd.comp fst
  have hd := fst.comp (snd.comp hx)
  exact Primrec.ite (Primrec.eq.comp (nat_div.comp ha hd) (nat_div.comp snd hd))
    (Fraction.over_rec.comp
      (MatrixCode.entry_rec hx hi (nat_mod.comp ha hd) hj (nat_mod.comp snd hd)) (const 2))
    (const (0,0,0))

private lemma prod_div {d e : ℕ} (x : Fin d × Fin e) :
    (finProdFinEquiv x).val / e = x.1.val :=
  congrArg (fun z : Fin d × Fin e => z.1.val) (finProdFinEquiv.symm_apply_apply x)

private lemma prod_mod {d e : ℕ} (x : Fin d × Fin e) :
    (finProdFinEquiv x).val % e = x.2.val :=
  congrArg (fun z : Fin d × Fin e => z.2.val) (finProdFinEquiv.symm_apply_apply x)

theorem encodes {x : MatrixCode} {T : Channel} (h : Encodes x T) :
    Encodes (code x) (channel T) := by
  rw [code, h.dims.1, h.dims.2, MatrixCode.pack_eq]
  refine ⟨fun i a j b => entry x i a j b, rfl, ?_⟩
  change ∀ (i : Fin T.input) (a : Fin (2 * T.output))
    (j : Fin T.input) (b : Fin (2 * T.output)), _
  intro i a j b
  obtain ⟨⟨f,u⟩,rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨g,v⟩,rfl⟩ := finProdFinEquiv.surjective b
  change (((tag (Fin 2) T.kraus).reindex (Equiv.refl _) finProdFinEquiv).reindexKraus
    finProdFinEquiv).map (Matrix.single i j 1) (finProdFinEquiv (f,u)) (finProdFinEquiv (g,v)) =
    ((entry x i (finProdFinEquiv (f,u)) j (finProdFinEquiv (g,v))).rat : ℂ)
  have hm := (tag (Fin 2) T.kraus).reindex_map (Equiv.refl _) finProdFinEquiv
    (Matrix.single i j 1)
  rw [Matrix.reindex_refl_refl] at hm
  rw [KrausChannel.reindexKraus_map, hm, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, tag, flagged_entry, entry, h.dims.2,
    prod_div, prod_div, prod_mod, prod_mod]
  simp only [Fin.val_inj]
  by_cases hf : f = g
  · rw [if_pos hf, if_pos hf, h.entry, Fraction.rat_over _ _ (by decide)]
    simp [fair, div_eq_mul_inv, mul_comm]
  · simp [hf, Fraction.rat]

end Mixed

/-- A computable Choi transformation increases every block minimum, and
its regularization, by one bit per channel use. -/
theorem mixed_transfer :
    ∃ (N : Channel → Channel) (g : MatrixCode → MatrixCode), Computable g ∧
      (∀ s T, Encodes s T → Encodes (g s) (N T)) ∧
      ∀ T, (N T).output = 2 * T.output ∧ (∀ n, (N T).h n = T.h n + 1) ∧
        (N T).hInf = T.hInf + 1 :=
  ⟨Mixed.channel, Mixed.code, Mixed.code_rec.to_comp, fun _ _ h => Mixed.encodes h,
    fun T => ⟨rfl, Mixed.block T, Mixed.limit T⟩⟩

end Noncomputability.Advances.Strong
end
end

open Noncomputability

theorem solution :
    ∃ (N : Channel → Channel) (g : MatrixCode → MatrixCode), Computable g ∧
      (∀ s T, Encodes s T → Encodes (g s) (N T)) ∧
      ∀ T, (N T).output = 2 * T.output ∧ (∀ n, (N T).h n = T.h n + 1) ∧
        (N T).hInf = T.hInf + 1 :=
  @Noncomputability.Advances.Strong.mixed_transfer
