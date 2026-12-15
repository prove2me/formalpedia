-- Prove2me | solution 1 for Noncomputability.Advances.exact_cuts
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-14T07:18:11.281002+00:00
-- url     : https://prove2.me/submissions/a5b02ee4-8f01-482c-b103-f718d2e10825

import Definitions.hex_89.hex_ac.Def_NCCode05
import Definitions.hex_b4.hex_45.Def_NCSharing04
import Definitions.hex_fe.hex_b4.Def_NCSharing02
import Definitions.hex_e2.hex_6b.Def_NCModel

/- Advances.Threshold.Exact -/
section
/-!
# Strict cuts as sets of raw codes

The matrix must have the declared shape, positive dimensions and partial
trace equal to the identity. A finite rational Gram factor witnesses
positivity. Together these checks recognize exactly the Choi descriptions
of channels, including every signed fraction representation of each entry.
Intersecting with this domain excludes every malformed input from the cuts.
-/

noncomputable section
namespace Noncomputability.Advances
open Encodable
open scoped Matrix

namespace Threshold

private def delta (i j : ℕ) : Fraction := if i = j then (1,0,0) else (0,0,0)

private def Traces (s : MatrixCode) : Prop :=
  ∀ i < s.1, ∀ j < s.1,
    (Fraction.sum s.2.1 fun x => s.entry i x j x).rat = (delta i j).rat

private def Check (s : MatrixCode) (w : GramCode) : Prop :=
  0 < s.1 ∧ 0 < s.2.1 ∧ s.rebuild = s ∧ Traces s ∧ GramCode.Fits s w

open Primrec in
private theorem trace_rec : PrimrecPred Traces := by
  unfold Traces
  refine GramCode.bounded fst ?_
  refine GramCode.bounded (fst.comp fst) ?_
  let X := (MatrixCode × ℕ) × ℕ
  have hs : Primrec (fun z : X => z.1.1) := fst.comp fst
  have hi : Primrec (fun z : X => z.1.2) := snd.comp fst
  have hj : Primrec (fun z : X => z.2) := snd
  refine GramCode.rat_eq_rec ?_ (Primrec.ite (Primrec.eq.comp hi hj)
    (const (1,0,0)) (const (0,0,0)))
  exact Fraction.sum_rec (fst.comp (snd.comp hs)) (Primrec₂.mk
    (MatrixCode.entry_rec (hs.comp fst) (hi.comp fst) snd (hj.comp fst) snd))

open Primrec in
private theorem check_rec : PrimrecRel Check := by
  have hs : Primrec (fun z : MatrixCode × GramCode => z.1) := fst
  exact (nat_lt.comp (const 0) (fst.comp hs)).and
    ((nat_lt.comp (const 0) (fst.comp (snd.comp hs))).and
      ((Primrec.eq.comp (MatrixCode.rebuild_rec.comp hs) hs).and
        ((trace_rec.comp hs).and (GramCode.fits_rec.comp hs snd))))

private theorem delta_eq {d : ℕ} (i j : Fin d) :
    ((delta i j).rat : ℂ) = (1 : Matrix (Fin d) (Fin d) ℂ) i j := by
  by_cases h : i = j <;> simp [delta, Fraction.rat, Matrix.one_apply, Fin.ext_iff.symm, h]

private theorem traces_of_encodes {s : MatrixCode} {T : Channel} (h : Encodes s T) :
    Traces s := by
  unfold Traces
  rw [h.dims.1, h.dims.2]
  intro i hi j hj
  apply Rat.cast_injective (α := ℂ)
  rw [Fraction.rat_sum, Rat.cast_sum, delta_eq (⟨i,hi⟩ : Fin T.input) ⟨j,hj⟩,
    ← T.choi_trace]
  exact Finset.sum_congr rfl fun x _ => (h.entry ⟨i,hi⟩ ⟨j,hj⟩ x x).symm

private theorem rebuild_of_encodes {s : MatrixCode} {T : Channel} (h : Encodes s T) :
    s.rebuild = s := by
  obtain ⟨a,rfl,_⟩ := h
  rw [MatrixCode.rebuild, MatrixCode.pack_eq]
  simp only [MatrixCode.entry_ofFn]

private def operators (s : MatrixCode) (w : GramCode) (k : Fin w.1) :
    Matrix (Fin s.2.1) (Fin s.1) ℂ :=
  Matrix.of fun x i => ((GramCode.value w k i x).rat : ℂ)

private theorem operators_gram {s : MatrixCode} {w : GramCode} (h : GramCode.Fits s w)
    (i j : Fin s.1) (x y : Fin s.2.1) :
    (∑ k, operators s w k x i * operators s w k y j) =
      ((s.entry i x j y).rat : ℂ) := by
  rw [h i i.isLt x x.isLt j j.isLt y y.isLt, GramCode.dot_rat]
  simp only [operators, Matrix.of_apply, Rat.cast_sum, Rat.cast_mul]

private theorem operators_complete {s : MatrixCode} {w : GramCode}
    (ht : Traces s) (hf : GramCode.Fits s w) :
    ∑ k, (operators s w k)ᴴ * operators s w k = 1 := by
  ext i j : 1
  have h := congrArg (fun q : ℚ => (q : ℂ)) (ht i i.isLt j j.isLt)
  change ((Fraction.sum s.2.1 fun x => s.entry i x j x).rat : ℂ) =
    ((delta i j).rat : ℂ) at h
  rw [Fraction.rat_sum, Rat.cast_sum, delta_eq i j] at h
  rw [← h]
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [← operators_gram hf i j x x]
  simp only [operators, Matrix.of_apply, star_ratCast]

/-- The successful witness gives actual Kraus matrices on the declared spaces. -/
private theorem check_iff (s : MatrixCode) : (∃ w, Check s w) ↔ ∃ T, Encodes s T := by
  constructor
  · rintro ⟨w,hi,ho,hs,ht,hf⟩
    let T : Channel := ⟨s.1,s.2.1,w.1,hi,ho,⟨operators s w,operators_complete ht hf⟩⟩
    refine ⟨T,fun i x j y => s.entry i x j y,?_,?_⟩
    · rw [MatrixCode.rebuild, MatrixCode.pack_eq] at hs
      exact hs.symm
    · intro i x j y
      rw [T.choi_entry]
      change (∑ k : Fin w.1, operators s w k x i * star (operators s w k y j)) =
        ((s.entry i x j y).rat : ℂ)
      rw [← operators_gram hf i j x y]
      simp only [operators, Matrix.of_apply, star_ratCast]
  · rintro ⟨T,h⟩
    obtain ⟨w,_,hf⟩ := h.has_dilation_table
    exact ⟨w,h.dims.1.symm ▸ T.input_pos,h.dims.2.symm ▸ T.output_pos,
      rebuild_of_encodes h,traces_of_encodes h,hf⟩

theorem domain : REPred (fun s : MatrixCode => ∃ T, Encodes s T) := by
  let d := fun k : ℕ => (decode (α := GramCode) k).getD default
  have hd : Computable d := Primrec.option_getD_default.to_comp.comp Computable.decode
  have h : ComputablePred (fun z : MatrixCode × ℕ => Check z.1 (d z.2)) :=
    comp_pred (PrimrecPred.computablePred check_rec)
      (Computable.fst.pair (hd.comp Computable.snd))
  refine (search_re h).of_eq fun s => ?_
  rw [← check_iff]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨d k,hk⟩
  · rintro ⟨w,hw⟩
    exact ⟨encode w, by simpa only [d,encodek,Option.getD_some] using hw⟩

private theorem exact_cut (F : Channel → Fraction → Prop)
    (cut : ∃ p : MatrixCode × Fraction → Prop, REPred p ∧
      ∀ s T, Encodes s T → ∀ r : Fraction, p (s,r) ↔ F T r) :
    REPred (fun z : MatrixCode × Fraction => ∃ T, Encodes z.1 T ∧ F T z.2) := by
  obtain ⟨p,hp,he⟩ := cut
  let valid (z : MatrixCode × Fraction) :=
    Part.assert (∃ T, Encodes z.1 T) (fun _ => Part.some ())
  let test (z : MatrixCode × Fraction) (_ : Unit) :=
    Part.assert (p z) (fun _ => Part.some ())
  have hv : Partrec valid := Partrec.comp domain Computable.fst
  have ht : Partrec₂ test := (Partrec.comp hp Computable.fst).to₂
  refine (hv.bind ht).dom_re.of_eq fun z => ?_
  have h : (valid z >>= test z).Dom ↔ (∃ T, Encodes z.1 T) ∧ p z := by
    simp [valid, test, Part.dom_iff_mem, Part.mem_bind_iff, Part.mem_assert_iff]
  refine h.trans ⟨?_,?_⟩
  · rintro ⟨⟨T,hT⟩,hz⟩
    exact ⟨T,hT,(he _ _ hT _).mp hz⟩
  · rintro ⟨T,hT,hz⟩
    exact ⟨⟨T,hT⟩,(he _ _ hT _).mpr hz⟩

end Threshold

theorem valid_re : REPred (fun s : MatrixCode => ∃ T, Encodes s T) := Threshold.domain

theorem exact_cuts :
    REPred (fun z : MatrixCode × Fraction => ∃ T, Encodes z.1 T ∧ z.2.val < T.Q) ∧
    REPred (fun z : MatrixCode × Fraction => ∃ T, Encodes z.1 T ∧ z.2.val < T.P) ∧
    REPred (fun z : MatrixCode × Fraction => ∃ T, Encodes z.1 T ∧ z.2.val < T.C) ∧
    REPred (fun z : MatrixCode × Fraction => ∃ T, Encodes z.1 T ∧ T.hInf < z.2.val) :=
  ⟨Threshold.exact_cut (fun T r => r.val < T.Q) quantum_cut,
    Threshold.exact_cut (fun T r => r.val < T.P) private_cut,
    Threshold.exact_cut (fun T r => r.val < T.C) classical_cut,
    Threshold.exact_cut (fun T r => T.hInf < r.val) entropy_cut⟩

end Noncomputability.Advances
end
end

open Noncomputability

theorem solution :
    REPred (fun z : MatrixCode × Fraction => ∃ T, Encodes z.1 T ∧ z.2.val < T.Q) ∧
    REPred (fun z : MatrixCode × Fraction => ∃ T, Encodes z.1 T ∧ z.2.val < T.P) ∧
    REPred (fun z : MatrixCode × Fraction => ∃ T, Encodes z.1 T ∧ z.2.val < T.C) ∧
    REPred (fun z : MatrixCode × Fraction => ∃ T, Encodes z.1 T ∧ T.hInf < z.2.val) :=
  @Noncomputability.Advances.exact_cuts
