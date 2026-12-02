-- Prove2me | solution 1 for GL2QFT.Circuits.shorDlog_boundedError_of_powMul
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @marozols
-- created : 2026-12-02T16:10:59.53641+00:00
-- url     : https://prove2.me/submissions/688753b3-e114-4e43-9cfc-9075cf910af8
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_14.hex_d3.Thm_GL2QFT_Circuits_shorDlog_frequencyMass
import Theorems.hex_cf.hex_b8.Thm_GL2QFT_Circuits_shorDlog_jointGcd_tail
import Theorems.hex_b5.hex_ac.Thm_GL2QFT_Circuits_shorDlog_gcdRecover_circuit
import Theorems.hex_91.hex_44.Thm_GL2QFT_Circuits_shorDlog_fourierReadout_circuit
import Theorems.hex_ef.hex_37.Thm_GL2QFT_Circuits_qftModN_uniform
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime

set_option autoImplicit false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open GL2QFT.Circuits.ShorSampling ShorCleanSemanticsRL ShorCleanCodesRL

namespace ShorForward

-- The precision suffix is unary. Every field in the preceding description ends in 00.
private def Terminated (s : Str) : Prop := s = [] ∨ ∃ t, s = t ++ [false]

private lemma terminated_append {x y : Str} (hx : Terminated x) (hy : Terminated y) :
    Terminated (x ++ y) := by
  rcases hy with rfl | ⟨t, rfl⟩
  · simpa using hx
  · exact Or.inr ⟨x ++ t, (List.append_assoc ..).symm⟩

private lemma terminated_flatMap {α : Type} (f : α → Str) (xs : List α)
    (hf : ∀ a, Terminated (f a)) : Terminated (xs.flatMap f) := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons a xs ih => exact terminated_append (hf a) ih

private lemma terminated_bin (n : ℕ) : Terminated (LocalHamiltonian.encBin n) :=
  Or.inr ⟨n.bits.flatMap (fun b => [true, b]) ++ [false], by simp [LocalHamiltonian.encBin]⟩

private lemma field_terminated (D : FieldData) : Terminated D.encData := by
  unfold FieldData.encData
  refine terminated_append (terminated_append (terminated_append
    (terminated_append (terminated_bin D.p) (terminated_bin D.r)) ?_) ?_) ?_
  · exact terminated_flatMap _ _ (fun _ => terminated_bin _)
  · exact terminated_flatMap _ _ (fun _ => terminated_flatMap _ _ (fun _ => terminated_bin _))
  · exact terminated_flatMap _ _ (fun _ => terminated_flatMap _ _ (fun _ => terminated_bin _))

private def unaryPart (xs : Str) : Str :=
  let suffix := xs.reverse.tail
  suffix.take (suffix.findIdx fun b => !b)

private lemma take_ones (k : ℕ) (tail : Str) (ht : tail = [] ∨ ∃ s, tail = false :: s) :
    (List.replicate k true ++ tail).take
      ((List.replicate k true ++ tail).findIdx fun b => !b) = List.replicate k true := by
  induction k with
  | zero => rcases ht with rfl | ⟨s,rfl⟩ <;> rfl
  | succ k ih => simpa [List.replicate_succ, List.findIdx_cons] using congrArg (List.cons true) ih

private lemma unaryPart_field (D : FieldData) (k : ℕ) :
    unaryPart (D.encData ++ encNat k) = List.replicate k true := by
  have ht : D.encData.reverse = [] ∨ ∃ s, D.encData.reverse = false :: s := by
    rcases field_terminated D with he | ⟨t, he⟩
    · simp [he]
    · exact Or.inr ⟨t.reverse, by simp [he]⟩
  simpa [unaryPart, encNat, List.reverse_append] using take_ones k _ ht

private def trials (k : ℕ) := 2 * k + 4

private def printTrials (xs : Str) : Str :=
  unaryPart xs ++ unaryPart xs ++ [true, true, true, true, false]

private lemma printTrials_field (D : FieldData) (k : ℕ) :
    printTrials (D.encData ++ encNat k) = encNat (trials k) := by
  rw [printTrials, unaryPart_field]
  simp only [encNat, trials, two_mul, List.replicate_add, List.append_assoc]
  rfl

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic in
private lemma printTrials_poly : PolyTimeComputable printTrials := by
  have hr : OAI.MetricKMedian.Binary.Automatic.Poly (List.reverse : Str → Str) :=
    QMCNumericRuntime.parser_reverse_poly
  let suffix := fun xs : Str => xs.reverse.tail
  have hs : Poly suffix := Poly.comp Poly.list_tail hr
  have hlen : Poly (fun xs => (suffix xs).findIdx fun b => !b) :=
    Poly.list_findIdx (Poly.comp Poly.bool_not Poly.snd) hs
  have hu : Poly unaryPart := Poly.comp
    (f := fun p : Str × ℕ => p.1.take p.2)
    (g := fun xs : Str => (suffix xs, (suffix xs).findIdx fun b => !b))
    QMCNumericRuntime.parser_take_poly (Poly.pair hs hlen)
  have hdouble := Poly.comp (f := fun p : Str × Str => p.1 ++ p.2) Poly.list_append (Poly.pair hu hu)
  have ⟨p⟩ : Poly printTrials :=
    Poly.comp (f := fun p : Str × Str => p.1 ++ p.2)
      (g := fun xs : Str => (unaryPart xs ++ unaryPart xs, [true, true, true, true, false]))
      Poly.list_append (Poly.pair hdouble (OAI.MetricKMedian.Binary.Automatic.Poly.const (α := Str) (β := Str) [true, true, true, true, false]))
  exact ⟨((BooleanLists.packProgram.comp p).comp BooleanLists.unpackProgram).stock⟩

private lemma trials_bound (D : FieldData) (k : ℕ) :
    trials k ≤ 2 * (Nat.log 2 D.q + k + 2)^2 := by
  have hl : k + 2 ≤ Nat.log 2 D.q + k + 2 := by omega
  have hp := Nat.le_self_pow (by decide : 2 ≠ 0) (Nat.log 2 D.q + k + 2)
  unfold trials
  omega

private lemma product_mass {N M : ℕ} [NeZero N] (d : ZMod N) (u v : Fin M → ZMod N) :
    (∏ i, frequencyMass d (u i) (v i)) =
      if v = (fun i => u i * d) then ((N : ℝ)⁻¹)^M else 0 := by
  classical
  split_ifs with he
  · subst v
    simp [shorDlog_frequencyMass]
  · have hn : ∃ i, v i ≠ u i * d := by
      by_contra! h
      exact he (funext h)
    obtain ⟨i, hi⟩ := hn
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [shorDlog_frequencyMass, hi])

private lemma ideal_bound {N W : ℕ} [NeZero N] (m : ℕ) (d : ZMod N)
    (decode : ℕ → ℕ → List (ℕ × ℕ) → ℕ)
    (hrec : ∀ uvs : List (ℕ × ℕ),
      (∀ p ∈ uvs, p.1 < N ∧ p.2 < N ∧ (p.2 : ZMod N) = (p.1 : ZMod N) * d) →
      (uvs.map Prod.fst).foldl Nat.gcd N = 1 → decode N W uvs = d.val) :
    idealBad (m + 2) W d decode (zmodCode W N d) ≤ (1/2 : ℝ)^m := by
  classical
  let M := m + 2
  let bad (u : Fin M → ZMod N) := (List.ofFn fun i => (u i).val).foldl Nat.gcd N ≠ 1
  let w := ((N : ℝ)⁻¹)^M
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have per (u : Fin M → ZMod N) :
      (∑ v : Fin M → ZMod N, if word W (decode N W (transcript u v)) = zmodCode W N d
        then 0 else ∏ i, frequencyMass d (u i) (v i)) ≤ if bad u then w else 0 := by
    let v₀ : Fin M → ZMod N := fun i => u i * d
    rw [Finset.sum_eq_single v₀]
    · have hprod : (∏ i, frequencyMass d (u i) (v₀ i)) = w := by simp [product_mass, v₀, w]
      rw [hprod]
      by_cases h : bad u
      · simp only [if_pos h]
        split <;> first | exact hw | exact le_rfl
      · have hv : ∀ p ∈ transcript u v₀,
            p.1 < N ∧ p.2 < N ∧ (p.2 : ZMod N) = (p.1 : ZMod N) * d := by
          intro p hp
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
          exact ⟨(u i).val_lt, (v₀ i).val_lt, by simp [v₀]⟩
        have hg : ((transcript u v₀).map Prod.fst).foldl Nat.gcd N = 1 := by
          simpa [bad, transcript, List.map_ofFn, Function.comp_def] using h
        have he : word W (decode N W (transcript u v₀)) = zmodCode W N d := by
          rw [hrec _ hv hg]
          rfl
        simp [h, he]
    · intro v _ hne
      rw [product_mass, if_neg hne]
      simp
    · simp
  calc
    _ ≤ ∑ u : Fin M → ZMod N, if bad u then w else 0 := Finset.sum_le_sum (fun u _ => per u)
    _ = ((Finset.univ.filter bad).card : ℝ) / (N : ℝ)^M := by
      rw [← Finset.sum_filter]
      simp [w, div_eq_mul_inv]
    _ ≤ _ := shorDlog_jointGcd_tail N m

end ShorForward

open ShorForward in
theorem solution
    {P : FieldData → Prop}
    {X : FieldData → Type} [∀ D, Fintype (X D)] [∀ D, DecidableEq (X D)]
    {mX : FieldData → ℕ} (cx : ∀ D, X D → Qubits (mX D))
    (N W : FieldData → ℕ) [∀ D, NeZero (N D)]
    (dlogMap : ∀ D, X D → ZMod (N D))
    (mulInv : ∀ D, ZMod (N D) → X D)
    (hInj : ∀ D, P D → Function.Injective (mulInv D))
    (hInv : ∀ D, P D → ∀ x : X D, mulInv D (dlogMap D x) = x)
    (hcx_inj : ∀ D, P D → Function.Injective (cx D))
    (hN : ∀ D, P D → 1 ≤ N D ∧ N D < 2 ^ W D)
    (hfN : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → f D.encData = LocalHamiltonian.encBin (N D))
    (hfW : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → f D.encData = encNat (W D))
    (hfmX : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → f D.encData = encNat (mX D))
    (hWbnd : ∃ c : ℕ, ∀ D, P D → W D ≤ c * (Nat.log 2 D.q + 2) ^ c)
    (hmXbnd : ∃ c : ℕ, ∀ D, P D → mX D ≤ c * (Nat.log 2 D.q + 2) ^ c)
    (hpow : UniformlyImplementsOn P
      (fun D => appendCode (cx D) (appendCode (zmodCode (W D) (N D)) (zmodCode (W D) (N D))))
      (fun D => appendCode (appendCode (cx D) (appendCode (zmodCode (W D) (N D)) (zmodCode (W D) (N D)))) (cx D))
      (fun D => permMat fun p : X D × (ZMod (N D) × ZMod (N D)) =>
        (p, mulInv D (p.2.1 + dlogMap D p.1 * p.2.2)))) :
    ∃ (w : FieldData→ℕ→ℕ) (c : ∀ D k,List (Instr (w D k)))
      (u : ∀ D k,EuclideanSpace ℂ (Qubits (w D k)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Qubits (w D k)))
      (hw : ∀ D,P D→∀ k,mX D ≤ w D k ∧ W D ≤ w D k),
      (∀ D,P D→∀ k v,u D k v=act (circUnitary (c D k)) v) ∧
      (∃ f : Str→Str,PolyTimeComputable f ∧ ∀ D,P D→∀ k,
        f (D.encData++encNat k)=encNat (w D k)++encLayer (c D k)) ∧
      (∃ a : ℕ,∀ D,P D→∀ k,(c D k).length ≤ a*(Nat.log 2 D.q+k+2)^a) ∧
      (∀ D (hD : P D) (k : ℕ) (x : X D),
        2*badMass (readOut (hw D hD k).2) (zmodCode (W D) (N D) (dlogMap D x))
          (u D k (basis (padTo (w D k) (cx D x)))) ≤ ((1/2 : ℝ)^k)^2) := by
  let M := fun (_ : FieldData) (k : ℕ) => trials k
  have hfM : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → ∀ k,
      f (D.encData ++ encNat k) = encNat (M D k) :=
    ⟨printTrials, printTrials_poly, fun D _ k => printTrials_field D k⟩
  have hMbnd : ∃ a : ℕ, ∀ D, P D → ∀ k, M D k ≤ a * (Nat.log 2 D.q + k + 2)^a :=
    ⟨2, fun D _ k => trials_bound D k⟩
  obtain ⟨decode, anc, f, ac, lc, hf, ha, hrec, _, hc⟩ :=
    shorDlog_gcdRecover_circuit N W M hN hfN hfW hfM hWbnd hMbnd
  have hdecoder : HasDecoder P N W M decode := ⟨anc, f, ac, lc, hf, ha, hc⟩
  have hqft := qftModN_uniform N W (fun D hD => ⟨(hN D hD).1, (hN D hD).2.le⟩)
    hfN hfW hWbnd
  obtain ⟨w, c, u, hw, hu, printer, size, hlaw⟩ :=
    shorDlog_fourierReadout_circuit cx N W dlogMap mulInv hInj hcx_inj hN hfN hfW hfmX
      hWbnd hmXbnd M hfM hMbnd decode hdecoder hqft hpow
  refine ⟨w, c, u, hw, hu, printer, size, ?_⟩
  intro D hD k x
  let d := dlogMap D x
  have hi := ideal_bound (W := W D) (2*k+2) d decode
    (hrec (N D) (W D) (hN D hD).1 (hN D hD).2 d)
  have he := (abs_le.mp (hlaw D hD k x (zmodCode (W D) (N D) d))).2
  change idealBad (M D k) (W D) d decode (zmodCode (W D) (N D) d) ≤ _ at hi
  have hpow₂ : (1 / 2 : ℝ) ^ (2*k+2) = ((1/2 : ℝ)^k)^2 / 4 := by
    rw [pow_add, mul_comm 2 k, pow_mul]
    ring
  rw [hpow₂] at hi
  rw [pow_succ (1/2 : ℝ) k] at he
  change 2 * badMass _ (zmodCode (W D) (N D) d) _ ≤ _
  dsimp only [d] at hi he ⊢
  nlinarith only [hi, he]
