-- Prove2me | solution 1 for FTQLPhases.corollary_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:48:54.201475+00:00
-- url     : https://prove2.me/submissions/8b6627e9-f759-4a76-920d-9527916c157c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_10.hex_a3.Def_FTQLPhases_Basic
import Definitions.hex_cb.hex_0a.Def_FTQLPhases_Noise
import Definitions.hex_21.hex_28.Def_FTQLPhases_Circuits
import Definitions.hex_ff.hex_02.Def_FTQLPhases_Phases
import Definitions.hex_da.hex_39.Def_FTQLPhases_Stabilizer
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_1c.hex_67.Thm_FTQLPhases_lemma_3
import Theorems.hex_eb.hex_65.Thm_FTQLPhases_lemma_4

open Matrix FTQLPhases
open scoped MatrixOrder ComplexOrder

namespace L2P

/-! ## Trace norm and trace distance -/

section TN

variable {n : Type} [Fintype n] [DecidableEq n]

theorem tn_add_le (M N : Matrix n n ℂ) :
    WildeQIT.traceNorm (M + N) ≤ WildeQIT.traceNorm M + WildeQIT.traceNorm N := by
  obtain ⟨U, hU, hUeq⟩ := (BenyOreshkov.AQEC.traceNorm_dual (M + N)).1.1
  have hc : Uᴴ * U ≤ 1 := le_of_eq (Matrix.mem_unitaryGroup_iff'.mp hU)
  have h1 := (BenyOreshkov.AQEC.traceNorm_dual M).2 U hc
  have h2 := (BenyOreshkov.AQEC.traceNorm_dual N).2 U hc
  rw [hUeq, Matrix.add_mul, Matrix.trace_add]
  exact le_trans (norm_add_le _ _) (add_le_add h1 h2)

theorem tn_nonneg (M : Matrix n n ℂ) : 0 ≤ WildeQIT.traceNorm M := by
  obtain ⟨U, _, hUeq⟩ := (BenyOreshkov.AQEC.traceNorm_dual M).1.1
  rw [hUeq]; exact norm_nonneg _

theorem tn_neg (M : Matrix n n ℂ) : WildeQIT.traceNorm (-M) = WildeQIT.traceNorm M := by
  unfold WildeQIT.traceNorm; rw [conjTranspose_neg, neg_mul_neg]

theorem tn_sub_le (M N : Matrix n n ℂ) :
    WildeQIT.traceNorm (M - N) ≤ WildeQIT.traceNorm M + WildeQIT.traceNorm N := by
  rw [sub_eq_add_neg]; exact (tn_add_le M (-N)).trans (by rw [tn_neg])

theorem tn_psd {X : Matrix n n ℂ} (hX : X.PosSemidef) : WildeQIT.traceNorm X = X.trace.re := by
  unfold WildeQIT.traceNorm
  rw [hX.isHermitian.eq, CFC.sqrt_mul_self X hX.nonneg]

theorem tn_herm {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    WildeQIT.traceNorm H = (H⁺).trace.re + (H⁻).trace.re := by
  have hp : 0 ≤ H⁺ := CFC.posPart_nonneg H
  have hm : 0 ≤ H⁻ := CFC.negPart_nonneg H
  have hPQ : H⁺ * H⁻ = 0 := CFC.posPart_mul_negPart H
  have hQP : H⁻ * H⁺ = 0 := CFC.negPart_mul_posPart H
  have e : H⁺ - H⁻ = H := CFC.posPart_sub_negPart H hH
  set P := H⁺ with hPdef
  set Q := H⁻ with hQdef
  have hsq : Hᴴ * H = (P + Q) * (P + Q) := by
    rw [hH.eq, ← e]
    simp only [sub_mul, mul_sub, add_mul, mul_add, hPQ, hQP]
    abel
  unfold WildeQIT.traceNorm
  rw [hsq, CFC.sqrt_mul_self _ (add_nonneg hp hm), trace_add, Complex.add_re]

end TN

section Chan

variable {a b c : Type} [Fintype a] [Fintype b] [Fintype c]
  [DecidableEq a] [DecidableEq b] [DecidableEq c]

theorem QChannel_sub (N : WildeQIT.QChannel a b) (X Y : Matrix a a ℂ) :
    N.apply (X - Y) = N.apply X - N.apply Y := by
  simp only [WildeQIT.QChannel.apply, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]

theorem QChannel_trace (N : WildeQIT.QChannel a b) (X : Matrix a a ℂ) :
    (N.apply X).trace = X.trace := by
  simp only [WildeQIT.QChannel.apply, Matrix.trace_sum]
  have : ∀ i, (N.K i * X * (N.K i)ᴴ).trace = ((N.K i)ᴴ * N.K i * X).trace := by
    intro i
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  simp only [this, ← Matrix.trace_sum, ← Matrix.sum_mul, N.complete, Matrix.one_mul]

theorem QChannel_posSemidef (N : WildeQIT.QChannel a b) {X : Matrix a a ℂ} (hX : X.PosSemidef) :
    (N.apply X).PosSemidef := by
  unfold WildeQIT.QChannel.apply
  exact Matrix.posSemidef_sum _ fun i _ => hX.mul_mul_conjTranspose_same (N.K i)

theorem isChannel_sub {f : Matrix a a ℂ → Matrix b b ℂ} (hf : IsChannel f) (X Y : Matrix a a ℂ) :
    f (X - Y) = f X - f Y := by
  obtain ⟨N, h⟩ := hf
  rw [← h, ← h, ← h]; exact QChannel_sub N X Y

theorem isChannel_trace {f : Matrix a a ℂ → Matrix b b ℂ} (hf : IsChannel f) (X : Matrix a a ℂ) :
    (f X).trace = X.trace := by
  obtain ⟨N, h⟩ := hf
  rw [← h]; exact QChannel_trace N X

theorem isChannel_psd {f : Matrix a a ℂ → Matrix b b ℂ} (hf : IsChannel f) {X : Matrix a a ℂ}
    (hX : X.PosSemidef) : (f X).PosSemidef := by
  obtain ⟨N, h⟩ := hf
  rw [← h]; exact QChannel_posSemidef N hX

theorem isChannel_state {f : Matrix a a ℂ → Matrix b b ℂ} (hf : IsChannel f) {X : Matrix a a ℂ}
    (hX : IsState X) : IsState (f X) :=
  ⟨isChannel_psd hf hX.1, by rw [isChannel_trace hf]; exact hX.2⟩

/-- Trace-norm contractivity of channels on Hermitian operators. -/
theorem isChannel_tn_le {f : Matrix a a ℂ → Matrix b b ℂ} (hf : IsChannel f) {H : Matrix a a ℂ}
    (hH : H.IsHermitian) : WildeQIT.traceNorm (f H) ≤ WildeQIT.traceNorm H := by
  have e : H⁺ - H⁻ = H := CFC.posPart_sub_negPart H hH
  have hp : (H⁺).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.posPart_nonneg H)
  have hm : (H⁻).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.negPart_nonneg H)
  have hfH : f H = f H⁺ - f H⁻ := by
    conv_lhs => rw [← e]
    exact isChannel_sub hf _ _
  rw [tn_herm hH, hfH]
  refine (tn_sub_le _ _).trans (le_of_eq ?_)
  rw [tn_psd (isChannel_psd hf hp), tn_psd (isChannel_psd hf hm), isChannel_trace hf,
    isChannel_trace hf]

theorem trDist_chan_le {f : Matrix a a ℂ → Matrix b b ℂ} (hf : IsChannel f) {X Y : Matrix a a ℂ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) : trDist (f X) (f Y) ≤ trDist X Y := by
  unfold trDist
  rw [← isChannel_sub hf]
  exact isChannel_tn_le hf (hX.sub hY)

theorem trDist_chan_le' {f : Matrix a a ℂ → Matrix b b ℂ} (hf : IsChannel f) {X Y : Matrix a a ℂ}
    (hX : IsState X) (hY : IsState Y) : trDist (f X) (f Y) ≤ trDist X Y :=
  trDist_chan_le hf hX.1.isHermitian hY.1.isHermitian

theorem trDist_triangle (X Y Z : Matrix a a ℂ) : trDist X Z ≤ trDist X Y + trDist Y Z := by
  unfold trDist
  have : X - Z = (X - Y) + (Y - Z) := by abel
  rw [this]; exact tn_add_le _ _

theorem trDist_comm (X Y : Matrix a a ℂ) : trDist X Y = trDist Y X := by
  unfold trDist
  rw [← tn_neg, neg_sub]

theorem trDist_nonneg (X Y : Matrix a a ℂ) : 0 ≤ trDist X Y := tn_nonneg _

theorem trDist_self (X : Matrix a a ℂ) : trDist X X = 0 := by
  unfold trDist; rw [sub_self, tn_psd Matrix.PosSemidef.zero]; simp

theorem trDist_states_le_two {X Y : Matrix a a ℂ} (hX : IsState X) (hY : IsState Y) :
    trDist X Y ≤ 2 := by
  unfold trDist
  refine (tn_sub_le _ _).trans (le_of_eq ?_)
  rw [tn_psd hX.1, tn_psd hY.1, hX.2, hY.2]; norm_num

end Chan


/-! ## Channel constructions -/

section Cons

variable {a b c : Type} [Fintype a] [Fintype b] [Fintype c]
  [DecidableEq a] [DecidableEq b] [DecidableEq c]

def compQ (N₁ : WildeQIT.QChannel b c) (N₂ : WildeQIT.QChannel a b) :
    WildeQIT.QChannel a c where
  ι := N₁.ι × N₂.ι
  K := fun p => N₁.K p.1 * N₂.K p.2
  complete := by
    show ∑ p : N₁.ι × N₂.ι, (N₁.K p.1 * N₂.K p.2)ᴴ * (N₁.K p.1 * N₂.K p.2) = 1
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have h : ∀ j, ∑ i, (N₁.K i * N₂.K j)ᴴ * (N₁.K i * N₂.K j) = (N₂.K j)ᴴ * N₂.K j := by
      intro j
      have : ∀ i, (N₁.K i * N₂.K j)ᴴ * (N₁.K i * N₂.K j)
          = (N₂.K j)ᴴ * ((N₁.K i)ᴴ * N₁.K i) * N₂.K j := by
        intro i
        simp only [conjTranspose_mul, Matrix.mul_assoc]
      simp only [this]
      rw [← Matrix.sum_mul, ← Matrix.mul_sum, N₁.complete, Matrix.mul_one]
    simp only [h]
    exact N₂.complete

theorem compQ_apply (N₁ : WildeQIT.QChannel b c) (N₂ : WildeQIT.QChannel a b) (X : Matrix a a ℂ) :
    (compQ N₁ N₂).apply X = N₁.apply (N₂.apply X) := by
  show ∑ p : N₁.ι × N₂.ι, (N₁.K p.1 * N₂.K p.2) * X * (N₁.K p.1 * N₂.K p.2)ᴴ = _
  simp only [WildeQIT.QChannel.apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [conjTranspose_mul, Matrix.mul_assoc]

theorem isChannel_comp {f : Matrix b b ℂ → Matrix c c ℂ} {g : Matrix a a ℂ → Matrix b b ℂ}
    (hf : IsChannel f) (hg : IsChannel g) : IsChannel (f ∘ g) := by
  obtain ⟨N₁, h₁⟩ := hf
  obtain ⟨N₂, h₂⟩ := hg
  exact ⟨compQ N₁ N₂, fun X => by simp [compQ_apply, h₁, h₂]⟩

def idQ : WildeQIT.QChannel a a where
  ι := Unit
  K := fun _ => 1
  complete := by simp

theorem isChannel_id : IsChannel (id : Matrix a a ℂ → Matrix a a ℂ) :=
  ⟨idQ, fun X => by
    show ∑ _u : Unit, (1 : Matrix a a ℂ) * X * (1 : Matrix a a ℂ)ᴴ = X
    simp⟩

theorem isChannel_compAll : ∀ (l : List (Matrix a a ℂ → Matrix a a ℂ)),
    (∀ f ∈ l, IsChannel f) → IsChannel (compAll l)
  | [], _ => isChannel_id
  | f :: fs, h => by
    show IsChannel (compAll fs ∘ f)
    exact isChannel_comp (isChannel_compAll fs fun g hg => h g (List.mem_cons_of_mem _ hg))
      (h f (List.mem_cons_self))

/-- Sum over outcome lists of `(A_{m-1} ⋯ A_0)† (A_{m-1} ⋯ A_0)` (reverse product). -/
theorem sum_rev_prod : ∀ (m : ℕ) (β : Fin m → Type) [∀ i, Fintype (β i)]
    (A : (i : Fin m) → β i → Matrix a a ℂ), (∀ i, ∑ x, (A i x)ᴴ * A i x = 1) →
    ∑ t : ((i : Fin m) → β i),
      ((List.ofFn (fun i => A i (t i))).reverse.prod)ᴴ * (List.ofFn (fun i => A i (t i))).reverse.prod = 1
  | 0, β, _, A, _ => by simp
  | m + 1, β, _, A, hA => by
    rw [← (Fin.consEquiv β).sum_comp]
    simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
      List.reverse_cons, List.prod_append, List.prod_cons, List.prod_nil, Matrix.mul_one,
      Fintype.sum_prod_type]
    have ih := sum_rev_prod m (fun i => β i.succ) (fun i => A i.succ) (fun i => hA i.succ)
    have : ∀ x : β 0, ∑ y : ((i : Fin m) → β i.succ),
        ((List.ofFn fun i => A i.succ (y i)).reverse.prod * A 0 x)ᴴ *
          ((List.ofFn fun i => A i.succ (y i)).reverse.prod * A 0 x) = (A 0 x)ᴴ * A 0 x := by
      intro x
      have e : ∀ y : ((i : Fin m) → β i.succ),
          ((List.ofFn fun i => A i.succ (y i)).reverse.prod * A 0 x)ᴴ *
            ((List.ofFn fun i => A i.succ (y i)).reverse.prod * A 0 x)
          = (A 0 x)ᴴ * (((List.ofFn fun i => A i.succ (y i)).reverse.prod)ᴴ *
              (List.ofFn fun i => A i.succ (y i)).reverse.prod) * A 0 x := by
        intro y; simp only [conjTranspose_mul, Matrix.mul_assoc]
      simp only [e]
      rw [← Matrix.sum_mul, ← Matrix.mul_sum, ih, Matrix.mul_one]
    simp only [this]
    exact hA 0

/-- Sum over outcome lists of `(A_0 ⋯ A_{m-1})† (A_0 ⋯ A_{m-1})` (forward product). -/
theorem sum_fwd_prod : ∀ (m : ℕ) (β : Fin m → Type) [∀ i, Fintype (β i)]
    (A : (i : Fin m) → β i → Matrix a a ℂ), (∀ i, ∑ x, (A i x)ᴴ * A i x = 1) →
    ∑ t : ((i : Fin m) → β i),
      ((List.ofFn (fun i => A i (t i))).prod)ᴴ * (List.ofFn (fun i => A i (t i))).prod = 1
  | 0, β, _, A, _ => by simp
  | m + 1, β, _, A, hA => by
    rw [← (Fin.consEquiv β).sum_comp]
    simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
      List.prod_cons, Fintype.sum_prod_type]
    have ih := sum_fwd_prod m (fun i => β i.succ) (fun i => A i.succ) (fun i => hA i.succ)
    rw [Finset.sum_comm]
    have : ∀ y : ((i : Fin m) → β i.succ), ∑ x : β 0,
        (A 0 x * (List.ofFn fun i => A i.succ (y i)).prod)ᴴ *
          (A 0 x * (List.ofFn fun i => A i.succ (y i)).prod)
        = ((List.ofFn fun i => A i.succ (y i)).prod)ᴴ * (List.ofFn fun i => A i.succ (y i)).prod := by
      intro y
      have e : ∀ x : β 0, (A 0 x * (List.ofFn fun i => A i.succ (y i)).prod)ᴴ *
          (A 0 x * (List.ofFn fun i => A i.succ (y i)).prod)
          = ((List.ofFn fun i => A i.succ (y i)).prod)ᴴ * ((A 0 x)ᴴ * A 0 x) *
              (List.ofFn fun i => A i.succ (y i)).prod := by
        intro x; simp only [conjTranspose_mul, Matrix.mul_assoc]
      simp only [e]
      rw [← Matrix.sum_mul, ← Matrix.mul_sum, hA 0, Matrix.mul_one]
    simp only [this]
    exact ih

end Cons


/-! ## Circuits are channels; noise at the first location -/

section Circ

variable {W : Type} [Fintype W] [DecidableEq W] {d : ℕ} [NeZero d]

theorem projSeq_complete (K : MFCircuit W d)
    (hP : ∀ i α a, (K.proj i α a).IsHermitian ∧ K.proj i α a * K.proj i α a = K.proj i α a)
    (hS : ∀ i α, ∑ a, K.proj i α a = 1) :
    ∑ σ : K.Outcome, (K.projSeq σ)ᴴ * K.projSeq σ = 1 := by
  unfold MFCircuit.projSeq
  refine sum_rev_prod K.ℓ₁ (fun i => (α : Fin (K.mm i)) → ZMod (K.k i α))
    (fun i t => (List.ofFn (fun α => K.proj i α (t α))).prod) (fun i => ?_)
  refine sum_fwd_prod (K.mm i) (fun α => ZMod (K.k i α)) (fun α x => K.proj i α x) (fun α => ?_)
  have : ∀ x, (K.proj i α x)ᴴ * K.proj i α x = K.proj i α x := fun x => by
    rw [(hP i α x).1.eq, (hP i α x).2]
  simp only [this]; exact hS i α

/-- Kraus channel of a measurement-feedback circuit. -/
noncomputable def mfQ (Kc : MFCircuit W d) (Q : Kc.Outcome → WildeQIT.QChannel (Cfg W d) (Cfg W d))
    (hc : ∑ σ : Kc.Outcome, (Kc.projSeq σ)ᴴ * Kc.projSeq σ = 1) :
    WildeQIT.QChannel (Cfg W d) (Cfg W d) where
  ι := Σ σ : Kc.Outcome, (Q σ).ι
  K := fun p => (Q p.1).K p.2 * Kc.projSeq p.1
  complete := by
    show ∑ p : (Σ σ : Kc.Outcome, (Q σ).ι), ((Q p.1).K p.2 * Kc.projSeq p.1)ᴴ *
      ((Q p.1).K p.2 * Kc.projSeq p.1) = 1
    rw [Fintype.sum_sigma]
    have : ∀ σ, ∑ j, ((Q σ).K j * Kc.projSeq σ)ᴴ * ((Q σ).K j * Kc.projSeq σ)
        = (Kc.projSeq σ)ᴴ * Kc.projSeq σ := by
      intro σ
      have e : ∀ j, ((Q σ).K j * Kc.projSeq σ)ᴴ * ((Q σ).K j * Kc.projSeq σ)
          = (Kc.projSeq σ)ᴴ * (((Q σ).K j)ᴴ * (Q σ).K j) * Kc.projSeq σ := by
        intro j; simp only [conjTranspose_mul, Matrix.mul_assoc]
      simp only [e]; rw [← Matrix.sum_mul, ← Matrix.mul_sum, (Q σ).complete, Matrix.mul_one]
    simp only [this]; exact hc

theorem isChannel_mf (Kc : MFCircuit W d)
    (hP : ∀ i α a, (Kc.proj i α a).IsHermitian ∧ Kc.proj i α a * Kc.proj i α a = Kc.proj i α a)
    (hS : ∀ i α, ∑ a, Kc.proj i α a = 1) (hF : ∀ σ, IsChannel (Kc.feedback σ).apply) :
    IsChannel Kc.apply := by
  choose Q hQ using hF
  refine ⟨mfQ Kc Q (projSeq_complete Kc hP hS), fun X => ?_⟩
  show ∑ p : (Σ σ : Kc.Outcome, (Q σ).ι), ((Q p.1).K p.2 * Kc.projSeq p.1) * X *
    ((Q p.1).K p.2 * Kc.projSeq p.1)ᴴ = Kc.apply X
  rw [Fintype.sum_sigma]
  unfold MFCircuit.apply
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← hQ σ]
  unfold WildeQIT.QChannel.apply
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [conjTranspose_mul, Matrix.mul_assoc]

theorem isChannel_lc {ℓ : ℕ} (C : LCCircuit W d ℓ) (hg : ∀ i α, IsChannel (C.gate i α)) :
    IsChannel C.apply := by
  unfold LCCircuit.apply
  refine isChannel_compAll _ fun f hf => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
  unfold LCCircuit.layer
  refine isChannel_compAll _ fun g hg' => ?_
  obtain ⟨α, rfl⟩ := List.mem_ofFn.mp hg'
  exact hg i α

theorem isChannel_block (B : Block W d) (G : SimpleGraph W) (r : ℕ) (hB : B.IsRange G r) :
    IsChannel B.apply := by
  obtain ⟨ℓ, C, o⟩ := B
  obtain ⟨hC, hK⟩ := hB
  unfold Block.apply
  refine isChannel_comp ?_ (isChannel_lc C fun i α => (hC i α).1)
  cases o with
  | none => exact isChannel_id
  | some K =>
    exact isChannel_mf K (fun i α a => ⟨(hK.1 i α a).1, (hK.1 i α a).2.1⟩) hK.2.2.1
      (fun σ => isChannel_lc _ fun i α => (hK.2.2.2.2.2 σ i α).1)

theorem isChannel_ql (Λ : QLCircuit W d) (G : SimpleGraph W) (r : ℕ)
    (h : ∀ a, (Λ.blk a).IsRange G r) : IsChannel Λ.apply := by
  unfold QLCircuit.apply
  refine isChannel_compAll _ fun f hf => ?_
  obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hf
  exact isChannel_block _ G r (h a)

theorem compAll_ofFn_first {α : Type} (m : ℕ) (f : Fin (m + 1) → (α → α)) (M : α → α) :
    compAll (List.ofFn (fun i => f i ∘ (if (i : ℕ) = 0 then M else id))) = compAll (List.ofFn f) ∘ M := by
  rw [List.ofFn_succ, List.ofFn_succ]
  simp only [compAll, Fin.val_zero, if_true, Fin.val_succ, Nat.succ_ne_zero, if_false,
    Function.comp_id]
  rfl

theorem lc_noisy_id {ℓ : ℕ} (C : LCCircuit W d ℓ) : C.noisy (fun _ => id) = C.apply := by
  funext X
  simp [LCCircuit.noisy, LCCircuit.apply]

theorem lc_noisy_first {ℓ : ℕ} (C : LCCircuit W d ℓ) (M : SupOp (Cfg W d) (Cfg W d)) :
    C.noisy (fun i => if (i : ℕ) = 0 then M else id) = C.apply ∘ M := by
  cases ℓ with
  | zero =>
    funext X
    simp [LCCircuit.noisy, LCCircuit.apply, compAll]
  | succ m =>
    unfold LCCircuit.noisy LCCircuit.apply
    show (if ((Fin.last (m + 1) : Fin (m + 2)) : ℕ) = 0 then M else id) ∘
      compAll (List.ofFn fun i : Fin (m + 1) => C.layer i ∘
        (if ((i.castSucc : Fin (m + 2)) : ℕ) = 0 then M else id)) = compAll (List.ofFn C.layer) ∘ M
    have h1 : (if ((Fin.last (m + 1) : Fin (m + 2)) : ℕ) = 0 then M else id) = id := by
      simp
    rw [h1]
    have h2 : (fun i : Fin (m + 1) => C.layer i ∘
        (if ((i.castSucc : Fin (m + 2)) : ℕ) = 0 then M else id))
        = (fun i : Fin (m + 1) => C.layer i ∘ (if (i : ℕ) = 0 then M else id)) := by
      funext i; simp
    rw [h2, compAll_ofFn_first]
    rfl

/-- Default measurement-feedback noise: no outcome errors, noiseless feedback. -/
noncomputable def mfDflt : (o : Option (MFCircuit W d)) → Block.MFNoise o
  | none => ()
  | some _ => (fun μ => if μ = 0 then 1 else 0, fun _ => id)

theorem mfNoisy_dflt : ∀ (o : Option (MFCircuit W d)), Block.mfNoisy o (mfDflt o) = Block.mfApply o
  | none => rfl
  | some K => by
    funext ρ
    show (∑ σ : K.Outcome, ∑ μ : K.Outcome, (((if μ = 0 then (1 : ℝ) else 0 : ℝ)) : ℂ) •
      (K.feedback (σ + μ)).noisy (fun _ => id) (K.projSeq σ * ρ * (K.projSeq σ)ᴴ)) = K.apply ρ
    unfold MFCircuit.apply
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_eq_single 0]
    · simp [lc_noisy_id]
    · intro μ _ hμ; simp [hμ]
    · simp

theorem errSupp_zero (K : MFCircuit W d) : K.errSupp 0 = ∅ := by
  unfold MFCircuit.errSupp
  ext p; simp

theorem measNoise_dflt (K : MFCircuit W d) :
    IsMeasNoise (fun μ : K.Outcome => if μ = 0 then (1 : ℝ) else 0) K.errSupp 0 := by
  refine ⟨fun μ => by dsimp only; split_ifs <;> norm_num, by simp, fun A => ?_⟩
  rw [Finset.sum_eq_single 0]
  · rw [errSupp_zero]
    by_cases hA : A = ∅
    · subst hA; simp
    · have : ¬ A ⊆ ∅ := fun h => hA (Finset.subset_empty.mp h)
      rw [if_neg this]
      exact pow_nonneg le_rfl _
  · intro μ _ hμ; simp [hμ]
  · simp

theorem mfDflt_in (𝒩τ : Set (SupOp (Cfg W d) (Cfg W d))) (hid : id ∈ 𝒩τ) :
    ∀ o : Option (MFCircuit W d), Block.mfNoiseIn 𝒩τ 0 o (mfDflt o)
  | none => trivial
  | some K => ⟨fun _ => hid, measNoise_dflt K⟩

/-- The noise placing `M` before the first layer of the first block, all else noiseless. -/
noncomputable def firstNoise (Λ : QLCircuit W d) (M : SupOp (Cfg W d) (Cfg W d)) : Λ.Noise :=
  fun a => (fun i => if (a : ℕ) = 0 ∧ (i : ℕ) = 0 then M else id, mfDflt _)

theorem firstNoise_in (Λ : QLCircuit W d) (M : SupOp (Cfg W d) (Cfg W d))
    (𝒩τ : Set (SupOp (Cfg W d) (Cfg W d))) (hM : M ∈ 𝒩τ) (hid : id ∈ 𝒩τ) :
    Λ.NoiseIn 𝒩τ 0 (firstNoise Λ M) := by
  intro a
  refine ⟨fun i => ?_, mfDflt_in 𝒩τ hid _⟩
  show (if (a : ℕ) = 0 ∧ (i : ℕ) = 0 then M else id) ∈ 𝒩τ
  split_ifs
  · exact hM
  · exact hid

theorem block_noisy_first (B : Block W d) (M : SupOp (Cfg W d) (Cfg W d)) (z : Prop) [Decidable z] :
    B.noisy (fun i => if z ∧ (i : ℕ) = 0 then M else id, mfDflt B.K)
      = B.apply ∘ (if z then M else id) := by
  unfold Block.noisy Block.apply
  rw [mfNoisy_dflt]
  by_cases hz : z
  · simp only [hz, true_and, if_true]
    rw [lc_noisy_first]; rfl
  · simp only [hz, false_and, if_false]
    rw [lc_noisy_id]; rfl

theorem ql_noisy_first (Λ : QLCircuit W d) (hb : 0 < Λ.b) (M : SupOp (Cfg W d) (Cfg W d)) :
    Λ.noisy (firstNoise Λ M) = Λ.apply ∘ M := by
  obtain ⟨b, blk⟩ := Λ
  cases b with
  | zero => exact absurd hb (lt_irrefl 0)
  | succ m =>
    unfold QLCircuit.noisy QLCircuit.apply firstNoise
    simp only []
    have : (fun a : Fin (m + 1) => (blk a).noisy
        (fun i => if (a : ℕ) = 0 ∧ (i : ℕ) = 0 then M else id, mfDflt (blk a).K))
        = (fun a : Fin (m + 1) => (blk a).apply ∘ (if (a : ℕ) = 0 then M else id)) := by
      funext a; exact block_noisy_first (blk a) M ((a : ℕ) = 0)
    rw [this, compAll_ofFn_first]

/-- The identity channel is local stochastic noise of every positive strength. -/
theorem id_mem_locStoch {lam : ℝ} (hlam : 0 < lam) :
    (id : SupOp (Cfg W d) (Cfg W d)) ∈ LocStoch lam := by
  let D : KDecomp W d := { ι := Unit, pr := fun _ => 1, κ := fun _ => Unit, K := fun _ _ => 1 }
  have hchan : ∀ X, D.chan () X = X := fun X => by
    show ∑ _j : Unit, (1 : Op W d) * X * (1 : Op W d)ᴴ = X
    simp
  have hsupp : chanSupp (D.chan ()) = ∅ := by
    have hin : ChannelSuppIn (D.chan ()) ∅ := by
      refine ⟨idQ, fun X => ?_, fun _ => ⟨fun x y ⟨q, _, hq⟩ => ?_, fun x y x' y' _ hxy hxy' => ?_⟩⟩
      · rw [hchan]
        show ∑ _u : Unit, (1 : Op W d) * X * (1 : Op W d)ᴴ = X
        simp
      · show (1 : Op W d) x y = 0
        have : x ≠ y := fun h => hq (h ▸ rfl)
        exact Matrix.one_apply_ne this
      · have h1 : x = y := funext fun q => hxy q (Finset.notMem_empty q)
        have h2 : x' = y' := funext fun q => hxy' q (Finset.notMem_empty q)
        subst h1; subst h2
        show (1 : Op W d) x x = (1 : Op W d) x' x'
        simp
    unfold chanSupp
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro h
    exact Finset.notMem_empty q (h ∅ hin)
  refine ⟨D, ⟨⟨fun _ => zero_le_one, by simp [D], fun _ => by simp [D]⟩, fun X => ?_⟩, fun A => ?_⟩
  · show ∑ i : Unit, ((1 : ℝ) : ℂ) • D.chan i X = X
    simp [hchan]
  · show (∑ i : Unit, if A ⊆ chanSupp (D.chan i) then (1 : ℝ) else 0) ≤ lam ^ A.card
    simp only [Finset.univ_unique, Finset.sum_singleton]
    show (if A ⊆ chanSupp (D.chan ()) then (1 : ℝ) else 0) ≤ lam ^ A.card
    rw [hsupp]
    by_cases hA : A = ∅
    · subst hA; simp
    · have : ¬ A ⊆ ∅ := fun h => hA (Finset.subset_empty.mp h)
      rw [if_neg this]
      exact pow_nonneg hlam.le _

end Circ


/-! ## Bookkeeping for `1/poly(n)` bounds -/

theorem bnd_le {x Ci ci C c : ℝ} (hx : 1 ≤ x) (hCi : 0 ≤ Ci) (hCiC : Ci ≤ C) (hc : c ≤ ci) :
    Ci * x ^ (-ci) ≤ C * x ^ (-c) := by
  have h1 : x ^ (-ci) ≤ x ^ (-c) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have h2 : 0 ≤ x ^ (-ci) := Real.rpow_nonneg (by linarith) _
  calc Ci * x ^ (-ci) ≤ C * x ^ (-ci) := mul_le_mul_of_nonneg_right hCiC h2
    _ ≤ C * x ^ (-c) := mul_le_mul_of_nonneg_left h1 (hCi.trans hCiC)

theorem unif_absorb {α : ℕ → Type} (n : ℕ → ℕ) (S : ∀ k, Set (α k)) (f : ∀ k, α k → ℝ)
    (Bd C c : ℝ) (hC : 0 < C) (hc : 0 < c) (K : ℕ)
    (hlarge : ∀ k, K ≤ k → ∀ x ∈ S k, f k x ≤ C * ((n k : ℝ) + 1) ^ (-c))
    (hsmall : ∀ k, ∀ x ∈ S k, f k x ≤ Bd) : UnifSmall n S f := by
  set E : ℝ := ∑ k ∈ Finset.range K, |Bd| * ((n k : ℝ) + 1) ^ c with hE
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun k _ =>
    mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by positivity) _)
  refine ⟨C + E, c, by linarith, hc, fun k x hx => ?_⟩
  have hxpos : 0 < ((n k : ℝ) + 1) ^ (-c) := Real.rpow_pos_of_pos (by positivity) _
  by_cases hk : K ≤ k
  · calc f k x ≤ C * ((n k : ℝ) + 1) ^ (-c) := hlarge k hk x hx
      _ ≤ (C + E) * ((n k : ℝ) + 1) ^ (-c) := by nlinarith
  · push_neg at hk
    have hmem : k ∈ Finset.range K := Finset.mem_range.mpr hk
    have hterm : |Bd| * ((n k : ℝ) + 1) ^ c ≤ E :=
      Finset.single_le_sum (f := fun k => |Bd| * ((n k : ℝ) + 1) ^ c)
        (fun k _ => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by positivity) _)) hmem
    have hone : ((n k : ℝ) + 1) ^ c * ((n k : ℝ) + 1) ^ (-c) = 1 := by
      rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
    calc f k x ≤ Bd := hsmall k x hx
      _ ≤ |Bd| := le_abs_self _
      _ = |Bd| * ((n k : ℝ) + 1) ^ c * ((n k : ℝ) + 1) ^ (-c) := by rw [mul_assoc, hone, mul_one]
      _ ≤ E * ((n k : ℝ) + 1) ^ (-c) := mul_le_mul_of_nonneg_right hterm hxpos.le
      _ ≤ (C + E) * ((n k : ℝ) + 1) ^ (-c) := by nlinarith

/-! ## Additional facts -/

theorem isState_codeStates {W : Type} [Fintype W] [DecidableEq W] {d : ℕ} [NeZero d]
    (Cd : StabCode W d) : ∀ ρ ∈ Cd.codeStates, IsState ρ := by
  intro ρ hρ
  have hconv : Convex ℝ {ρ : Op W d | IsState ρ} := by
    intro x hx y hy a b ha hb hab
    have hx' : IsState x := hx
    have hy' : IsState y := hy
    refine ⟨?_, ?_⟩
    · rw [← Complex.coe_smul, ← Complex.coe_smul]
      exact (hx'.1.smul (Complex.zero_le_real.mpr ha)).add
        (hy'.1.smul (Complex.zero_le_real.mpr hb))
    · rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hx'.2, hy'.2]
      simp only [smul_eq_mul, mul_one, Complex.real_smul]
      rw [← Complex.ofReal_add, hab, Complex.ofReal_one]
  refine (convexHull_min ?_ hconv) hρ
  rintro _ ⟨ψ, _, hnorm, rfl⟩
  refine ⟨Matrix.posSemidef_vecMulVec_self_star ψ, ?_⟩
  simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Pi.star_apply]
  have : ∀ x, ψ x * star (ψ x) = ((Complex.normSq (ψ x) : ℝ) : ℂ) := fun x => by
    rw [Complex.star_def, Complex.mul_conj]
  simp only [this, ← Complex.ofReal_sum, hnorm, Complex.ofReal_one]

theorem ql_apply_of_not_pos {W : Type} [Fintype W] [DecidableEq W] {d : ℕ} [NeZero d]
    (Λ : QLCircuit W d) (h : ¬ 0 < Λ.b) : Λ.apply = id := by
  obtain ⟨b, blk⟩ := Λ
  have hb : b = 0 := by simp only [not_lt, nonpos_iff_eq_zero] at h; exact h
  subst hb
  funext X
  simp [QLCircuit.apply, compAll]

theorem locStoch_mono {W : Type} [Fintype W] [DecidableEq W] {d : ℕ} [NeZero d] {lam lam' : ℝ}
    (h0 : 0 ≤ lam) (hle : lam ≤ lam') {N : SupOp (Cfg W d) (Cfg W d)}
    (hN : N ∈ LocStoch lam) : N ∈ LocStoch lam' := by
  obtain ⟨D, hD, hb⟩ := hN
  exact ⟨D, hD, fun A => (hb A).trans (pow_le_pow_left₀ h0 hle _)⟩

end L2P

open L2P in
/-- **Corollary 1.** Code spaces of LDPC stabilizer codes with polynomial distance are not in the
same FTQL phase as an FTQL trivial convex set distinguishing two states. -/
theorem solution {V : ℕ → Type} [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)] {d : ℕ} [NeZero d] (hd : 2 ≤ d) {Lg : Type} [Fintype Lg] [DecidableEq Lg]
    (G : ∀ k, SimpleGraph (V k)) (Cd : ∀ k, StabCode (V k) d) (hstab : ∀ k, (Cd k).IsStabilizer)
    (vq vs : ℕ) (hldpc : ∀ k, (Cd k).IsLDPC vq vs) (c a : ℝ) (hc : 0 < c) (ha : 0 < a)
    (hdist : ∀ k, ((c * (famSize V k : ℝ) ^ a : ℝ) : EReal) ≤ (((Cd k).distance : ℕ∞) : EReal))
    (DV : ∀ k, SupOp (Cfg (V k) d) Lg) (hDV : IsDecoding DV)
    (hiso : ∀ k, IsIsometricOn (DV k) (Cd k).codeStates)
    (S : ∀ k, Set (Op (V k) d)) (hS : IsConvexStates S) (htriv : IsFTQLTrivial S)
    (D : ∀ k, SupOp (Cfg (V k) d) Lg) (hD : IsDecoding D) (ρ₁ ρ₂ : ∀ k, Op (V k) d)
    (h₁ : ∀ k, ρ₁ k ∈ S k) (h₂ : ∀ k, ρ₂ k ∈ S k)
    (hdistinct : ¬ PolySmall (famSize V) (fun k => trDist (D k (ρ₁ k)) (D k (ρ₂ k))))
    (𝒩 : ℝ → ∀ k, Set (SupOp (Cfg (V k) d) (Cfg (V k) d))) (h𝒩 : IsParametrizedClass 𝒩) :
    ¬ FTQLEquiv G (fun k => (Cd k).codeStates) S DV D 𝒩 := by
  classical
  intro hequiv
  refine FTQLPhases.lemma_4 S hS htriv D hD ρ₁ ρ₂ h₁ h₂ hdistinct ?_
  -- the code space is stable (Lemma 3)
  obtain ⟨RC, hRC, lamC, hlamC, hsC⟩ :=
    FTQLPhases.lemma_3 hd Cd hstab vq vs hldpc c a hc ha hdist DV hDV hiso
  obtain ⟨Λ₁, Λ₂, r₁, ℓ₁, r₂, ℓ₂, hQ₁, hQ₂, -, -, hm₁, hm₂, hrev, hFT₁, hFT₂⟩ := hequiv
  have hA₁ : ∀ k, IsChannel (Λ₁ k).apply := fun k => isChannel_ql _ (G k) (r₁ k) (hQ₁.2.1 k)
  have hA₂ : ∀ k, IsChannel (Λ₂ k).apply := fun k => isChannel_ql _ (G k) (r₂ k) (hQ₂.2.1 k)
  have hstS : ∀ k, ∀ ρ ∈ S k, IsState ρ := fun k => (hS k).2
  have hstV : ∀ k, ∀ ρ ∈ (Cd k).codeStates, IsState ρ := fun k => isState_codeStates (Cd k)
  have hDc : ∀ k, IsChannel (D k) := hD
  have hDVc : ∀ k, IsChannel (DV k) := hDV
  -- fault tolerance data
  obtain ⟨τs₁, ζs₁, η₁, hc₁, hft₁⟩ := hFT₁
  obtain ⟨τs₂, ζs₂, η₂, hc₂, hft₂⟩ := hFT₂
  set τ₁ : ℝ := min (τs₁ / 2) (1 / 2) with hτ₁
  set τ₂ : ℝ := min (τs₂ / 2) (1 / 2) with hτ₂
  have hτ₁p : 0 < τ₁ := lt_min (by linarith [hc₁.1]) (by norm_num)
  have hτ₂p : 0 < τ₂ := lt_min (by linarith [hc₂.1]) (by norm_num)
  obtain ⟨RS, hRS, hNoise₁⟩ := hft₁ τ₁ 0 hτ₁p
    (lt_of_le_of_lt (min_le_left _ _) (by linarith [hc₁.1])) le_rfl hc₁.2.1
  obtain ⟨RV, hRV, hNoise₂⟩ := hft₂ τ₂ 0 hτ₂p
    (lt_of_le_of_lt (min_le_left _ _) (by linarith [hc₂.1])) le_rfl hc₂.2.1
  obtain ⟨lam₁, hlam₁, hsub₁⟩ := h𝒩.2.2.1 τ₁ hτ₁p
    (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
  obtain ⟨lam₂, hlam₂, hsub₂⟩ := h𝒩.2.2.1 τ₂ hτ₂p
    (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
  have hRSc : ∀ k, IsChannel (RS k) := hRS.1
  have hRVc : ∀ k, IsChannel (RV k) := hRV.1
  have hRCc : ∀ k, IsChannel (RC k) := hRC.1
  -- uniform bounds
  obtain ⟨C1, c1, hC1, hc1, hm1⟩ := hm₁
  obtain ⟨C2, c2, hC2, hc2, hm2⟩ := hm₂
  obtain ⟨⟨C3, c3, hC3, hc3, hv1⟩, ⟨C4, c4, hC4, hc4, hv2⟩⟩ := hrev
  obtain ⟨C5, c5, hC5, hc5, hr5⟩ := hRS.2.2
  obtain ⟨C6, c6, hC6, hc6, hr6⟩ := hRV.2.2
  obtain ⟨C7, c7, hC7, hc7, hr7⟩ := hRC.2.2
  set cc : ℝ := min c1 (min c2 (min c3 (min c4 (min c5 (min c6 c7))))) with hccdef
  set CC : ℝ := C1 + C2 + C3 + C4 + C5 + C6 + C7 with hCCdef
  have hccpos : 0 < cc := by
    simp only [hccdef, lt_min_iff]; exact ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩
  have hCCpos : 0 < CC := by simp only [hCCdef]; linarith
  have hx : ∀ k, (1 : ℝ) ≤ (famSize V k : ℝ) + 1 := fun k => by
    have : (0 : ℝ) ≤ (famSize V k : ℝ) := Nat.cast_nonneg _
    linarith
  set B : ℕ → ℝ := fun k => CC * ((famSize V k : ℝ) + 1) ^ (-cc) with hBdef
  have hcc1 : cc ≤ c1 := by simp only [hccdef]; exact min_le_left _ _
  have hcc2 : cc ≤ c2 := by
    simp only [hccdef]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hcc3 : cc ≤ c3 := by
    simp only [hccdef]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcc4 : cc ≤ c4 := by
    simp only [hccdef]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))
  have hcc5 : cc ≤ c5 := by
    simp only [hccdef]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hcc6 : cc ≤ c6 := by
    simp only [hccdef]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hcc7 : cc ≤ c7 := by
    simp only [hccdef]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  have hB1 : ∀ k ω, ω ∈ (Cd k).codeStates → ∃ s ∈ S k, trDist ((Λ₁ k).apply ω) s ≤ B k := by
    intro k ω hω
    obtain ⟨s, h1, h2⟩ := hm1 k ω hω
    exact ⟨s, h1, h2.trans (bnd_le (hx k) hC1.le (by simp only [hCCdef]; linarith) hcc1)⟩
  have hB2 : ∀ k ρ, ρ ∈ S k → ∃ ω ∈ (Cd k).codeStates, trDist ((Λ₂ k).apply ρ) ω ≤ B k := by
    intro k ρ hρ
    obtain ⟨ω, h1, h2⟩ := hm2 k ρ hρ
    exact ⟨ω, h1, h2.trans (bnd_le (hx k) hC2.le (by simp only [hCCdef]; linarith) hcc2)⟩
  have hB3 : ∀ k ω, ω ∈ (Cd k).codeStates → trDist (D k ((Λ₁ k).apply ω)) (DV k ω) ≤ B k :=
    fun k ω hω => (hv1 k ω hω).trans
      (bnd_le (hx k) hC3.le (by simp only [hCCdef]; linarith) hcc3)
  have hB4 : ∀ k ρ, ρ ∈ S k → trDist (DV k ((Λ₂ k).apply ρ)) (D k ρ) ≤ B k :=
    fun k ρ hρ => (hv2 k ρ hρ).trans
      (bnd_le (hx k) hC4.le (by simp only [hCCdef]; linarith) hcc4)
  have hB5 : ∀ k s, s ∈ S k → trDist (D k (RS k s)) (D k s) ≤ B k :=
    fun k s hs => (hr5 k s hs).trans
      (bnd_le (hx k) hC5.le (by simp only [hCCdef]; linarith) hcc5)
  have hB6 : ∀ k ω, ω ∈ (Cd k).codeStates → trDist (DV k (RV k ω)) (DV k ω) ≤ B k :=
    fun k ω hω => (hr6 k ω hω).trans
      (bnd_le (hx k) hC6.le (by simp only [hCCdef]; linarith) hcc6)
  have hB7 : ∀ k ω, ω ∈ (Cd k).codeStates → trDist (DV k (RC k ω)) (DV k ω) ≤ B k :=
    fun k ω hω => (hr7 k ω hω).trans
      (bnd_le (hx k) hC7.le (by simp only [hCCdef]; linarith) hcc7)
  -- chain through `Λ₁`
  have chainX : ∀ k ω, ω ∈ (Cd k).codeStates →
      trDist (D k (RS k ((Λ₁ k).apply ω))) (DV k ω) ≤ 4 * B k := by
    intro k ω hω
    obtain ⟨s, hs, hd⟩ := hB1 k ω hω
    have hωs := hstV k ω hω
    have hss := hstS k s hs
    have hAω : IsState ((Λ₁ k).apply ω) := isChannel_state (hA₁ k) hωs
    have t1 : trDist (D k (RS k ((Λ₁ k).apply ω))) (D k (RS k s)) ≤ B k :=
      (trDist_chan_le' (isChannel_comp (hDc k) (hRSc k)) hAω hss).trans hd
    have t2 := hB5 k s hs
    have t3 : trDist (D k s) (D k ((Λ₁ k).apply ω)) ≤ B k := by
      rw [trDist_comm]; exact (trDist_chan_le' (hDc k) hAω hss).trans hd
    have t4 := hB3 k ω hω
    calc _ ≤ trDist (D k (RS k ((Λ₁ k).apply ω))) (D k (RS k s))
          + (trDist (D k (RS k s)) (D k s) + (trDist (D k s) (D k ((Λ₁ k).apply ω))
          + trDist (D k ((Λ₁ k).apply ω)) (DV k ω))) := by
          refine (trDist_triangle _ _ _).trans (add_le_add le_rfl ?_)
          refine (trDist_triangle _ _ _).trans (add_le_add le_rfl ?_)
          exact trDist_triangle _ _ _
      _ ≤ B k + (B k + (B k + B k)) := by gcongr
      _ = 4 * B k := by ring
  -- the middle map and the recovery channel
  set M : ∀ k, SupOp (Cfg (V k) d) (Cfg (V k) d) :=
    fun k => if 0 < (Λ₂ k).b then RV k else if 0 < (Λ₁ k).b then id else RC k with hMdef
  have hMc : ∀ k, IsChannel (M k) := by
    intro k
    simp only [hMdef]
    split_ifs
    · exact hRVc k
    · exact isChannel_id
    · exact hRCc k
  set R : ∀ k, SupOp (Cfg (V k) d) (Cfg (V k) d) :=
    fun k => RS k ∘ (Λ₁ k).apply ∘ M k ∘ (Λ₂ k).apply with hRdef
  have hRc : ∀ k, IsChannel (R k) := fun k =>
    isChannel_comp (hRSc k) (isChannel_comp (hA₁ k) (isChannel_comp (hMc k) (hA₂ k)))
  -- generic end of chain for a middle map with the recovery property
  have chainMid : ∀ k (Mid : SupOp (Cfg (V k) d) (Cfg (V k) d)), IsChannel Mid →
      (∀ y, IsState y → Mid y ∈ (Cd k).codeStates) →
      (∀ ω, ω ∈ (Cd k).codeStates → trDist (DV k (Mid ω)) (DV k ω) ≤ B k) →
      ∀ ρ ∈ S k, trDist (D k (RS k ((Λ₁ k).apply (Mid ((Λ₂ k).apply ρ))))) (D k ρ) ≤ 8 * B k := by
    intro k Mid hMidc hMidin hMidrec ρ hρ
    have hρs := hstS k ρ hρ
    have hAρ : IsState ((Λ₂ k).apply ρ) := isChannel_state (hA₂ k) hρs
    obtain ⟨ω₀, hω₀, hd⟩ := hB2 k ρ hρ
    have hω₀s := hstV k ω₀ hω₀
    have hω' : Mid ((Λ₂ k).apply ρ) ∈ (Cd k).codeStates := hMidin _ hAρ
    have u1 := chainX k _ hω'
    have u2 : trDist (DV k (Mid ((Λ₂ k).apply ρ))) (DV k (Mid ω₀)) ≤ B k :=
      (trDist_chan_le' (isChannel_comp (hDVc k) hMidc) hAρ hω₀s).trans hd
    have u3 := hMidrec ω₀ hω₀
    have u4 : trDist (DV k ω₀) (DV k ((Λ₂ k).apply ρ)) ≤ B k := by
      rw [trDist_comm]; exact (trDist_chan_le' (hDVc k) hAρ hω₀s).trans hd
    have u5 := hB4 k ρ hρ
    calc _ ≤ trDist (D k (RS k ((Λ₁ k).apply (Mid ((Λ₂ k).apply ρ)))))
          (DV k (Mid ((Λ₂ k).apply ρ)))
          + (trDist (DV k (Mid ((Λ₂ k).apply ρ))) (DV k (Mid ω₀))
          + (trDist (DV k (Mid ω₀)) (DV k ω₀) + (trDist (DV k ω₀) (DV k ((Λ₂ k).apply ρ))
          + trDist (DV k ((Λ₂ k).apply ρ)) (D k ρ)))) := by
          refine (trDist_triangle _ _ _).trans (add_le_add le_rfl ?_)
          refine (trDist_triangle _ _ _).trans (add_le_add le_rfl ?_)
          refine (trDist_triangle _ _ _).trans (add_le_add le_rfl ?_)
          exact trDist_triangle _ _ _
      _ ≤ 4 * B k + (B k + (B k + (B k + B k))) := by gcongr
      _ = 8 * B k := by ring
  have hBnn : ∀ k, 0 ≤ B k := fun k => by
    simp only [hBdef]; exact mul_nonneg hCCpos.le (Real.rpow_nonneg (by linarith [hx k]) _)
  refine ⟨R, ⟨hRc, fun k ρ hρ => ?_, ?_⟩, min lam₁ (min lam₂ lamC),
    lt_min hlam₁ (lt_min hlam₂ hlamC), fun N hN => ?_⟩
  · -- `R` maps every state into `S`
    exact hRS.2.1 k _ (isChannel_state (hA₁ k) (isChannel_state (hMc k)
      (isChannel_state (hA₂ k) hρ)))
  · -- `D ∘ R ≈ D` on `S`
    refine ⟨8 * CC, cc, by linarith, hccpos, fun k ρ hρ => ?_⟩
    have e8 : 8 * CC * ((famSize V k : ℝ) + 1) ^ (-cc) = 8 * B k := by simp only [hBdef]; ring
    show trDist (D k (RS k ((Λ₁ k).apply (M k ((Λ₂ k).apply ρ))))) (D k ρ) ≤ _
    rw [e8]
    by_cases hA : 0 < (Λ₂ k).b
    · have hMk : M k = RV k := by simp only [hMdef, if_pos hA]
      rw [hMk]
      exact chainMid k (RV k) (hRVc k) (fun y hy => hRV.2.1 k y hy) (hB6 k) ρ hρ
    · have hA2id := ql_apply_of_not_pos (Λ₂ k) hA
      by_cases hB : 0 < (Λ₁ k).b
      · have hMk : M k = id := by simp only [hMdef, if_neg hA, if_pos hB]
        rw [hMk, hA2id]
        simp only [id]
        -- case B: `Λ₂` is the identity
        have hρs := hstS k ρ hρ
        obtain ⟨ω₀, hω₀, hd⟩ := hB2 k ρ hρ
        rw [hA2id] at hd
        simp only [id] at hd
        have hω₀s := hstV k ω₀ hω₀
        have w1 : trDist (D k (RS k ((Λ₁ k).apply ρ))) (D k (RS k ((Λ₁ k).apply ω₀))) ≤ B k :=
          (trDist_chan_le' (isChannel_comp (hDc k) (isChannel_comp (hRSc k) (hA₁ k)))
            hρs hω₀s).trans hd
        have w2 := chainX k ω₀ hω₀
        have w3 : trDist (DV k ω₀) (DV k ρ) ≤ B k := by
          rw [trDist_comm]; exact (trDist_chan_le' (hDVc k) hρs hω₀s).trans hd
        have w4 : trDist (DV k ρ) (D k ρ) ≤ B k := by
          have := hB4 k ρ hρ; rw [hA2id] at this; exact this
        calc _ ≤ trDist (D k (RS k ((Λ₁ k).apply ρ))) (D k (RS k ((Λ₁ k).apply ω₀)))
              + (trDist (D k (RS k ((Λ₁ k).apply ω₀))) (DV k ω₀)
              + (trDist (DV k ω₀) (DV k ρ) + trDist (DV k ρ) (D k ρ))) := by
              refine (trDist_triangle _ _ _).trans (add_le_add le_rfl ?_)
              refine (trDist_triangle _ _ _).trans (add_le_add le_rfl ?_)
              exact trDist_triangle _ _ _
          _ ≤ B k + (4 * B k + (B k + B k)) := by gcongr
          _ ≤ 8 * B k := by linarith [hBnn k]
      · have hMk : M k = RC k := by simp only [hMdef, if_neg hA, if_neg hB]
        rw [hMk]
        exact chainMid k (RC k) (hRCc k) (fun y hy => hRC.2.1 k y hy) (hB7 k) ρ hρ
  · -- every noise family in `L_λ` is `R`-recoverable
    have hl0 : 0 ≤ min lam₁ (min lam₂ lamC) := (lt_min hlam₁ (lt_min hlam₂ hlamC)).le
    have hN1 : ∀ k, N k ∈ 𝒩 τ₁ k := fun k => hsub₁ k (locStoch_mono hl0 (min_le_left _ _) (hN k))
    have hN2 : ∀ k, N k ∈ 𝒩 τ₂ k := fun k => hsub₂ k (locStoch_mono hl0
      ((min_le_right _ _).trans (min_le_left _ _)) (hN k))
    have hNC : ∀ k, N k ∈ LocStoch lamC := fun k => locStoch_mono hl0
      ((min_le_right _ _).trans (min_le_right _ _)) (hN k)
    have hNc : ∀ k, IsChannel (N k) := fun k => h𝒩.1 τ₁ k _ (hN1 k)
    have hid1 : ∀ k, (id : SupOp (Cfg (V k) d) (Cfg (V k) d)) ∈ 𝒩 τ₁ k :=
      fun k => hsub₁ k (id_mem_locStoch hlam₁)
    have hid2 : ∀ k, (id : SupOp (Cfg (V k) d) (Cfg (V k) d)) ∈ 𝒩 τ₂ k :=
      fun k => hsub₂ k (id_mem_locStoch hlam₂)
    obtain ⟨Nt₁, hNt₁, ⟨C8, c8, hC8, hc8, hft1⟩, ⟨C9, c9, hC9, hc9, hrc1⟩⟩ :=
      hNoise₁ (fun k => firstNoise (Λ₁ k) (N k)) (fun k => firstNoise_in _ _ _ (hN1 k) (hid1 k))
    obtain ⟨Nt₂, hNt₂, ⟨C10, c10, hC10, hc10, hft2⟩, ⟨C11, c11, hC11, hc11, hrc2⟩⟩ :=
      hNoise₂ (fun k => firstNoise (Λ₂ k) (N k)) (fun k => firstNoise_in _ _ _ (hN2 k) (hid2 k))
    obtain ⟨C12, c12, hC12, hc12, hsc⟩ := hsC N hNC
    have hNt₁c : ∀ k, IsChannel (Nt₁ k) := fun k => h𝒩.1 _ k _ (hNt₁ k)
    have hNt₂c : ∀ k, IsChannel (Nt₂ k) := fun k => h𝒩.1 _ k _ (hNt₂ k)
    set c' : ℝ := min cc (min c8 (min c9 (min c10 (min c11 c12)))) with hc'def
    set C' : ℝ := CC + C8 + C9 + C10 + C11 + C12 with hC'def
    have hc'pos : 0 < c' := by
      simp only [hc'def, lt_min_iff]; exact ⟨hccpos, hc8, hc9, hc10, hc11, hc12⟩
    have hC'pos : 0 < C' := by simp only [hC'def]; linarith
    refine ⟨10 * C', c', by linarith, hc'pos, fun k ρ hρ => ?_⟩
    set B' : ℝ := C' * ((famSize V k : ℝ) + 1) ^ (-c') with hB'def
    have e10 : 10 * C' * ((famSize V k : ℝ) + 1) ^ (-c') = 10 * B' := by rw [hB'def]; ring
    have hBB : B k ≤ B' := bnd_le (hx k) hCCpos.le (by simp only [hC'def]; linarith)
      (by simp only [hc'def]; exact min_le_left _ _)
    have hBnn' := hBnn k
    have hb8 : ∀ ω, ω ∈ (Cd k).codeStates → trDist ((Λ₁ k).noisy (firstNoise (Λ₁ k) (N k)) ω)
        (Nt₁ k ((Λ₁ k).apply ω)) ≤ B' := fun ω hω => (hft1 k ω hω).trans
      (bnd_le (hx k) hC8.le (by simp only [hC'def]; linarith)
        (by simp only [hc'def]; exact (min_le_right _ _).trans (min_le_left _ _)))
    have hb9 : ∀ s, s ∈ S k → trDist (D k s) (D k (RS k (Nt₁ k s))) ≤ B' := fun s hs =>
      (hrc1 k s hs).trans (bnd_le (hx k) hC9.le (by simp only [hC'def]; linarith)
        (by simp only [hc'def]
            exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    have hb10 : ∀ ρ', ρ' ∈ S k → trDist ((Λ₂ k).noisy (firstNoise (Λ₂ k) (N k)) ρ')
        (Nt₂ k ((Λ₂ k).apply ρ')) ≤ B' := fun ρ' hρ' => (hft2 k ρ' hρ').trans
      (bnd_le (hx k) hC10.le (by simp only [hC'def]; linarith)
        (by simp only [hc'def]
            exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
              (min_le_left _ _)))))
    have hb11 : ∀ ω, ω ∈ (Cd k).codeStates → trDist (DV k ω) (DV k (RV k (Nt₂ k ω))) ≤ B' :=
      fun ω hω => (hrc2 k ω hω).trans (bnd_le (hx k) hC11.le (by simp only [hC'def]; linarith)
        (by simp only [hc'def]
            exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
              ((min_le_right _ _).trans (min_le_left _ _))))))
    have hb12 : ∀ ω, ω ∈ (Cd k).codeStates → trDist (DV k ω) (DV k (RC k (N k ω))) ≤ B' :=
      fun ω hω => (hsc k ω hω).trans (bnd_le (hx k) hC12.le (by simp only [hC'def]; linarith)
        (by simp only [hc'def]
            exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
              ((min_le_right _ _).trans (min_le_right _ _))))))
    have hρs := hstS k ρ hρ
    have hNρ : IsState (N k ρ) := isChannel_state (hNc k) hρs
    obtain ⟨ω₀, hω₀, hd⟩ := hB2 k ρ hρ
    have hω₀s := hstV k ω₀ hω₀
    show trDist (D k ρ) (D k (RS k ((Λ₁ k).apply (M k ((Λ₂ k).apply (N k ρ)))))) ≤ _
    rw [e10]
    by_cases hA : 0 < (Λ₂ k).b
    · -- case A: noise inserted at the first location of `Λ₂`
      have hMk : M k = RV k := by simp only [hMdef, if_pos hA]
      rw [hMk]
      have hy : (Λ₂ k).apply (N k ρ) = (Λ₂ k).noisy (firstNoise (Λ₂ k) (N k)) ρ := by
        rw [ql_noisy_first _ hA]; rfl
      have hys : IsState ((Λ₂ k).apply (N k ρ)) := isChannel_state (hA₂ k) hNρ
      have hAρ : IsState ((Λ₂ k).apply ρ) := isChannel_state (hA₂ k) hρs
      have hω' : RV k ((Λ₂ k).apply (N k ρ)) ∈ (Cd k).codeStates := hRV.2.1 k _ hys
      have hNtω : IsState (Nt₂ k ω₀) := isChannel_state (hNt₂c k) hω₀s
      have a1 : trDist (D k ρ) (DV k ((Λ₂ k).apply ρ)) ≤ B k := by
        rw [trDist_comm]; exact hB4 k ρ hρ
      have a2 : trDist (DV k ((Λ₂ k).apply ρ)) (DV k ω₀) ≤ B k :=
        (trDist_chan_le' (hDVc k) hAρ hω₀s).trans hd
      have a3 := hb11 ω₀ hω₀
      have a4a : trDist (Nt₂ k ω₀) (Nt₂ k ((Λ₂ k).apply ρ)) ≤ B k := by
        rw [trDist_comm]; exact (trDist_chan_le' (hNt₂c k) hAρ hω₀s).trans hd
      have a4b : trDist (Nt₂ k ((Λ₂ k).apply ρ)) ((Λ₂ k).apply (N k ρ)) ≤ B' := by
        rw [trDist_comm, hy]; exact hb10 ρ hρ
      have a4 : trDist (DV k (RV k (Nt₂ k ω₀))) (DV k (RV k ((Λ₂ k).apply (N k ρ)))) ≤ B k + B' :=
        (trDist_chan_le' (isChannel_comp (hDVc k) (hRVc k)) hNtω hys).trans
          ((trDist_triangle _ _ _).trans (add_le_add a4a a4b))
      have a5 : trDist (DV k (RV k ((Λ₂ k).apply (N k ρ))))
          (D k (RS k ((Λ₁ k).apply (RV k ((Λ₂ k).apply (N k ρ)))))) ≤ 4 * B k := by
        rw [trDist_comm]; exact chainX k _ hω'
      calc _ ≤ trDist (D k ρ) (DV k ((Λ₂ k).apply ρ))
            + (trDist (DV k ((Λ₂ k).apply ρ)) (DV k ω₀)
            + (trDist (DV k ω₀) (DV k (RV k (Nt₂ k ω₀)))
            + (trDist (DV k (RV k (Nt₂ k ω₀))) (DV k (RV k ((Λ₂ k).apply (N k ρ))))
            + trDist (DV k (RV k ((Λ₂ k).apply (N k ρ))))
                (D k (RS k ((Λ₁ k).apply (RV k ((Λ₂ k).apply (N k ρ))))))))) := by
            refine (trDist_triangle _ _ _).trans (add_le_add le_rfl ?_)
            refine (trDist_triangle _ _ _).trans (add_le_add le_rfl ?_)
            refine (trDist_triangle _ _ _).trans (add_le_add le_rfl ?_)
            exact trDist_triangle _ _ _
        _ ≤ B k + (B k + (B' + ((B k + B') + 4 * B k))) := by gcongr
        _ ≤ 10 * B' := by linarith
    · have hA2id := ql_apply_of_not_pos (Λ₂ k) hA
      rw [hA2id] at hd
      simp only [id] at hd
      have hv2' : trDist (D k ρ) (DV k ρ) ≤ B k := by
        rw [trDist_comm]; have := hB4 k ρ hρ; rw [hA2id] at this; exact this
      have hv2'' : trDist (DV k ρ) (DV k ω₀) ≤ B k := (trDist_chan_le' (hDVc k) hρs hω₀s).trans hd
      by_cases hB : 0 < (Λ₁ k).b
      · -- case B: `Λ₂` is the identity; noise inserted at the first location of `Λ₁`
        have hMk : M k = id := by simp only [hMdef, if_neg hA, if_pos hB]
        rw [hMk, hA2id]
        simp only [id]
        obtain ⟨s₀, hs₀, hd1⟩ := hB1 k ω₀ hω₀
        have hs₀s := hstS k s₀ hs₀
        have hNω : IsState (N k ω₀) := isChannel_state (hNc k) hω₀s
        have hy1 : (Λ₁ k).apply (N k ω₀) = (Λ₁ k).noisy (firstNoise (Λ₁ k) (N k)) ω₀ := by
          rw [ql_noisy_first _ hB]; rfl
        have hAω : IsState ((Λ₁ k).apply ω₀) := isChannel_state (hA₁ k) hω₀s
        have hy1s : IsState ((Λ₁ k).apply (N k ω₀)) := isChannel_state (hA₁ k) hNω
        have hNts : IsState (Nt₁ k ((Λ₁ k).apply ω₀)) := isChannel_state (hNt₁c k) hAω
        have b1 : trDist (DV k ω₀) (D k ((Λ₁ k).apply ω₀)) ≤ B k := by
          rw [trDist_comm]; exact hB3 k ω₀ hω₀
        have b2 : trDist (D k ((Λ₁ k).apply ω₀)) (D k s₀) ≤ B k :=
          (trDist_chan_le' (hDc k) hAω hs₀s).trans hd1
        have b3 := hb9 s₀ hs₀
        have b4 : trDist (D k (RS k (Nt₁ k s₀))) (D k (RS k (Nt₁ k ((Λ₁ k).apply ω₀)))) ≤ B k := by
          rw [trDist_comm]
          exact (trDist_chan_le' (isChannel_comp (hDc k) (isChannel_comp (hRSc k) (hNt₁c k)))
            hAω hs₀s).trans hd1
        have b5 : trDist (D k (RS k (Nt₁ k ((Λ₁ k).apply ω₀)))) (D k (RS k ((Λ₁ k).apply (N k ω₀))))
            ≤ B' := by
          refine (trDist_chan_le' (isChannel_comp (hDc k) (hRSc k)) hNts hy1s).trans ?_
          rw [trDist_comm, hy1]; exact hb8 ω₀ hω₀
        have b6 : trDist (D k (RS k ((Λ₁ k).apply (N k ω₀)))) (D k (RS k ((Λ₁ k).apply (N k ρ))))
            ≤ B k := by
          refine (trDist_chan_le' (isChannel_comp (hDc k) (isChannel_comp (hRSc k) (hA₁ k)))
            hNω hNρ).trans ?_
          rw [trDist_comm]
          exact (trDist_chan_le' (hNc k) hρs hω₀s).trans hd
        calc _ ≤ trDist (D k ρ) (DV k ρ) + (trDist (DV k ρ) (DV k ω₀)
              + (trDist (DV k ω₀) (D k ((Λ₁ k).apply ω₀))
              + (trDist (D k ((Λ₁ k).apply ω₀)) (D k s₀)
              + (trDist (D k s₀) (D k (RS k (Nt₁ k s₀)))
              + (trDist (D k (RS k (Nt₁ k s₀))) (D k (RS k (Nt₁ k ((Λ₁ k).apply ω₀))))
              + (trDist (D k (RS k (Nt₁ k ((Λ₁ k).apply ω₀))))
                  (D k (RS k ((Λ₁ k).apply (N k ω₀))))
              + trDist (D k (RS k ((Λ₁ k).apply (N k ω₀))))
                  (D k (RS k ((Λ₁ k).apply (N k ρ)))))))))) := by
              refine (trDist_triangle _ _ _).trans (add_le_add le_rfl ?_)
              refine (trDist_triangle _ _ _).trans (add_le_add le_rfl ?_)
              refine (trDist_triangle _ _ _).trans (add_le_add le_rfl ?_)
              refine (trDist_triangle _ _ _).trans (add_le_add le_rfl ?_)
              refine (trDist_triangle _ _ _).trans (add_le_add le_rfl ?_)
              refine (trDist_triangle _ _ _).trans (add_le_add le_rfl ?_)
              exact trDist_triangle _ _ _
          _ ≤ B k + (B k + (B k + (B k + (B' + (B k + (B' + B k)))))) := by gcongr
          _ ≤ 10 * B' := by linarith
      · -- case C: both circuits are the identity; the code space is stable
        have hMk : M k = RC k := by simp only [hMdef, if_neg hA, if_neg hB]
        have hA1id := ql_apply_of_not_pos (Λ₁ k) hB
        rw [hMk, hA2id]
        simp only [id]
        have hω' : RC k (N k ρ) ∈ (Cd k).codeStates := hRC.2.1 k _ hNρ
        have hNω : IsState (N k ω₀) := isChannel_state (hNc k) hω₀s
        have c3 := hb12 ω₀ hω₀
        have c4 : trDist (DV k (RC k (N k ω₀))) (DV k (RC k (N k ρ))) ≤ B k := by
          refine (trDist_chan_le' (isChannel_comp (hDVc k) (isChannel_comp (hRCc k) (hNc k)))
            hω₀s hρs).trans ?_
          rw [trDist_comm]; exact hd
        have c5 : trDist (DV k (RC k (N k ρ))) (D k (RS k ((Λ₁ k).apply (RC k (N k ρ))))) ≤ 4 * B k := by
          rw [trDist_comm]; exact chainX k _ hω'
        calc _ ≤ trDist (D k ρ) (DV k ρ) + (trDist (DV k ρ) (DV k ω₀)
              + (trDist (DV k ω₀) (DV k (RC k (N k ω₀)))
              + (trDist (DV k (RC k (N k ω₀))) (DV k (RC k (N k ρ)))
              + trDist (DV k (RC k (N k ρ))) (D k (RS k ((Λ₁ k).apply (RC k (N k ρ)))))))) := by
              refine (trDist_triangle _ _ _).trans (add_le_add le_rfl ?_)
              refine (trDist_triangle _ _ _).trans (add_le_add le_rfl ?_)
              refine (trDist_triangle _ _ _).trans (add_le_add le_rfl ?_)
              exact trDist_triangle _ _ _
          _ ≤ B k + (B k + (B' + (B k + 4 * B k))) := by gcongr
          _ ≤ 10 * B' := by linarith
