-- Prove2me | solution 1 for FTQLPhases.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:16:00.284053+00:00
-- url     : https://prove2.me/submissions/5cd0db39-c526-4eb5-8034-385d3581f4a3

import Mathlib
import Definitions.hex_10.hex_a3.Def_FTQLPhases_Basic
import Definitions.hex_cb.hex_0a.Def_FTQLPhases_Noise
import Definitions.hex_21.hex_28.Def_FTQLPhases_Circuits
import Definitions.hex_ff.hex_02.Def_FTQLPhases_Phases
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual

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

end L2P

open L2P in
/-- **Lemma 2.** A convex set that is FTQL-equivalent (by circuits whose first circuit has at least
one block) to another convex set is stable. -/
theorem solution {V : ℕ → Type} [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)] {d : ℕ} [NeZero d] {Lg : Type} [Fintype Lg] [DecidableEq Lg]
    (G : ∀ k, SimpleGraph (V k)) (S₁ S₂ : ∀ k, Set (Op (V k) d)) (hS₁ : IsConvexStates S₁)
    (hS₂ : IsConvexStates S₂) (D₁ D₂ : ∀ k, SupOp (Cfg (V k) d) Lg) (hD₁ : IsDecoding D₁)
    (hD₂ : IsDecoding D₂) (𝒩 : ℝ → ∀ k, Set (SupOp (Cfg (V k) d) (Cfg (V k) d)))
    (h𝒩 : IsParametrizedClass 𝒩)
    (hequiv : ∃ (Λ₁ Λ₂ : ∀ k, QLCircuit (V k) d) (r₁ ℓ₁ r₂ ℓ₂ : ℕ → ℕ),
      IsQLCircuit G Λ₁ r₁ ℓ₁ S₁ ∧ IsQLCircuit G Λ₂ r₂ ℓ₂ S₂ ∧
      PolylogBounded (famSize V) (fun k => (r₁ k * ℓ₁ k : ℕ)) ∧
      PolylogBounded (famSize V) (fun k => (r₂ k * ℓ₂ k : ℕ)) ∧
      MapsTo (fun k => (Λ₁ k).apply) S₁ S₂ ∧ MapsTo (fun k => (Λ₂ k).apply) S₂ S₁ ∧
      ReverseEachOther (fun k => (Λ₁ k).apply) (fun k => (Λ₂ k).apply) S₁ S₂ D₁ D₂ ∧
      IsFaultTolerant Λ₁ S₁ S₂ D₂ 𝒩 ∧ IsFaultTolerant Λ₂ S₂ S₁ D₁ 𝒩 ∧
      ∀ᶠ k in Filter.atTop, 0 < (Λ₁ k).b)
    (hnot : ¬ MapsTo (fun k => (id : SupOp (Cfg (V k) d) (Cfg (V k) d))) S₁ S₂) :
    IsStable S₁ D₁ := by
  obtain ⟨Λ₁, Λ₂, r₁, ℓ₁, r₂, ℓ₂, hQ₁, hQ₂, -, -, hm₁, hm₂, hrev, hFT₁, hFT₂, hb⟩ := hequiv
  have hA₁ : ∀ k, IsChannel (Λ₁ k).apply := fun k => isChannel_ql _ (G k) (r₁ k) (hQ₁.2.1 k)
  have hA₂ : ∀ k, IsChannel (Λ₂ k).apply := fun k => isChannel_ql _ (G k) (r₂ k) (hQ₂.2.1 k)
  have hst₁ : ∀ k, ∀ ρ ∈ S₁ k, IsState ρ := fun k => (hS₁ k).2
  have hst₂ : ∀ k, ∀ ρ ∈ S₂ k, IsState ρ := fun k => (hS₂ k).2
  -- the recovery channel of `Σ₁` supplied by the fault tolerance of `Λ₂`
  obtain ⟨τs₂, ζs₂, η₂, hc₂, hft₂⟩ := hFT₂
  obtain ⟨R₁, hR₁, -⟩ :=
    hft₂ (τs₂ / 2) 0 (by linarith [hc₂.1]) (by linarith [hc₂.1]) le_rfl hc₂.2.1
  -- the recovery channel of `Σ₂` and the residual noise supplied by the fault tolerance of `Λ₁`
  obtain ⟨τs₁, ζs₁, η₁, hc₁, hft₁⟩ := hFT₁
  set τ : ℝ := min (τs₁ / 2) (1 / 2) with hτ
  have hτpos : 0 < τ := lt_min (by linarith [hc₁.1]) (by norm_num)
  have hτlt : τ < τs₁ := lt_of_le_of_lt (min_le_left _ _) (by linarith [hc₁.1])
  have hτ1 : τ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨R₂, hR₂, hNoise⟩ := hft₁ τ 0 hτpos hτlt le_rfl hc₁.2.1
  obtain ⟨lam, hlam, hlamsub⟩ := h𝒩.2.2.1 τ hτpos hτ1
  -- uniform bounds
  obtain ⟨C1, c1, hC1, hc1, hm1⟩ := hm₁
  obtain ⟨C2, c2, hC2, hc2, hm2⟩ := hm₂
  obtain ⟨⟨C3, c3, hC3, hc3, hv1⟩, ⟨C4, c4, hC4, hc4, hv2⟩⟩ := hrev
  obtain ⟨C5, c5, hC5, hc5, hr1⟩ := hR₁.2.2
  obtain ⟨C6, c6, hC6, hc6, hr2⟩ := hR₂.2.2
  set c : ℝ := min c1 (min c2 (min c3 (min c4 (min c5 c6)))) with hcdef
  set C : ℝ := C1 + C2 + C3 + C4 + C5 + C6 with hCdef
  have hcpos : 0 < c := by
    simp only [hcdef, lt_min_iff]; exact ⟨hc1, hc2, hc3, hc4, hc5, hc6⟩
  have hCpos : 0 < C := by simp only [hCdef]; linarith
  have hx : ∀ k, (1 : ℝ) ≤ (famSize V k : ℝ) + 1 := fun k => by
    have : (0 : ℝ) ≤ (famSize V k : ℝ) := Nat.cast_nonneg _
    linarith
  set B : ℕ → ℝ := fun k => C * ((famSize V k : ℝ) + 1) ^ (-c) with hBdef
  have hB1 : ∀ k ρ, ρ ∈ S₁ k → ∃ ρ₂ ∈ S₂ k, trDist ((Λ₁ k).apply ρ) ρ₂ ≤ B k := by
    intro k ρ hρ
    obtain ⟨ρ₂, h1, h2⟩ := hm1 k ρ hρ
    exact ⟨ρ₂, h1, h2.trans (bnd_le (hx k) hC1.le (by simp only [hCdef]; linarith)
      (by simp only [hcdef]; exact min_le_left _ _))⟩
  have hB2 : ∀ k ρ, ρ ∈ S₂ k → ∃ ρ₁ ∈ S₁ k, trDist ((Λ₂ k).apply ρ) ρ₁ ≤ B k := by
    intro k ρ hρ
    obtain ⟨ρ₁, h1, h2⟩ := hm2 k ρ hρ
    exact ⟨ρ₁, h1, h2.trans (bnd_le (hx k) hC2.le (by simp only [hCdef]; linarith)
      (by simp only [hcdef]; exact (min_le_right _ _).trans (min_le_left _ _)))⟩
  have hB3 : ∀ k ρ, ρ ∈ S₁ k → trDist (D₂ k ((Λ₁ k).apply ρ)) (D₁ k ρ) ≤ B k := by
    intro k ρ hρ
    exact (hv1 k ρ hρ).trans (bnd_le (hx k) hC3.le (by simp only [hCdef]; linarith)
      (by simp only [hcdef]; exact (min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _))))
  have hB4 : ∀ k ρ, ρ ∈ S₂ k → trDist (D₁ k ((Λ₂ k).apply ρ)) (D₂ k ρ) ≤ B k := by
    intro k ρ hρ
    exact (hv2 k ρ hρ).trans (bnd_le (hx k) hC4.le (by simp only [hCdef]; linarith)
      (by simp only [hcdef]; exact (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))))
  have hB5 : ∀ k ρ, ρ ∈ S₁ k → trDist (D₁ k (R₁ k ρ)) (D₁ k ρ) ≤ B k := by
    intro k ρ hρ
    exact (hr1 k ρ hρ).trans (bnd_le (hx k) hC5.le (by simp only [hCdef]; linarith)
      (by simp only [hcdef]; exact (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
  have hB6 : ∀ k ρ, ρ ∈ S₂ k → trDist (D₂ k (R₂ k ρ)) (D₂ k ρ) ≤ B k := by
    intro k ρ hρ
    exact (hr2 k ρ hρ).trans (bnd_le (hx k) hC6.le (by simp only [hCdef]; linarith)
      (by simp only [hcdef]; exact (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))))
  -- channels
  have hR₁c : ∀ k, IsChannel (R₁ k) := hR₁.1
  have hR₂c : ∀ k, IsChannel (R₂ k) := hR₂.1
  have hD₁c : ∀ k, IsChannel (D₁ k) := hD₁
  have hD₂c : ∀ k, IsChannel (D₂ k) := hD₂
  -- the chain through `Λ₂`
  have chain1 : ∀ k y, IsState y →
      trDist (D₁ k (R₁ k ((Λ₂ k).apply (R₂ k y)))) (D₂ k (R₂ k y)) ≤ 4 * B k := by
    intro k y hy
    have hω : R₂ k y ∈ S₂ k := hR₂.2.1 k y hy
    have hωs : IsState (R₂ k y) := hst₂ k _ hω
    obtain ⟨σ', hσ', hd⟩ := hB2 k _ hω
    have hσs : IsState σ' := hst₁ k _ hσ'
    have hAω : IsState ((Λ₂ k).apply (R₂ k y)) := isChannel_state (hA₂ k) hωs
    have t1 : trDist (D₁ k (R₁ k ((Λ₂ k).apply (R₂ k y)))) (D₁ k (R₁ k σ')) ≤ B k :=
      (trDist_chan_le' (isChannel_comp (hD₁c k) (hR₁c k)) hAω hσs).trans hd
    have t2 := hB5 k σ' hσ'
    have t3 : trDist (D₁ k σ') (D₁ k ((Λ₂ k).apply (R₂ k y))) ≤ B k := by
      rw [trDist_comm]; exact (trDist_chan_le' (hD₁c k) hAω hσs).trans hd
    have t4 := hB4 k _ hω
    calc _ ≤ trDist (D₁ k (R₁ k ((Λ₂ k).apply (R₂ k y)))) (D₁ k (R₁ k σ'))
          + trDist (D₁ k (R₁ k σ')) (D₂ k (R₂ k y)) := trDist_triangle _ _ _
      _ ≤ B k + (trDist (D₁ k (R₁ k σ')) (D₁ k σ') + trDist (D₁ k σ') (D₂ k (R₂ k y))) :=
          add_le_add t1 (trDist_triangle _ _ _)
      _ ≤ B k + (B k + (trDist (D₁ k σ') (D₁ k ((Λ₂ k).apply (R₂ k y)))
          + trDist (D₁ k ((Λ₂ k).apply (R₂ k y))) (D₂ k (R₂ k y)))) :=
          add_le_add le_rfl (add_le_add t2 (trDist_triangle _ _ _))
      _ ≤ B k + (B k + (B k + B k)) := add_le_add le_rfl (add_le_add le_rfl (add_le_add t3 t4))
      _ = 4 * B k := by ring
  -- the recovery channel
  set R : ∀ k, SupOp (Cfg (V k) d) (Cfg (V k) d) :=
    fun k => R₁ k ∘ (Λ₂ k).apply ∘ R₂ k ∘ (Λ₁ k).apply with hRdef
  have hRc : ∀ k, IsChannel (R k) := fun k =>
    isChannel_comp (hR₁c k) (isChannel_comp (hA₂ k) (isChannel_comp (hR₂c k) (hA₁ k)))
  refine ⟨R, ⟨hRc, fun k ρ hρ => ?_, ?_⟩, lam, hlam, fun N hN => ?_⟩
  · -- `R` maps every state into `Σ₁`
    exact hR₁.2.1 k _ (isChannel_state (hA₂ k) (isChannel_state (hR₂c k)
      (isChannel_state (hA₁ k) hρ)))
  · -- `D₁ ∘ R ≈ D₁` on `Σ₁`
    refine ⟨8 * C, c, by linarith, hcpos, fun k ρ hρ => ?_⟩
    have hρs := hst₁ k ρ hρ
    have hys : IsState ((Λ₁ k).apply ρ) := isChannel_state (hA₁ k) hρs
    obtain ⟨x', hx', hd⟩ := hB1 k ρ hρ
    have hxs := hst₂ k x' hx'
    have c1' := chain1 k _ hys
    have u1 : trDist (D₂ k (R₂ k ((Λ₁ k).apply ρ))) (D₂ k (R₂ k x')) ≤ B k :=
      (trDist_chan_le' (isChannel_comp (hD₂c k) (hR₂c k)) hys hxs).trans hd
    have u2 := hB6 k x' hx'
    have u3 : trDist (D₂ k x') (D₂ k ((Λ₁ k).apply ρ)) ≤ B k := by
      rw [trDist_comm]; exact (trDist_chan_le' (hD₂c k) hys hxs).trans hd
    have u4 := hB3 k ρ hρ
    show trDist (D₁ k (R₁ k ((Λ₂ k).apply (R₂ k ((Λ₁ k).apply ρ))))) (D₁ k ρ) ≤ _
    have e : 8 * C * ((famSize V k : ℝ) + 1) ^ (-c) = 8 * B k := by simp only [hBdef]; ring
    rw [e]
    calc _ ≤ trDist (D₁ k (R₁ k ((Λ₂ k).apply (R₂ k ((Λ₁ k).apply ρ)))))
          (D₂ k (R₂ k ((Λ₁ k).apply ρ))) + trDist (D₂ k (R₂ k ((Λ₁ k).apply ρ))) (D₁ k ρ) :=
          trDist_triangle _ _ _
      _ ≤ 4 * B k + (trDist (D₂ k (R₂ k ((Λ₁ k).apply ρ))) (D₂ k (R₂ k x'))
          + trDist (D₂ k (R₂ k x')) (D₁ k ρ)) := add_le_add c1' (trDist_triangle _ _ _)
      _ ≤ 4 * B k + (B k + (trDist (D₂ k (R₂ k x')) (D₂ k x') + trDist (D₂ k x') (D₁ k ρ))) :=
          add_le_add le_rfl (add_le_add u1 (trDist_triangle _ _ _))
      _ ≤ 4 * B k + (B k + (B k + (trDist (D₂ k x') (D₂ k ((Λ₁ k).apply ρ))
          + trDist (D₂ k ((Λ₁ k).apply ρ)) (D₁ k ρ)))) :=
          add_le_add le_rfl (add_le_add le_rfl (add_le_add u2 (trDist_triangle _ _ _)))
      _ ≤ 4 * B k + (B k + (B k + (B k + B k))) :=
          add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl (add_le_add u3 u4)))
      _ ≤ 8 * B k := by linarith
  · -- every noise family in `L_λ` is `R`-recoverable
    have hN𝒩 : ∀ k, N k ∈ 𝒩 τ k := fun k => hlamsub k (hN k)
    have hNc : ∀ k, IsChannel (N k) := fun k => h𝒩.1 τ k _ (hN𝒩 k)
    have hid : ∀ k, (id : SupOp (Cfg (V k) d) (Cfg (V k) d)) ∈ 𝒩 τ k :=
      fun k => hlamsub k (id_mem_locStoch hlam)
    obtain ⟨Nt, hNt, ⟨C7, c7, hC7, hc7, hft⟩, ⟨C8, c8, hC8, hc8, hrc⟩⟩ :=
      hNoise (fun k => firstNoise (Λ₁ k) (N k)) (fun k => firstNoise_in _ _ _ (hN𝒩 k) (hid k))
    have hNtc : ∀ k, IsChannel (Nt k) := fun k => h𝒩.1 _ k _ (hNt k)
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hb
    set c' : ℝ := min c (min c7 c8) with hc'def
    set C' : ℝ := C + C7 + C8 with hC'def
    have hc'pos : 0 < c' := by simp only [hc'def, lt_min_iff]; exact ⟨hcpos, hc7, hc8⟩
    refine unif_absorb (famSize V) S₁ _ 2 (9 * C') c' (by simp only [hC'def]; linarith)
      hc'pos K (fun k hk ρ hρ => ?_) (fun k ρ hρ => ?_)
    · have hbk := hK k hk
      have hρs := hst₁ k ρ hρ
      have hNρ : IsState (N k ρ) := isChannel_state (hNc k) hρs
      have hy : (Λ₁ k).apply (N k ρ) = (Λ₁ k).noisy (firstNoise (Λ₁ k) (N k)) ρ := by
        rw [ql_noisy_first _ hbk]; rfl
      have hys : IsState ((Λ₁ k).apply (N k ρ)) := isChannel_state (hA₁ k) hNρ
      have hAρ : IsState ((Λ₁ k).apply ρ) := isChannel_state (hA₁ k) hρs
      obtain ⟨x', hx', hd⟩ := hB1 k ρ hρ
      have hxs := hst₂ k x' hx'
      -- bounds with the common exponent
      have hBB : B k ≤ C' * ((famSize V k : ℝ) + 1) ^ (-c') :=
        bnd_le (hx k) hCpos.le (by simp only [hC'def]; linarith)
          (by simp only [hc'def]; exact min_le_left _ _)
      have hF : trDist ((Λ₁ k).apply (N k ρ)) (Nt k ((Λ₁ k).apply ρ))
          ≤ C' * ((famSize V k : ℝ) + 1) ^ (-c') := by
        rw [hy]
        exact (hft k ρ hρ).trans (bnd_le (hx k) hC7.le (by simp only [hC'def]; linarith)
          (by simp only [hc'def]; exact (min_le_right _ _).trans (min_le_left _ _)))
      have hRc' : trDist (D₂ k x') (D₂ k (R₂ k (Nt k x')))
          ≤ C' * ((famSize V k : ℝ) + 1) ^ (-c') :=
        (hrc k x' hx').trans (bnd_le (hx k) hC8.le (by simp only [hC'def]; linarith)
          (by simp only [hc'def]; exact (min_le_right _ _).trans (min_le_right _ _)))
      set B' : ℝ := C' * ((famSize V k : ℝ) + 1) ^ (-c') with hB'def
      have c1' := chain1 k _ hys
      have v1 : trDist (D₁ k ρ) (D₂ k ((Λ₁ k).apply ρ)) ≤ B k := by
        rw [trDist_comm]; exact hB3 k ρ hρ
      have v2 : trDist (D₂ k ((Λ₁ k).apply ρ)) (D₂ k x') ≤ B k :=
        (trDist_chan_le' (hD₂c k) hAρ hxs).trans hd
      have hNtx : IsState (Nt k x') := isChannel_state (hNtc k) hxs
      have v4a : trDist (Nt k x') (Nt k ((Λ₁ k).apply ρ)) ≤ B k := by
        rw [trDist_comm]; exact (trDist_chan_le' (hNtc k) hAρ hxs).trans hd
      have v4b : trDist (Nt k ((Λ₁ k).apply ρ)) ((Λ₁ k).apply (N k ρ)) ≤ B' := by
        rw [trDist_comm]; exact hF
      have v4 : trDist (D₂ k (R₂ k (Nt k x'))) (D₂ k (R₂ k ((Λ₁ k).apply (N k ρ)))) ≤ B k + B' :=
        (trDist_chan_le' (isChannel_comp (hD₂c k) (hR₂c k)) hNtx hys).trans
          ((trDist_triangle _ _ _).trans (add_le_add v4a v4b))
      have e9 : 9 * C' * ((famSize V k : ℝ) + 1) ^ (-c') = 9 * B' := by rw [hB'def]; ring
      show trDist (D₁ k ρ) (D₁ k (R₁ k ((Λ₂ k).apply (R₂ k ((Λ₁ k).apply (N k ρ)))))) ≤
        9 * C' * ((famSize V k : ℝ) + 1) ^ (-c')
      rw [e9]
      calc _ ≤ trDist (D₁ k ρ) (D₂ k (R₂ k ((Λ₁ k).apply (N k ρ))))
          + trDist (D₂ k (R₂ k ((Λ₁ k).apply (N k ρ))))
            (D₁ k (R₁ k ((Λ₂ k).apply (R₂ k ((Λ₁ k).apply (N k ρ)))))) := trDist_triangle _ _ _
        _ ≤ (trDist (D₁ k ρ) (D₂ k ((Λ₁ k).apply ρ))
            + (trDist (D₂ k ((Λ₁ k).apply ρ)) (D₂ k x')
            + (trDist (D₂ k x') (D₂ k (R₂ k (Nt k x')))
            + trDist (D₂ k (R₂ k (Nt k x'))) (D₂ k (R₂ k ((Λ₁ k).apply (N k ρ)))))))
            + 4 * B k := by
          refine add_le_add ?_ (by rw [trDist_comm]; exact c1')
          refine (trDist_triangle _ _ _).trans (add_le_add le_rfl ?_)
          refine (trDist_triangle _ _ _).trans (add_le_add le_rfl ?_)
          exact trDist_triangle _ _ _
        _ ≤ (B k + (B k + (B' + (B k + B')))) + 4 * B k := by
          gcongr
        _ ≤ 9 * B' := by nlinarith
    · have hρs := hst₁ k ρ hρ
      exact trDist_states_le_two (isChannel_state (hD₁c k) hρs)
        (isChannel_state (hD₁c k) (isChannel_state (hRc k) (isChannel_state (hNc k) hρs)))
