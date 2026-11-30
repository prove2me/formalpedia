-- Prove2me | solution 1 for QStateSearch.QS4.sup_regular
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:54:40.401655+00:00
-- url     : https://prove2.me/submissions/743067a0-d69f-4d8b-a7ad-e965d9bf3117

import Mathlib
import Definitions.hex_96.hex_91.Def_OptimalSpectrum_Entangled_uniformSphere
import Definitions.hex_17.hex_21.Def_QStateSearch_Verifier
import Definitions.hex_65.hex_55.Def_QStateSearch_numQueries
import Definitions.hex_df.hex_36.Def_QStateSearch_proverBits
import Definitions.hex_f1.hex_4f.Def_QStateSearch_AccW
import Definitions.hex_74.hex_b7.Def_QStateSearch_val
import Definitions.hex_93.hex_d1.Def_QStateSearch_refl
import Definitions.hex_9a.hex_47.Def_QStateSearch_fid
import Definitions.hex_54.hex_60.Def_QStateSearch_overlap
import Definitions.hex_44.hex_8f.Def_QStateSearch_bitsBefore
import Definitions.hex_83.hex_65.Def_QStateSearch_consistent
import Definitions.hex_2b.hex_8c.Def_QStateSearch_prefixBranch
import Definitions.hex_74.hex_3a.Def_QStateSearch_prefixTranscripts
import Definitions.hex_8b.hex_fd.Def_QStateSearch_IsMeasurableProverFamily
import Definitions.hex_3b.hex_a1.Def_QStateSearch_hyb

-- ===== from Solutions/QS4_CoreProof.lean =====

/-!
# Core model lemmas for the QStateSearch protocol model (shared by all QS4 pieces).

Proved version of QS4_Core (same statements).
Everything here is in namespace `QStateSearch.QS4`.
-/

open Matrix MeasureTheory

namespace QStateSearch.QS4

variable {D : ℕ} {W : Type} [Fintype W] [DecidableEq W]

/-- Kraus completeness of every verifier message of a step list. -/
def KrausOK (l : List (Step D W)) : Prop :=
  ∀ (m : ℕ) (K : Fin m → Matrix (Reg D W) (Reg D W) ℂ), Step.vmsg m K ∈ l → ∑ a, (K a)ᴴ * K a = 1

theorem krausOK_verifier (V : Verifier D W) : KrausOK V.steps := V.kraus_complete

/-- Number of query steps of a step list. -/
def nq (l : List (Step D W)) : ℕ :=
  l.countP fun s => match s with
    | .query => true
    | _ => false

theorem numQueries_eq_nq (V : Verifier D W) : numQueries V = nq V.steps := rfl

end QStateSearch.QS4


open Matrix MeasureTheory

namespace QStateSearch.QS4

variable {D : ℕ} {W : Type} [Fintype W] [DecidableEq W]

theorem krausOK_tail {s : Step D W} {l : List (Step D W)} (h : KrausOK (s :: l)) : KrausOK l :=
  fun m K hm => h m K (List.mem_cons_of_mem _ hm)

theorem mem_transcripts_prefix' {l : List (Step D W)} {h g : List ℕ} :
    g ∈ transcripts l h → h <+: g := by
  induction l generalizing h with
  | nil => intro hg; simp [transcripts] at hg; subst hg; exact List.prefix_refl _
  | cons st rest ih =>
    cases st with
    | unitary U => intro hg; exact ih hg
    | query => intro hg; exact ih hg
    | vmsg m K =>
      intro hg
      simp only [transcripts, Finset.mem_biUnion, Finset.mem_univ, true_and] at hg
      obtain ⟨a, ha⟩ := hg
      exact (List.prefix_append h [a.val]).trans (ih ha)
    | pmsg b U =>
      intro hg
      simp only [transcripts, Finset.mem_biUnion, Finset.mem_univ, true_and] at hg
      obtain ⟨a, ha⟩ := hg
      exact (List.prefix_append h [a.val]).trans (ih ha)

theorem prefix_append_single_inj {h g : List ℕ} {x y : ℕ} (hx : h ++ [x] <+: g)
    (hy : h ++ [y] <+: g) : x = y := by
  have := List.prefix_of_prefix_length_le hx hy (by simp)
  have h2 : h ++ [x] = h ++ [y] := List.IsPrefix.eq_of_length this (by simp)
  simpa using h2

theorem branch_eq_zero' (O : ℕ → Matrix (Fin D) (Fin D) ℂ) (P : Prover) (l : List (Step D W))
    (φ : Reg D W → ℂ) (h : List ℕ) (s : ℕ) (g : List ℕ) (hg : g ∉ transcripts l h) :
    branch O P l φ h s g = 0 := by
  induction l generalizing φ h s with
  | nil =>
    simp only [transcripts, Finset.mem_singleton] at hg
    simp [branch, hg]
  | cons st rest ih =>
    cases st with
    | unitary U => exact ih _ _ _ hg
    | query => exact ih _ _ _ hg
    | vmsg m K =>
      simp only [transcripts, Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists] at hg
      simp only [branch]
      exact Finset.sum_eq_zero fun a _ => ih _ _ _ (hg a)
    | pmsg b U =>
      simp only [transcripts, Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists] at hg
      exact ih _ _ _ (hg _)

theorem mem_prefixTranscripts_prefix' {l : List (Step D W)} {t : ℕ} {h g : List ℕ} :
    g ∈ prefixTranscripts l t h → h <+: g := by
  induction l generalizing h t with
  | nil => intro hg; simp [prefixTranscripts] at hg; subst hg; exact List.prefix_refl _
  | cons st rest ih =>
    cases st with
    | unitary U => intro hg; exact ih hg
    | query =>
      cases t with
      | zero => intro hg; simp [prefixTranscripts] at hg; subst hg; exact List.prefix_refl _
      | succ t => intro hg; exact ih hg
    | vmsg m K =>
      intro hg
      simp only [prefixTranscripts, Finset.mem_biUnion, Finset.mem_univ, true_and] at hg
      obtain ⟨a, ha⟩ := hg
      exact (List.prefix_append h [a.val]).trans (ih ha)
    | pmsg b U =>
      intro hg
      simp only [prefixTranscripts, Finset.mem_biUnion, Finset.mem_univ, true_and] at hg
      obtain ⟨a, ha⟩ := hg
      exact (List.prefix_append h [a.val]).trans (ih ha)

theorem prefixBranch_eq_zero' (l : List (Step D W)) (t : ℕ) (φ : Reg D W → ℂ) (h g : List ℕ)
    (hg : g ∉ prefixTranscripts l t h) : prefixBranch l t φ h g = 0 := by
  induction l generalizing φ h t with
  | nil =>
    simp only [prefixTranscripts, Finset.mem_singleton] at hg
    simp [prefixBranch, hg]
  | cons st rest ih =>
    cases st with
    | unitary U => exact ih _ _ _ hg
    | query =>
      cases t with
      | zero =>
        simp only [prefixTranscripts, Finset.mem_singleton] at hg
        simp [prefixBranch, hg]
      | succ t => exact ih _ _ _ hg
    | vmsg m K =>
      simp only [prefixTranscripts, Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists] at hg
      simp only [prefixBranch]
      exact Finset.sum_eq_zero fun a _ => ih _ _ _ (hg a)
    | pmsg b U =>
      simp only [prefixTranscripts, Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists] at hg
      simp only [prefixBranch]
      exact Finset.sum_eq_zero fun a _ => ih _ _ _ (hg a)

/-! matrix facts -/

theorem inner_mulVec_of (M : Matrix (Reg D W) (Reg D W) ℂ) (hM : Mᴴ * M = 1) (φ φ' : Reg D W → ℂ) :
    star (M *ᵥ φ) ⬝ᵥ (M *ᵥ φ') = star φ ⬝ᵥ φ' := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hM, one_mulVec]

theorem unitary_ct_mul {n : Type} [Fintype n] [DecidableEq n] (U : Matrix.unitaryGroup n ℂ) :
    (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := by
  have := (mem_unitaryGroup_iff'.mp U.2)
  exact this

omit [Fintype W] in
theorem ctrlQuery_one : ctrlQuery (W := W) (1 : Matrix (Fin D) (Fin D) ℂ) = 1 := by
  ext x y
  obtain ⟨c, i, w⟩ := x
  obtain ⟨c', i', w'⟩ := y
  simp only [ctrlQuery, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hc : c = c' <;> by_cases hw : w = w' <;> by_cases hi : i = i' <;> simp [hc, hw, hi]

theorem ctrlQuery_ct_mul (O : Matrix (Fin D) (Fin D) ℂ) (hO : Oᴴ * O = 1) :
    (ctrlQuery (W := W) O)ᴴ * ctrlQuery (W := W) O = 1 := by
  ext x y
  obtain ⟨c, i, w⟩ := x
  obtain ⟨c', i', w'⟩ := y
  have hOij : ∀ i i', ∑ k, star (O k i) * O k i' = if i = i' then 1 else 0 := by
    intro i i'
    have := congrFun (congrFun hO i) i'
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ctrlQuery, Matrix.of_apply,
    Matrix.one_apply, Prod.mk.injEq, Fintype.sum_prod_type]
  by_cases hc : c = c'
  · subst hc
    by_cases hw : w = w'
    · subst hw
      rw [Finset.sum_eq_single c (fun b _ hb => by simp [hb]) (by simp)]
      fin_cases c
      · simp only [Fin.zero_eta, Fin.isValue, true_and, if_true]
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single w (fun b _ hb => by simp [hb]) (by simp)]
        by_cases hi : i = i' <;> simp [hi, eq_comm]
      · simp only [Fin.mk_one, Fin.isValue, true_and, one_ne_zero, if_false]
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single w (fun b _ hb => by simp [hb]) (by simp)]
        simpa using hOij i i'
    · rw [if_neg (by simp [hw])]
      apply Finset.sum_eq_zero; intro b _
      apply Finset.sum_eq_zero; intro j _
      apply Finset.sum_eq_zero; intro v _
      by_cases h1 : b = c <;> by_cases h2 : v = w <;> simp_all
  · rw [if_neg (by simp [hc])]
    apply Finset.sum_eq_zero; intro b _
    apply Finset.sum_eq_zero; intro j _
    apply Finset.sum_eq_zero; intro v _
    by_cases h1 : b = c <;> by_cases h2 : b = c' <;> simp_all

end QStateSearch.QS4


open Matrix MeasureTheory

namespace QStateSearch.QS4

variable {D : ℕ} {W : Type} [Fintype W] [DecidableEq W]

theorem transcripts_disjoint (l : List (Step D W)) (h : List ℕ) {x y : ℕ} (hxy : x ≠ y) :
    Disjoint (transcripts l (h ++ [x])) (transcripts l (h ++ [y])) := by
  rw [Finset.disjoint_left]
  intro g h1 h2
  exact hxy (prefix_append_single_inj (mem_transcripts_prefix' h1) (mem_transcripts_prefix' h2))

theorem prefixTranscripts_disjoint (l : List (Step D W)) (t : ℕ) (h : List ℕ) {x y : ℕ}
    (hxy : x ≠ y) :
    Disjoint (prefixTranscripts l t (h ++ [x])) (prefixTranscripts l t (h ++ [y])) := by
  rw [Finset.disjoint_left]
  intro g h1 h2
  exact hxy (prefix_append_single_inj (mem_prefixTranscripts_prefix' h1)
    (mem_prefixTranscripts_prefix' h2))

theorem pwd_transcripts (l : List (Step D W)) (h : List ℕ) (m : ℕ) :
    (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
      (fun a : Fin m => transcripts l (h ++ [a.val])) := by
  intro a _ b _ hab
  exact transcripts_disjoint l h (fun e => hab (Fin.ext e))

theorem pwd_prefixTranscripts (l : List (Step D W)) (t : ℕ) (h : List ℕ) (m : ℕ) :
    (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
      (fun a : Fin m => prefixTranscripts l t (h ++ [a.val])) := by
  intro a _ b _ hab
  exact prefixTranscripts_disjoint l t h (fun e => hab (Fin.ext e))

/-- For `g` in the `a`-th subtree, only the `a`-th term of a vmsg-sum is nonzero. -/
theorem branch_sum_single (O : ℕ → Matrix (Fin D) (Fin D) ℂ) (P : Prover) (rest : List (Step D W))
    {m : ℕ} (ψ : Fin m → Reg D W → ℂ) (h : List ℕ) (s : ℕ) (a : Fin m) (g : List ℕ)
    (hg : g ∈ transcripts rest (h ++ [a.val])) :
    ∑ a', branch O P rest (ψ a') (h ++ [a'.val]) s g = branch O P rest (ψ a) (h ++ [a.val]) s g := by
  rw [Finset.sum_eq_single a]
  · intro b _ hb
    apply branch_eq_zero'
    intro hg'
    exact hb (Fin.ext (prefix_append_single_inj (mem_transcripts_prefix' hg')
      (mem_transcripts_prefix' hg)))
  · simp

theorem prefixBranch_sum_single (rest : List (Step D W)) (t : ℕ)
    {m : ℕ} (ψ : Fin m → Reg D W → ℂ) (h : List ℕ) (a : Fin m) (g : List ℕ)
    (hg : g ∈ prefixTranscripts rest t (h ++ [a.val])) :
    ∑ a', prefixBranch rest t (ψ a') (h ++ [a'.val]) g = prefixBranch rest t (ψ a) (h ++ [a.val]) g := by
  rw [Finset.sum_eq_single a]
  · intro b _ hb
    apply prefixBranch_eq_zero'
    intro hg'
    exact hb (Fin.ext (prefix_append_single_inj (mem_prefixTranscripts_prefix' hg')
      (mem_prefixTranscripts_prefix' hg)))
  · simp

theorem kraus_inner {m : ℕ} (K : Fin m → Matrix (Reg D W) (Reg D W) ℂ)
    (hK : ∑ a, (K a)ᴴ * K a = 1) (φ φ' : Reg D W → ℂ) :
    ∑ a, star (K a *ᵥ φ) ⬝ᵥ (K a *ᵥ φ') = star φ ⬝ᵥ φ' := by
  have : ∀ a, star (K a *ᵥ φ) ⬝ᵥ (K a *ᵥ φ') = star φ ⬝ᵥ (((K a)ᴴ * K a) *ᵥ φ') := by
    intro a
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
  simp_rw [this, ← dotProduct_sum]
  rw [← Matrix.sum_mulVec, hK, one_mulVec]

theorem branch_inner' (O O' : ℕ → Matrix (Fin D) (Fin D) ℂ) (P : Prover) (l : List (Step D W))
    (hK : KrausOK l) (s : ℕ) (hO : ∀ s', s ≤ s' → O s' = O' s')
    (hU : ∀ s', s ≤ s' → O s' ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (φ φ' : Reg D W → ℂ) (h : List ℕ) :
    ∑ g ∈ transcripts l h, star (branch O P l φ h s g) ⬝ᵥ branch O' P l φ' h s g
      = star φ ⬝ᵥ φ' := by
  induction l generalizing φ φ' h s with
  | nil => simp [transcripts, branch]
  | cons st rest ih =>
    have hK' := krausOK_tail hK
    cases st with
    | unitary U =>
      simp only [transcripts, branch]
      rw [ih hK' s hO hU]
      exact inner_mulVec_of _ (unitary_ct_mul U) φ φ'
    | query =>
      simp only [transcripts, branch]
      rw [ih hK' (s + 1) (fun s' hs' => hO s' (by omega)) (fun s' hs' => hU s' (by omega))]
      rw [← hO s le_rfl]
      exact inner_mulVec_of _ (ctrlQuery_ct_mul _ (mem_unitaryGroup_iff'.mp (hU s le_rfl))) φ φ'
    | vmsg m K =>
      simp only [transcripts, branch]
      rw [Finset.sum_biUnion (pwd_transcripts rest h m)]
      have : ∀ a : Fin m, ∑ g ∈ transcripts rest (h ++ [a.val]),
          star (∑ a', branch O P rest (K a' *ᵥ φ) (h ++ [a'.val]) s g) ⬝ᵥ
            (∑ a', branch O' P rest (K a' *ᵥ φ') (h ++ [a'.val]) s g)
          = star (K a *ᵥ φ) ⬝ᵥ (K a *ᵥ φ') := by
        intro a
        rw [← ih hK' s hO hU (K a *ᵥ φ) (K a *ᵥ φ') (h ++ [a.val])]
        apply Finset.sum_congr rfl
        intro g hg
        rw [branch_sum_single O P rest (fun a' => K a' *ᵥ φ) h s a g hg,
          branch_sum_single O' P rest (fun a' => K a' *ᵥ φ') h s a g hg]
      rw [Finset.sum_congr rfl (fun a _ => this a)]
      exact kraus_inner K (hK m K (by simp)) φ φ'
    | pmsg b U =>
      simp only [transcripts, branch]
      rw [Finset.sum_biUnion (pwd_transcripts rest h (2 ^ b))]
      rw [Finset.sum_eq_single (P h b)]
      · rw [ih hK' s hO hU]
        exact inner_mulVec_of _ (unitary_ct_mul _) φ φ'
      · intro z _ hz
        apply Finset.sum_eq_zero
        intro g hg
        rw [branch_eq_zero' O P rest _ _ s g]
        · simp
        · intro hg'
          exact hz (Fin.ext (prefix_append_single_inj (mem_transcripts_prefix' hg)
            (mem_transcripts_prefix' hg')))
      · simp

end QStateSearch.QS4


open Matrix MeasureTheory

namespace QStateSearch.QS4

variable {D : ℕ} {W : Type} [Fintype W] [DecidableEq W]

omit [Fintype W] [DecidableEq W] in
theorem consistent_nil_right' (P : Prover) [Fintype W] [DecidableEq W] (l : List (Step D W)) (hp : List ℕ) :
    consistent P l hp [] = true := by
  cases l <;> simp [consistent]

theorem consistent_unitary' (P : Prover) (U : Matrix.unitaryGroup (Reg D W) ℂ) (rest : List (Step D W))
    (hp hr : List ℕ) : consistent P (.unitary U :: rest) hp hr = consistent P rest hp hr := by
  cases hr with
  | nil => simp [consistent_nil_right']
  | cons x hr => simp [consistent]

theorem consistent_query' (P : Prover) (rest : List (Step D W))
    (hp hr : List ℕ) : consistent P (.query :: rest) hp hr = consistent P rest hp hr := by
  cases hr with
  | nil => simp [consistent_nil_right']
  | cons x hr => simp [consistent]

theorem nq_cons_query (rest : List (Step D W)) : nq (.query :: rest) = nq rest + 1 := by
  simp [nq]

theorem nq_cons_unitary (U : Matrix.unitaryGroup (Reg D W) ℂ) (rest : List (Step D W)) :
    nq (.unitary U :: rest) = nq rest := by
  simp [nq]

theorem nq_cons_vmsg (m : ℕ) (K : Fin m → Matrix (Reg D W) (Reg D W) ℂ) (rest : List (Step D W)) :
    nq (.vmsg m K :: rest) = nq rest := by
  simp [nq]

theorem nq_cons_pmsg (b : ℕ) (U : Fin (2 ^ b) → Matrix.unitaryGroup (Reg D W) ℂ) (rest : List (Step D W)) :
    nq (.pmsg b U :: rest) = nq rest := by
  simp [nq]

theorem drop_of_prefix {h g : List ℕ} {x : ℕ} (hg : h ++ [x] <+: g) :
    g.drop h.length = x :: g.drop (h ++ [x]).length := by
  obtain ⟨r, rfl⟩ := hg
  simp

theorem dot_self_eq (φ : Reg D W → ℂ) : star φ ⬝ᵥ φ = ((∑ x, ‖φ x‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  apply Finset.sum_congr rfl
  intro x _
  rw [Complex.star_def, Complex.conj_mul']

theorem branch_inner_hyb_gen (O O' : ℕ → Matrix (Fin D) (Fin D) ℂ) (P : Prover)
    (l : List (Step D W)) (hK : KrausOK l) (s t' : ℕ) (ht : t' < nq l)
    (hpre : ∀ s', s' < s + t' → O s' = 1 ∧ O' s' = 1)
    (hpost : ∀ s', s + t' < s' → O s' = O' s')
    (hU : ∀ s', s + t' < s' → O s' ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (φ : Reg D W → ℂ) (h : List ℕ) :
    ∑ g ∈ transcripts l h, star (branch O P l φ h s g) ⬝ᵥ branch O' P l φ h s g
      = ∑ g ∈ prefixTranscripts l t' h,
          if consistent P l h (g.drop h.length) then
            star (ctrlQuery (O (s + t')) *ᵥ prefixBranch l t' φ h g) ⬝ᵥ
              (ctrlQuery (O' (s + t')) *ᵥ prefixBranch l t' φ h g)
          else 0 := by
  induction l generalizing φ h s t' with
  | nil => simp [nq] at ht
  | cons st rest ih =>
    have hK' := krausOK_tail hK
    cases st with
    | unitary U =>
      rw [nq_cons_unitary] at ht
      simp only [transcripts, branch, prefixTranscripts, prefixBranch, consistent_unitary']
      exact ih hK' s t' ht hpre hpost hU _ h
    | query =>
      cases t' with
      | zero =>
        simp only [transcripts, branch, prefixTranscripts, prefixBranch, Nat.add_zero,
          Finset.sum_singleton, List.drop_length, consistent_nil_right', if_true]
        rw [branch_inner' O O' P rest hK' (s + 1) (fun s' hs' => hpost s' (by omega))
          (fun s' hs' => hU s' (by omega))]
      | succ t' =>
        rw [nq_cons_query] at ht
        have h1 := hpre s (by omega)
        simp only [transcripts, branch, prefixTranscripts, prefixBranch, consistent_query']
        rw [h1.1, h1.2]
        have e : s + (t' + 1) = s + 1 + t' := by omega
        rw [e]
        exact ih hK' (s + 1) t' (by omega) (fun s' hs' => hpre s' (by omega))
          (fun s' hs' => hpost s' (by omega)) (fun s' hs' => hU s' (by omega)) _ h
    | vmsg m K =>
      rw [nq_cons_vmsg] at ht
      simp only [transcripts, branch, prefixTranscripts, prefixBranch]
      rw [Finset.sum_biUnion (pwd_transcripts rest h m),
        Finset.sum_biUnion (pwd_prefixTranscripts rest t' h m)]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_congr rfl (fun g hg => by
        rw [branch_sum_single O P rest (fun a' => K a' *ᵥ φ) h s a g hg,
          branch_sum_single O' P rest (fun a' => K a' *ᵥ φ) h s a g hg])]
      rw [ih hK' s t' ht hpre hpost hU (K a *ᵥ φ) (h ++ [a.val])]
      apply Finset.sum_congr rfl
      intro g hg
      rw [prefixBranch_sum_single rest t' (fun a' => K a' *ᵥ φ) h a g hg,
        drop_of_prefix (mem_prefixTranscripts_prefix' hg)]
      simp [consistent]
    | pmsg b U =>
      rw [nq_cons_pmsg] at ht
      simp only [transcripts, branch, prefixTranscripts, prefixBranch]
      rw [Finset.sum_biUnion (pwd_transcripts rest h (2 ^ b)),
        Finset.sum_biUnion (pwd_prefixTranscripts rest t' h (2 ^ b))]
      rw [Finset.sum_eq_single (P h b), Finset.sum_eq_single (P h b)]
      · rw [ih hK' s t' ht hpre hpost hU _ (h ++ [(P h b).val])]
        apply Finset.sum_congr rfl
        intro g hg
        rw [prefixBranch_sum_single rest t' (fun z => (U z : Matrix (Reg D W) (Reg D W) ℂ) *ᵥ φ) h
          (P h b) g hg, drop_of_prefix (mem_prefixTranscripts_prefix' hg)]
        simp [consistent]
      · intro z _ hz
        apply Finset.sum_eq_zero
        intro g hg
        rw [drop_of_prefix (mem_prefixTranscripts_prefix' hg)]
        have : (P h b).val ≠ z.val := fun e => hz (Fin.ext e).symm
        simp [consistent, this]
      · simp
      · intro z _ hz
        apply Finset.sum_eq_zero
        intro g hg
        rw [branch_eq_zero' O P rest _ _ s g]
        · simp
        · intro hg'
          exact hz (Fin.ext (prefix_append_single_inj (mem_transcripts_prefix' hg)
            (mem_transcripts_prefix' hg')))
      · simp

theorem prefix_weights_gen' (P : Prover) (l : List (Step D W)) (hK : KrausOK l) (t : ℕ)
    (φ : Reg D W → ℂ) (h : List ℕ) :
    ∑ g ∈ prefixTranscripts l t h,
        (if consistent P l h (g.drop h.length) then ∑ x, ‖prefixBranch l t φ h g x‖ ^ 2 else 0)
      = ∑ x, ‖φ x‖ ^ 2 := by
  induction l generalizing φ h t with
  | nil => simp [prefixTranscripts, prefixBranch, consistent_nil_right']
  | cons st rest ih =>
    have hK' := krausOK_tail hK
    have normU : ∀ M : Matrix (Reg D W) (Reg D W) ℂ, Mᴴ * M = 1 →
        ∑ x, ‖(M *ᵥ φ) x‖ ^ 2 = ∑ x, ‖φ x‖ ^ 2 := by
      intro M hM
      have := inner_mulVec_of M hM φ φ
      rw [dot_self_eq, dot_self_eq] at this
      exact_mod_cast this
    cases st with
    | unitary U =>
      simp only [prefixTranscripts, prefixBranch, consistent_unitary']
      rw [ih hK' t _ h, normU _ (unitary_ct_mul U)]
    | query =>
      cases t with
      | zero =>
        simp [prefixTranscripts, prefixBranch, consistent_nil_right']
      | succ t =>
        simp only [prefixTranscripts, prefixBranch, consistent_query']
        rw [ih hK' t _ h, ctrlQuery_one, one_mulVec]
    | vmsg m K =>
      simp only [prefixTranscripts, prefixBranch]
      rw [Finset.sum_biUnion (pwd_prefixTranscripts rest t h m)]
      have : ∀ a : Fin m, ∑ g ∈ prefixTranscripts rest t (h ++ [a.val]),
          (if consistent P (.vmsg m K :: rest) h (g.drop h.length) then
            ∑ x, ‖(∑ a', prefixBranch rest t (K a' *ᵥ φ) (h ++ [a'.val]) g) x‖ ^ 2 else 0)
          = ∑ x, ‖(K a *ᵥ φ) x‖ ^ 2 := by
        intro a
        rw [← ih hK' t (K a *ᵥ φ) (h ++ [a.val])]
        apply Finset.sum_congr rfl
        intro g hg
        rw [prefixBranch_sum_single rest t (fun a' => K a' *ᵥ φ) h a g hg,
          drop_of_prefix (mem_prefixTranscripts_prefix' hg)]
        simp [consistent]
      rw [Finset.sum_congr rfl (fun a _ => this a)]
      have hk := kraus_inner K (hK m K (by simp)) φ φ
      simp_rw [dot_self_eq] at hk
      exact_mod_cast hk
    | pmsg b U =>
      simp only [prefixTranscripts, prefixBranch]
      rw [Finset.sum_biUnion (pwd_prefixTranscripts rest t h (2 ^ b))]
      rw [Finset.sum_eq_single (P h b)]
      · rw [← normU _ (unitary_ct_mul (U (P h b))), ← ih hK' t _ (h ++ [(P h b).val])]
        apply Finset.sum_congr rfl
        intro g hg
        rw [prefixBranch_sum_single rest t (fun z => (U z : Matrix (Reg D W) (Reg D W) ℂ) *ᵥ φ) h
          (P h b) g hg, drop_of_prefix (mem_prefixTranscripts_prefix' hg)]
        simp [consistent]
      · intro z _ hz
        apply Finset.sum_eq_zero
        intro g hg
        rw [drop_of_prefix (mem_prefixTranscripts_prefix' hg)]
        have : (P h b).val ≠ z.val := fun e => hz (Fin.ext e).symm
        simp [consistent, this]
      · simp

end QStateSearch.QS4


open Matrix MeasureTheory
open scoped ComplexOrder

namespace QStateSearch.QS4

variable {D : ℕ} {W : Type} [Fintype W] [DecidableEq W]

theorem acc_nonneg_le_one' (V : Verifier D W) (O : ℕ → Matrix (Fin D) (Fin D) ℂ)
    (hU : ∀ s, O s ∈ Matrix.unitaryGroup (Fin D) ℂ) (P : Prover) :
    0 ≤ acc V O P ∧ acc V O P ≤ 1 := by
  have hpsd := V.accept_psd
  have hle := V.accept_le_one
  have key : ∀ v : Reg D W → ℂ, 0 ≤ (star v ⬝ᵥ (V.accept *ᵥ v)).re ∧
      (star v ⬝ᵥ (V.accept *ᵥ v)).re ≤ (star v ⬝ᵥ v).re := by
    intro v
    have h1 := (Complex.nonneg_iff.mp (hpsd.dotProduct_mulVec_nonneg v)).1
    have h2 := (Complex.nonneg_iff.mp (hle.dotProduct_mulVec_nonneg v)).1
    rw [sub_mulVec, one_mulVec, dotProduct_sub, Complex.sub_re] at h2
    exact ⟨h1, by linarith⟩
  have htot : ∑ g ∈ transcripts V.steps [],
      (star (branch O P V.steps V.init [] 0 g) ⬝ᵥ branch O P V.steps V.init [] 0 g).re = 1 := by
    rw [← Complex.re_sum, branch_inner' O O P V.steps (krausOK_verifier V) 0 (fun _ _ => rfl)
      (fun s _ => hU s), dot_self_eq, V.init_norm]
    simp
  unfold acc
  constructor
  · exact Finset.sum_nonneg fun g _ => (key _).1
  · calc _ ≤ _ := Finset.sum_le_sum fun g _ => (key _).2
      _ = 1 := htot

theorem branch_congr (O O' : ℕ → Matrix (Fin D) (Fin D) ℂ) (P : Prover) (l : List (Step D W))
    (φ : Reg D W → ℂ) (h : List ℕ) (s : ℕ)
    (hO : ∀ s', s ≤ s' → s' < s + nq l → O s' = O' s') :
    branch O P l φ h s = branch O' P l φ h s := by
  induction l generalizing φ h s with
  | nil => rfl
  | cons st rest ih =>
    cases st with
    | unitary U =>
      rw [nq_cons_unitary] at hO
      simp only [branch]; exact ih _ _ _ hO
    | query =>
      rw [nq_cons_query] at hO
      simp only [branch]
      rw [hO s le_rfl (by omega)]
      exact ih _ _ _ (fun s' h1 h2 => hO s' (by omega) (by omega))
    | vmsg m K =>
      rw [nq_cons_vmsg] at hO
      simp only [branch]
      funext g
      exact Finset.sum_congr rfl fun a _ => by rw [ih _ _ _ hO]
    | pmsg b U =>
      rw [nq_cons_pmsg] at hO
      simp only [branch]; exact ih _ _ _ hO

theorem acc_congr' (V : Verifier D W) (O O' : ℕ → Matrix (Fin D) (Fin D) ℂ) (P : Prover)
    (hO : ∀ s, s < numQueries V → O s = O' s) : acc V O P = acc V O' P := by
  unfold acc
  rw [branch_congr O O' P V.steps V.init [] 0 (fun s' _ h2 => hO s' (by simpa [numQueries_eq_nq] using h2))]

theorem dot_self_eq_fin (ψ : Fin D → ℂ) : star ψ ⬝ᵥ ψ = ((∑ x, ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  apply Finset.sum_congr rfl
  intro x _
  rw [Complex.star_def, Complex.conj_mul']

theorem refl_mem_unitary' (ψ : EuclideanSpace ℂ (Fin D)) (hψ : ‖ψ‖ = 1) :
    refl ψ ∈ Matrix.unitaryGroup (Fin D) ℂ := by
  have hs : ∑ i, ‖ψ i‖ ^ 2 = 1 := by
    have := EuclideanSpace.norm_eq ψ
    rw [hψ] at this
    have h2 := congrArg (· ^ 2) this
    simp only [one_pow] at h2
    rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)] at h2
    exact h2.symm
  have hn : star (⇑ψ) ⬝ᵥ (⇑ψ) = 1 := by
    rw [dot_self_eq_fin]; exact_mod_cast hs
  set Q := vecMulVec (⇑ψ) (star ⇑ψ) with hQdef
  have hQ : Q * Q = Q := by
    rw [hQdef, vecMulVec_mul_vecMulVec, hn, one_smul]
  have hQh : Qᴴ = Q := by
    rw [hQdef, conjTranspose_vecMulVec, star_star]
  rw [mem_unitaryGroup_iff']
  unfold refl
  rw [← hQdef, star_eq_conjTranspose, conjTranspose_sub, conjTranspose_one,
    conjTranspose_smul, hQh]
  have h2 : star (2 : ℂ) = 2 := by simp
  rw [h2, sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, smul_mul_smul_comm, hQ]
  module

theorem continuous_refl' : Continuous fun ψ : EuclideanSpace ℂ (Fin D) => refl ψ := by
  unfold refl
  have hc : Continuous fun ψ : EuclideanSpace ℂ (Fin D) => (⇑ψ : Fin D → ℂ) :=
    PiLp.continuous_ofLp 2 _
  exact continuous_const.sub (Continuous.const_smul (hc.matrix_vecMulVec (continuous_star.comp hc)) (2 : ℂ))

theorem continuous_ctrlQuery {X : Type*} [TopologicalSpace X] (O : X → Matrix (Fin D) (Fin D) ℂ)
    (hO : Continuous O) : Continuous fun x => ctrlQuery (W := W) (O x) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [ctrlQuery, Matrix.of_apply]
  split_ifs
  · exact continuous_const
  · exact continuous_const
  · exact hO.matrix_elem _ _
  · exact continuous_const

theorem continuous_branch {X : Type*} [TopologicalSpace X] (O : X → ℕ → Matrix (Fin D) (Fin D) ℂ)
    (hO : ∀ s, Continuous fun x => O x s) (P : Prover) (l : List (Step D W)) :
    ∀ (φ : X → Reg D W → ℂ), Continuous φ → ∀ (h : List ℕ) (s : ℕ) (g : List ℕ),
      Continuous fun x => branch (O x) P l (φ x) h s g := by
  induction l with
  | nil =>
    intro φ hφ h s g
    simp only [branch]
    split_ifs
    · exact hφ
    · exact continuous_const
  | cons st rest ih =>
    intro φ hφ h s g
    cases st with
    | unitary U => exact ih _ (continuous_const.matrix_mulVec hφ) _ _ _
    | query => exact ih _ ((continuous_ctrlQuery _ (hO s)).matrix_mulVec hφ) _ _ _
    | vmsg m K =>
      simp only [branch]
      exact continuous_finsetSum _ fun a _ => ih _ (continuous_const.matrix_mulVec hφ) _ _ _
    | pmsg b U => exact ih _ (continuous_const.matrix_mulVec hφ) _ _ _

theorem continuous_acc' {X : Type*} [TopologicalSpace X] (V : Verifier D W)
    (O : X → ℕ → Matrix (Fin D) (Fin D) ℂ) (hO : ∀ s, Continuous fun x => O x s) (P : Prover) :
    Continuous fun x => acc V (O x) P := by
  unfold acc
  refine continuous_finsetSum _ fun g _ => ?_
  have hb := continuous_branch O hO P V.steps (fun _ => V.init) continuous_const [] 0 g
  exact Complex.continuous_re.comp (hb.star.dotProduct (continuous_const.matrix_mulVec hb))

/-- Queried (transcript, length) pairs. -/
def queries : List (Step D W) → List ℕ → Finset (List ℕ × ℕ)
  | [], _ => ∅
  | .unitary _ :: rest, h => queries rest h
  | .query :: rest, h => queries rest h
  | .vmsg m _ :: rest, h => Finset.univ.biUnion fun a : Fin m => queries rest (h ++ [a.val])
  | .pmsg b _ :: rest, h =>
      insert (h, b) (Finset.univ.biUnion fun z : Fin (2 ^ b) => queries rest (h ++ [z.val]))

theorem branch_eq_of_agree (O : ℕ → Matrix (Fin D) (Fin D) ℂ) (P P' : Prover)
    (l : List (Step D W)) (h : List ℕ)
    (hag : ∀ x ∈ queries l h, P x.1 x.2 = P' x.1 x.2) (φ : Reg D W → ℂ) (s : ℕ) :
    branch O P l φ h s = branch O P' l φ h s := by
  induction l generalizing φ h s with
  | nil => rfl
  | cons st rest ih =>
    cases st with
    | unitary U => simp only [branch]; exact ih _ hag _ _
    | query => simp only [branch]; exact ih _ hag _ _
    | vmsg m K =>
      simp only [branch]
      funext g
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [ih (h ++ [a.val]) (fun x hx => hag x (by
        simp only [queries, Finset.mem_biUnion, Finset.mem_univ, true_and]; exact ⟨a, hx⟩))]
    | pmsg b U =>
      simp only [branch]
      have e : P h b = P' h b := hag (h, b) (by simp [queries])
      rw [e]
      exact ih _ (fun x hx => hag x (by
        simp only [queries, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact Or.inr ⟨P' h b, hx⟩)) _ _

theorem finite_provers' (V : Verifier D W) : ∃ S : Finset Prover, ∀ P : Prover, ∃ P' ∈ S,
    ∀ O : ℕ → Matrix (Fin D) (Fin D) ℂ,
      branch O P V.steps V.init [] 0 = branch O P' V.steps V.init [] 0 := by
  classical
  let Q := queries V.steps []
  let rep : ((x : Q) → Fin (2 ^ x.1.2)) → Prover := fun k h b =>
    if hx : (h, b) ∈ Q then k ⟨(h, b), hx⟩ else ⟨0, Nat.two_pow_pos b⟩
  refine ⟨Finset.univ.image rep, fun P => ⟨rep (fun x => P x.1.1 x.1.2),
    Finset.mem_image_of_mem _ (Finset.mem_univ _), fun O => ?_⟩⟩
  apply branch_eq_of_agree
  intro x hx
  obtain ⟨h, b⟩ := x
  simp [rep, Q, hx]

end QStateSearch.QS4

open Matrix MeasureTheory
open scoped ComplexOrder

namespace QStateSearch.QS4

variable {D : ℕ} {W : Type} [Fintype W] [DecidableEq W]

/-! ## Support / prefix structure -/

theorem mem_transcripts_prefix {l : List (Step D W)} {h g : List ℕ} :
    g ∈ transcripts l h → h <+: g := mem_transcripts_prefix'

theorem branch_eq_zero (O : ℕ → Matrix (Fin D) (Fin D) ℂ) (P : Prover) (l : List (Step D W))
    (φ : Reg D W → ℂ) (h : List ℕ) (s : ℕ) (g : List ℕ) (hg : g ∉ transcripts l h) :
    branch O P l φ h s g = 0 := branch_eq_zero' O P l φ h s g hg

theorem mem_prefixTranscripts_prefix {l : List (Step D W)} {t : ℕ} {h g : List ℕ} :
    g ∈ prefixTranscripts l t h → h <+: g := mem_prefixTranscripts_prefix'

theorem prefixBranch_eq_zero (l : List (Step D W)) (t : ℕ) (φ : Reg D W → ℂ) (h g : List ℕ)
    (hg : g ∉ prefixTranscripts l t h) : prefixBranch l t φ h g = 0 := prefixBranch_eq_zero' l t φ h g hg

/-! ## Isometry of the run (fixed deterministic prover) -/

/-- The run is an isometry: inner products are preserved, summed over complete transcripts,
when the two schedules agree and are unitary on all slots `≥ s`. -/
theorem branch_inner (O O' : ℕ → Matrix (Fin D) (Fin D) ℂ) (P : Prover) (l : List (Step D W))
    (hK : KrausOK l) (s : ℕ) (hO : ∀ s', s ≤ s' → O s' = O' s')
    (hU : ∀ s', s ≤ s' → O s' ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (φ φ' : Reg D W → ℂ) (h : List ℕ) :
    ∑ g ∈ transcripts l h, star (branch O P l φ h s g) ⬝ᵥ branch O' P l φ' h s g
      = star φ ⬝ᵥ φ' := branch_inner' O O' P l hK s hO hU φ φ' h

/-- Hybrid inner product: two schedules that are the identity before slot `t` and agree
(and are unitary) after slot `t`. The total inner product of the two final runs is the sum over
identity-prefix transcripts consistent with `P` of the inner products of the two query outputs. -/
theorem branch_inner_hyb (O O' : ℕ → Matrix (Fin D) (Fin D) ℂ) (P : Prover)
    (l : List (Step D W)) (hK : KrausOK l) (t : ℕ) (ht : t < nq l)
    (hpre : ∀ s', s' < t → O s' = 1 ∧ O' s' = 1)
    (hpost : ∀ s', t < s' → O s' = O' s')
    (hU : ∀ s', t < s' → O s' ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (φ : Reg D W → ℂ) :
    ∑ g ∈ transcripts l [], star (branch O P l φ [] 0 g) ⬝ᵥ branch O' P l φ [] 0 g
      = ∑ g ∈ prefixTranscripts l t [],
          if consistent P l [] g then
            star (ctrlQuery (O t) *ᵥ prefixBranch l t φ [] g) ⬝ᵥ
              (ctrlQuery (O' t) *ᵥ prefixBranch l t φ [] g)
          else 0 := by
  have := branch_inner_hyb_gen O O' P l hK 0 t ht (by simpa using hpre) (by simpa using hpost)
    (by simpa using hU) φ []
  simpa using this

/-- Weights of the identity-prefix execution against a fixed prover sum to the squared norm of
the start vector (general prefix `h`). -/
theorem prefix_weights_gen (P : Prover) (l : List (Step D W)) (hK : KrausOK l) (t : ℕ)
    (φ : Reg D W → ℂ) (h : List ℕ) :
    ∑ g ∈ prefixTranscripts l t h,
        (if consistent P l h (g.drop h.length) then ∑ x, ‖prefixBranch l t φ h g x‖ ^ 2 else 0)
      = ∑ x, ‖φ x‖ ^ 2 := prefix_weights_gen' P l hK t φ h

theorem prefix_weights (P : Prover) (V : Verifier D W) (t : ℕ) :
    ∑ g ∈ prefixTranscripts V.steps t [],
        (if consistent P V.steps [] g then ∑ x, ‖prefixBranch V.steps t V.init [] g x‖ ^ 2 else 0)
      = 1 := by
  have := prefix_weights_gen P V.steps (krausOK_verifier V) t V.init []
  simpa [V.init_norm] using this

/-! ## Acceptance probabilities -/

theorem acc_nonneg_le_one (V : Verifier D W) (O : ℕ → Matrix (Fin D) (Fin D) ℂ)
    (hU : ∀ s, O s ∈ Matrix.unitaryGroup (Fin D) ℂ) (P : Prover) :
    0 ≤ acc V O P ∧ acc V O P ≤ 1 := acc_nonneg_le_one' V O hU P

/-- The run only looks at the slots `< numQueries V`. -/
theorem acc_congr (V : Verifier D W) (O O' : ℕ → Matrix (Fin D) (Fin D) ℂ) (P : Prover)
    (hO : ∀ s, s < numQueries V → O s = O' s) : acc V O P = acc V O' P := acc_congr' V O O' P hO

/-- Only finitely many provers matter: every prover has the same runs as one from a fixed
finite set. -/
theorem finite_provers (V : Verifier D W) : ∃ S : Finset Prover, ∀ P : Prover, ∃ P' ∈ S,
    ∀ O : ℕ → Matrix (Fin D) (Fin D) ℂ,
      branch O P V.steps V.init [] 0 = branch O P' V.steps V.init [] 0 := finite_provers' V

theorem refl_mem_unitary (ψ : EuclideanSpace ℂ (Fin D)) (hψ : ‖ψ‖ = 1) :
    refl ψ ∈ Matrix.unitaryGroup (Fin D) ℂ := refl_mem_unitary' ψ hψ

theorem continuous_refl : Continuous fun ψ : EuclideanSpace ℂ (Fin D) => refl ψ := continuous_refl'

/-- Continuity of acceptance probabilities in the oracle schedule entries. -/
theorem continuous_acc {X : Type*} [TopologicalSpace X] (V : Verifier D W)
    (O : X → ℕ → Matrix (Fin D) (Fin D) ℂ) (hO : ∀ s, Continuous fun x => O x s) (P : Prover) :
    Continuous fun x => acc V (O x) P := continuous_acc' V O hO P

end QStateSearch.QS4

-- ===== from Solutions/QS4_Sup.lean =====

open Matrix MeasureTheory

namespace QStateSearch.QS4

variable {D : ℕ} {W : Type} [Fintype W] [DecidableEq W]

instance instNonemptyProverF5 : Nonempty Prover := ⟨fun _ b => ⟨0, Nat.pos_of_ne_zero (by positivity)⟩⟩

theorem acc_eq_of_branch_eq (V : Verifier D W) (O : ℕ → Matrix (Fin D) (Fin D) ℂ) (P P' : Prover)
    (h : branch O P V.steps V.init [] 0 = branch O P' V.steps V.init [] 0) :
    acc V O P = acc V O P' := by
  unfold acc; rw [h]

/-- Finite set of representative provers, nonempty. -/
theorem finite_provers_ne (V : Verifier D W) : ∃ S : Finset Prover, S.Nonempty ∧ ∀ P : Prover,
    ∃ P' ∈ S, ∀ O : ℕ → Matrix (Fin D) (Fin D) ℂ,
      branch O P V.steps V.init [] 0 = branch O P' V.steps V.init [] 0 := by
  obtain ⟨S, hS⟩ := finite_provers V
  have P0 : Prover := fun _ b => ⟨0, Nat.pos_of_ne_zero (by positivity)⟩
  obtain ⟨P', hP', _⟩ := hS P0
  exact ⟨S, ⟨P', hP'⟩, hS⟩

theorem iSup_eq_sup' {S : Finset Prover} (hne : S.Nonempty) (f : Prover → ℝ)
    (hf : ∀ P, ∃ P' ∈ S, f P = f P') : (⨆ P, f P) = S.sup' hne f := by
  have hbdd : BddAbove (Set.range f) := by
    refine ⟨S.sup' hne f, ?_⟩
    rintro _ ⟨P, rfl⟩
    obtain ⟨P', hP', he⟩ := hf P
    rw [he]; exact Finset.le_sup' f hP'
  apply le_antisymm
  · refine ciSup_le fun P => ?_
    obtain ⟨P', hP', he⟩ := hf P
    rw [he]; exact Finset.le_sup' f hP'
  · exact Finset.sup'_le hne f fun P _ => le_ciSup hbdd P

theorem continuous_AccW_refl (V : Verifier D W) (P : Prover) :
    Continuous fun ψ : EuclideanSpace ℂ (Fin D) => AccW V (refl ψ) P := by
  unfold AccW
  exact continuous_acc V (fun ψ _ => refl ψ) (fun _ => continuous_refl) P

theorem one_mem_unitary : (1 : Matrix (Fin D) (Fin D) ℂ) ∈ Matrix.unitaryGroup (Fin D) ℂ :=
  one_mem _

theorem AccW_bounds (V : Verifier D W) (O : Matrix (Fin D) (Fin D) ℂ)
    (hO : O ∈ Matrix.unitaryGroup (Fin D) ℂ) (P : Prover) : 0 ≤ AccW V O P ∧ AccW V O P ≤ 1 :=
  acc_nonneg_le_one V (fun _ => O) (fun _ => hO) P

theorem sup_regular_proof (V : Verifier D W) :
    Continuous (fun ψ : EuclideanSpace ℂ (Fin D) => ⨆ P : Prover, |AccW V (refl ψ) P - AccW V 1 P|) ∧
    Continuous (fun ψ : EuclideanSpace ℂ (Fin D) => val V (refl ψ)) ∧
    (∀ ψ : EuclideanSpace ℂ (Fin D), ‖ψ‖ = 1 →
      0 ≤ ⨆ P : Prover, |AccW V (refl ψ) P - AccW V 1 P| ∧
      ⨆ P : Prover, |AccW V (refl ψ) P - AccW V 1 P| ≤ 1) := by
  obtain ⟨S, hne, hS⟩ := finite_provers_ne V
  have rep : ∀ P, ∃ P' ∈ S, ∀ O, AccW V O P = AccW V O P' := by
    intro P
    obtain ⟨P', hP', hb⟩ := hS P
    exact ⟨P', hP', fun O => acc_eq_of_branch_eq V _ P P' (hb _)⟩
  refine ⟨?_, ?_, ?_⟩
  · have : (fun ψ : EuclideanSpace ℂ (Fin D) => ⨆ P : Prover, |AccW V (refl ψ) P - AccW V 1 P|)
        = fun ψ => S.sup' hne (fun P => |AccW V (refl ψ) P - AccW V 1 P|) := by
      funext ψ
      apply iSup_eq_sup'
      intro P; obtain ⟨P', hP', he⟩ := rep P
      exact ⟨P', hP', by rw [he, he]⟩
    rw [this]
    exact Continuous.finset_sup'_apply hne fun P _ =>
      ((continuous_AccW_refl V P).sub continuous_const).abs
  · have : (fun ψ : EuclideanSpace ℂ (Fin D) => val V (refl ψ))
        = fun ψ => S.sup' hne (fun P => AccW V (refl ψ) P) := by
      funext ψ
      unfold val
      apply iSup_eq_sup'
      intro P; obtain ⟨P', hP', he⟩ := rep P
      exact ⟨P', hP', he _⟩
    rw [this]
    exact Continuous.finset_sup'_apply hne fun P _ => continuous_AccW_refl V P
  · intro ψ hψ
    refine ⟨Real.iSup_nonneg fun P => abs_nonneg _, ?_⟩
    refine ciSup_le fun P => ?_
    have h1 := AccW_bounds V (refl ψ) (refl_mem_unitary ψ hψ) P
    have h2 := AccW_bounds V 1 one_mem_unitary P
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem val_comparison_proof (V : Verifier D W) (O O' : Matrix (Fin D) (Fin D) ℂ) :
    |val V O - val V O'| ≤ ⨆ P : Prover, |AccW V O P - AccW V O' P| := by
  obtain ⟨S, hne, hS⟩ := finite_provers_ne V
  have rep : ∀ P, ∃ P' ∈ S, ∀ O, AccW V O P = AccW V O P' := by
    intro P
    obtain ⟨P', hP', hb⟩ := hS P
    exact ⟨P', hP', fun O => acc_eq_of_branch_eq V _ P P' (hb _)⟩
  have hv : ∀ O, val V O = S.sup' hne (fun P => AccW V O P) := by
    intro O; unfold val; apply iSup_eq_sup'
    intro P; obtain ⟨P', hP', he⟩ := rep P; exact ⟨P', hP', he _⟩
  have hd : (⨆ P : Prover, |AccW V O P - AccW V O' P|)
      = S.sup' hne (fun P => |AccW V O P - AccW V O' P|) := by
    apply iSup_eq_sup'
    intro P; obtain ⟨P', hP', he⟩ := rep P; exact ⟨P', hP', by rw [he, he]⟩
  rw [hv, hv, hd]
  set M := S.sup' hne (fun P => |AccW V O P - AccW V O' P|)
  have key : ∀ (A B : Matrix (Fin D) (Fin D) ℂ),
      (∀ P, |AccW V A P - AccW V B P| ≤ M ∨ P ∉ S) →
      S.sup' hne (fun P => AccW V A P) ≤ S.sup' hne (fun P => AccW V B P) + M := by
    intro A B hAB
    refine Finset.sup'_le hne _ fun P hP => ?_
    have h1 : AccW V B P ≤ S.sup' hne (fun P => AccW V B P) := Finset.le_sup' (fun P => AccW V B P) hP
    rcases hAB P with h | h
    · have := (abs_le.1 h).2; linarith
    · exact absurd hP h
  have hM : ∀ P ∈ S, |AccW V O P - AccW V O' P| ≤ M := fun P hP =>
    Finset.le_sup' (fun P => |AccW V O P - AccW V O' P|) hP
  have k1 := key O O' fun P => by
    by_cases hP : P ∈ S
    · exact Or.inl (hM P hP)
    · exact Or.inr hP
  have k2 := key O' O fun P => by
    by_cases hP : P ∈ S
    · exact Or.inl (by rw [abs_sub_comm]; exact hM P hP)
    · exact Or.inr hP
  rw [abs_le]; constructor <;> linarith

theorem measurable_maximizer_proof (V : Verifier D W) :
    (∀ P : Prover, Continuous fun ψ : EuclideanSpace ℂ (Fin D) => AccW V (refl ψ) P) ∧
    ∃ Pm : EuclideanSpace ℂ (Fin D) → Prover, IsMeasurableProverFamily Pm ∧
      ∀ ψ, |AccW V (refl ψ) (Pm ψ) - AccW V 1 (Pm ψ)| =
        ⨆ P : Prover, |AccW V (refl ψ) P - AccW V 1 P| := by
  refine ⟨continuous_AccW_refl V, ?_⟩
  obtain ⟨S, hne, hS⟩ := finite_provers_ne V
  have rep : ∀ P, ∃ P' ∈ S, ∀ O, AccW V O P = AccW V O P' := by
    intro P
    obtain ⟨P', hP', hb⟩ := hS P
    exact ⟨P', hP', fun O => acc_eq_of_branch_eq V _ P P' (hb _)⟩
  classical
  set f : Prover → EuclideanSpace ℂ (Fin D) → ℝ := fun P ψ => |AccW V (refl ψ) P - AccW V 1 P|
  have hfc : ∀ P, Continuous (f P) := fun P =>
    ((continuous_AccW_refl V P).sub continuous_const).abs
  set g : EuclideanSpace ℂ (Fin D) → ℝ := fun ψ => S.sup' hne (fun P => f P ψ)
  have hg : ∀ ψ, (⨆ P : Prover, |AccW V (refl ψ) P - AccW V 1 P|) = g ψ := by
    intro ψ; apply iSup_eq_sup'
    intro P; obtain ⟨P', hP', he⟩ := rep P; exact ⟨P', hP', by rw [he, he]⟩
  have hgc : Continuous g := Continuous.finset_sup'_apply hne fun P _ => hfc P
  set L := S.toList
  obtain ⟨P0, hP0⟩ := hne
  let p : EuclideanSpace ℂ (Fin D) → ℕ → Prop := fun ψ k => f (L.getD k P0) ψ = g ψ
  have hp : ∀ ψ, ∃ k, p ψ k := by
    intro ψ
    obtain ⟨P, hP, he⟩ := Finset.exists_mem_eq_sup' ⟨P0, hP0⟩ (fun P => f P ψ)
    have hPL : P ∈ L := Finset.mem_toList.2 hP
    obtain ⟨k, hk, hkP⟩ := List.getElem_of_mem hPL
    refine ⟨k, ?_⟩
    show f (L.getD k P0) ψ = g ψ
    rw [List.getD_eq_getElem _ _ hk, hkP]
    exact he.symm
  have hpm : ∀ k, MeasurableSet {ψ | p ψ k} := fun k =>
    measurableSet_eq_fun (hfc _).measurable hgc.measurable
  have hidx : Measurable fun ψ => Nat.find (hp ψ) := measurable_find hp hpm
  refine ⟨fun ψ => L.getD (Nat.find (hp ψ)) P0, ?_, ?_⟩
  · intro h b z
    have : {ψ : EuclideanSpace ℂ (Fin D) | L.getD (Nat.find (hp ψ)) P0 h b = z}
        = (fun ψ => Nat.find (hp ψ)) ⁻¹' {k | L.getD k P0 h b = z} := rfl
    rw [this]
    exact hidx (MeasurableSet.of_discrete)
  · intro ψ
    rw [hg]
    exact Nat.find_spec (hp ψ)

end QStateSearch.QS4

-- ===== from Solutions/QS4_Sup_wrapS.lean =====
open QStateSearch QStateSearch.QS4

theorem solution {D : ℕ} {W : Type} [Fintype W] [DecidableEq W] (V : Verifier D W) :
    Continuous (fun ψ : EuclideanSpace ℂ (Fin D) => ⨆ P : Prover, |AccW V (refl ψ) P - AccW V 1 P|) ∧
    Continuous (fun ψ : EuclideanSpace ℂ (Fin D) => val V (refl ψ)) ∧
    (∀ ψ : EuclideanSpace ℂ (Fin D), ‖ψ‖ = 1 →
      0 ≤ ⨆ P : Prover, |AccW V (refl ψ) P - AccW V 1 P| ∧
      ⨆ P : Prover, |AccW V (refl ψ) P - AccW V 1 P| ≤ 1) :=
  sup_regular_proof V
