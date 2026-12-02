-- Prove2me | solution 1 for SymCircMM.corollary_4_9_multiplicity_free
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T01:04:38.889841+00:00
-- url     : https://prove2.me/submissions/aaca3dac-7ade-4b5d-8384-0a4aff66df52
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_4a.hex_55.Def_SymCircMM_Circuit_IsGSymmetric
import Definitions.hex_d6.hex_3d.Def_SymCircMM_permRep
import Theorems.hex_09.hex_10.Thm_SymCircMM_theorem_3_5_lower_bound

section
set_option autoImplicit false

namespace SymCircMM.Dev.C49

theorem sum_finrank {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    {r : ℕ} (V : Fin r → Submodule F (ι → F))
    (hi : iSupIndep V) (hs : (⨆ s, V s) = ⊤) :
    ∑ s, Module.finrank F (V s) = Fintype.card ι := by
  have h : DirectSum.IsInternal V :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top V).2 ⟨hi, hs⟩
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap V) h
  have := e.finrank_eq
  rw [Module.finrank_directSum, Module.finrank_pi_fintype] at this
  simpa using this


/-- Gate type of the naive circuit. -/
abbrev Gam (ι : Type) : Type := MMVar ι ⊕ (ι × ι × ι) ⊕ (ι × ι)

section naive
variable {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]

def lab : Gam ι → GateLabel (MMVar ι) F
  | Sum.inl v => GateLabel.input v
  | Sum.inr (Sum.inl _) => GateLabel.mul
  | Sum.inr (Sum.inr _) => GateLabel.add

def wr : Gam ι → Gam ι → ℕ
  | Sum.inl _, _ => 0
  | Sum.inr (Sum.inl (i, j, l)), c =>
      (if c = Sum.inl (Sum.inl (i, j)) then 1 else 0) +
      (if c = Sum.inl (Sum.inr (j, l)) then 1 else 0)
  | Sum.inr (Sum.inr (i, l)), c =>
      match c with
      | Sum.inr (Sum.inl (i', _, l')) => if i' = i ∧ l' = l then 1 else 0
      | _ => 0

def rk : Gam ι → ℕ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 2

def naive : Circuit F (MMVar ι) (Gam ι) where
  label := lab
  wire := wr
  acyclic := by
    refine ⟨rk, ?_⟩
    intro g c h
    rcases g with v | ⟨i, j, l⟩ | ⟨i, l⟩
    · simp [wr] at h
    · rcases c with v | ⟨i', j', l'⟩ | ⟨i', l'⟩ <;> simp [wr, rk] at h ⊢
    · rcases c with v | ⟨i', j', l'⟩ | ⟨i', l'⟩ <;> simp [wr, rk] at h ⊢
  leaf_no_child := by
    intro g hg c
    rcases g with v | ⟨i, j, l⟩ | ⟨i, l⟩
    · rfl
    · simp [lab, GateLabel.isLeaf] at hg
    · simp [lab, GateLabel.isLeaf] at hg
  internal_has_child := by
    intro g hg
    rcases g with v | ⟨i, j, l⟩ | ⟨i, l⟩
    · simp [lab, GateLabel.isLeaf] at hg
    · exact ⟨Sum.inl (Sum.inl (i, j)), by simp [wr]⟩
    · exact ⟨Sum.inr (Sum.inl (i, i, l)), by simp [wr]⟩

theorem wsum_mul (i j l : ι) : ∑ c, wr (Sum.inr (Sum.inl (i, j, l))) c = 2 := by
  simp [wr, Finset.sum_add_distrib, Finset.sum_ite_eq']

theorem wsum_add (i l : ι) : ∑ c, wr (Sum.inr (Sum.inr (i, l))) c = Fintype.card ι := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, wr, ite_and, Finset.sum_const_zero,
    zero_add, add_zero]
  simp [Finset.sum_ite_eq']

theorem naive_size : (naive (F := F) (ι := ι)).size = 3 * Fintype.card ι ^ 3 := by
  have h1 : ∀ v : MMVar ι, ∑ c, wr (Sum.inl v) c = 0 := by simp [wr]
  have h2 : ∀ t : ι × ι × ι, ∑ c, wr (Sum.inr (Sum.inl t)) c = 2 := fun t => wsum_mul t.1 t.2.1 t.2.2
  have h3 : ∀ t : ι × ι, ∑ c, wr (Sum.inr (Sum.inr t)) c = Fintype.card ι := fun t => wsum_add t.1 t.2
  unfold Circuit.size
  show ∑ g : Gam ι, ∑ c, wr g c = _
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type (fun a : (ι × ι × ι) ⊕ (ι × ι) => ∑ c, wr (Sum.inr a) c)]
  simp only [h1, h2, h3, Finset.sum_const, Finset.card_univ, Fintype.card_prod, smul_eq_mul,
    Finset.sum_const_zero, zero_add]
  ring

theorem naive_val_inl (v : MMVar ι) : (naive (F := F)).val (Sum.inl v) = MvPolynomial.X v := by
  rw [Circuit.val_eq]; rfl

theorem naive_val_mul (i j l : ι) :
    (naive (F := F)).val (Sum.inr (Sum.inl (i, j, l))) =
      MvPolynomial.X (Sum.inl (i, j)) * MvPolynomial.X (Sum.inr (j, l)) := by
  rw [Circuit.val_eq]
  show ∏ c, (naive (F := F)).val c ^ wr (Sum.inr (Sum.inl (i, j, l))) c = _
  simp only [wr, pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero,
    Finset.prod_ite_eq', Finset.mem_univ, if_true, naive_val_inl]

theorem naive_val_add (i l : ι) :
    (naive (F := F)).val (Sum.inr (Sum.inr (i, l))) = mmEntry F i l := by
  rw [Circuit.val_eq]
  show ∑ c, ((wr (Sum.inr (Sum.inr (i, l))) c : ℕ) : MvPolynomial (MMVar ι) F) * _ = _
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, wr, naive_val_mul, mmEntry, ite_and]

def phi (σ : Equiv.Perm ι) : Equiv.Perm (Gam ι) :=
  Equiv.sumCongr (mmAct σ)
    (Equiv.sumCongr (Equiv.prodCongr (Equiv.refl ι) (Equiv.prodCongr σ (Equiv.refl ι)))
      (Equiv.refl _))

theorem naive_sym (σ : Equiv.Perm ι) :
    (naive (F := F) (ι := ι)).Extends (mmAct σ) (phi σ) ∧ ∀ i l : ι, phi σ (Sum.inr (Sum.inr (i, l))) = Sum.inr (Sum.inr (i, l)) := by
  refine ⟨⟨?_, ?_⟩, fun i l => rfl⟩
  · intro g c
    show wr (phi σ g) (phi σ c) = wr g c
    rcases g with v | ⟨i, j, l⟩ | ⟨i, l⟩
    · rfl
    · rcases c with v | ⟨i', j', l'⟩ | ⟨i', l'⟩
      · rcases v with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [wr, phi, mmAct]
      · simp [wr, phi]
      · simp [wr, phi]
    · rcases c with v | ⟨i', j', l'⟩ | ⟨i', l'⟩
      · simp [wr, phi]
      · simp [wr, phi]
      · simp [wr, phi]
  · intro g
    show lab (phi σ g) = (lab g).map (mmAct σ)
    rcases g with v | ⟨i, j, l⟩ | ⟨i, l⟩ <;> simp [lab, phi, GateLabel.map]

theorem naive_inputsDistinct : (naive (F := F) (ι := ι)).InputsDistinct := by
  intro g g' hg h
  rcases g with v | t | t <;> rcases g' with v' | t' | t' <;>
    simp [naive, lab, GateLabel.isLeaf] at hg h ⊢
  exact h

end naive

end SymCircMM.Dev.C49

namespace SymCircMM

theorem chk_corollary_4_9_multiplicity_free {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    (G : Subgroup (Equiv.Perm ι)) (hG : (Nat.card G : F) ≠ 0)
    (hmf : ∃ (r : ℕ) (W : Fin r → Subrepresentation (permRep F G)),
      (∀ s, (W s).toRepresentation.IsIrreducible) ∧
      (∀ s t, s ≠ t → IsEmpty ((W s).toRepresentation.Equiv (W t).toRepresentation)) ∧
      iSupIndep (fun s => (W s).toSubmodule) ∧ (⨆ s, (W s).toSubmodule) = ⊤) :
    (∀ {γ : Type} [Fintype γ] (C : Circuit F (MMVar ι) γ), C.IsGSymmetric G → C.ComputesMM →
        Fintype.card ι ^ 3 ≤ 2 * C.size) ∧
    (∃ (γ : Type) (_ : Fintype γ) (C : Circuit F (MMVar ι) γ) (out : ι × ι → γ),
        C.IsGSymmetricStrict G out ∧ C.ComputesMMAt out ∧ C.size ≤ 3 * Fintype.card ι ^ 3) := by
  refine ⟨?_, ?_⟩
  · intro γ _ C hsym hmm
    obtain ⟨r, W, hW, hWW, hi, hs⟩ := hmf
    have h35 := theorem_3_5_lower_bound G hG W hW hWW C hsym hmm
    rw [Dev.C49.sum_finrank (fun s => (W s).toSubmodule) hi hs] at h35
    simpa [pow_succ] using h35
  · refine ⟨Dev.C49.Gam ι, inferInstance, Dev.C49.naive (F := F), fun p => Sum.inr (Sum.inr p), ?_, ?_, ?_⟩
    · refine ⟨Dev.C49.naive_inputsDistinct (F := F), fun σ _ => ⟨Dev.C49.phi σ, ?_, ?_⟩⟩
      · exact (Dev.C49.naive_sym (F := F) σ).1
      · rintro ⟨i, l⟩
        exact (Dev.C49.naive_sym (F := F) σ).2 i l
    · intro a b
      exact Dev.C49.naive_val_add (F := F) a b
    · exact (Dev.C49.naive_size (F := F) (ι := ι)).le

end SymCircMM
end

theorem solution : type_of% @SymCircMM.chk_corollary_4_9_multiplicity_free := @SymCircMM.chk_corollary_4_9_multiplicity_free
