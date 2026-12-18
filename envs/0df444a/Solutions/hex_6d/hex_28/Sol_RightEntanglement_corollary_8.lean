-- Prove2me | solution 1 for RightEntanglement.corollary_8
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:59:13.106989+00:00
-- url     : https://prove2.me/submissions/5809f2d1-b903-4dcd-8dd4-2b2b5d703f13

import Theorems.hex_90.hex_bc.Thm_RightEntanglement_proposition_1
import Theorems.hex_d3.hex_f4.Thm_RightEntanglement_corollary_7
import Theorems.hex_01.hex_19.Thm_RightEntanglement_theorem_6
import Theorems.hex_7f.hex_ca.Thm_RightEntanglement_lemma_5
import Theorems.hex_71.hex_fb.Thm_RightEntanglement_sec_2_3_confusability_graph
import Theorems.hex_2f.hex_db.Thm_RightEntanglement_corollary_4
import Definitions.hex_b0.hex_02.Def_RightEntanglement_FMS
import Definitions.hex_cd.hex_74.Def_RightEntanglement_ZeroError

open scoped ComplexOrder Matrix Kronecker

namespace RightEntanglement
namespace W56E

lemma kron_sum {ι κ α β : Type*} [Fintype α] [Fintype β] (E : α → Matrix ι ι ℂ)
    (F : β → Matrix κ κ ℂ) : (∑ a, E a) ⊗ₖ (∑ b, F b) = ∑ a, ∑ b, E a ⊗ₖ F b := by
  ext p q
  simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

lemma corr_sum {ιA ιB α β : Type} [Fintype ιA] [Fintype ιB] [Fintype α] [Fintype β]
    (ψ : ιA × ιB → ℂ) (E : α → Matrix ιA ιA ℂ) (F : β → Matrix ιB ιB ℂ) :
    ∑ a, ∑ b, corr ψ (E a) (F b) = corr ψ (∑ a, E a) (∑ b, F b) := by
  unfold corr
  rw [kron_sum, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]

lemma corr_nonneg {ιA ιB : Type} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]
    (ψ : ιA × ιB → ℂ) {M : Matrix ιA ιA ℂ} {N : Matrix ιB ιB ℂ} (hM : M.PosSemidef)
    (hN : N.PosSemidef) : 0 ≤ corr ψ M N := by
  have := (hM.kronecker hN).dotProduct_mulVec_nonneg ψ
  exact (Complex.nonneg_iff.mp this).1

lemma corr_one {ιA ιB : Type} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]
    (ψ : ιA × ιB → ℂ) (hψ : IsUnitVec ψ) : corr ψ 1 1 = 1 := by
  unfold corr
  rw [Matrix.one_kronecker_one, Matrix.one_mulVec]
  unfold IsUnitVec at hψ
  rw [← hψ, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.sq_norm, Complex.normSq_apply]
  ring

lemma winProb_le_one {X Y A B ιA ιB : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]
    (G : Game X Y A B) (hG : G.Valid) (S : Strategy ιA ιB X Y A B) : winProb G S ≤ 1 := by
  unfold winProb winProbOf
  calc ∑ x, ∑ y, G.π x y * ∑ a, ∑ b,
        (if G.V x y a b then corr S.ψ (S.E x a) (S.F y b) else 0)
      ≤ ∑ x, ∑ y, G.π x y * ∑ a, ∑ b, corr S.ψ (S.E x a) (S.F y b) := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (hG.1 x y).le
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        split_ifs
        · exact le_rfl
        · exact corr_nonneg _ ((S.E_povm x).1 a) ((S.F_povm y).1 b)
    _ = 1 := by
        simp_rw [corr_sum, (S.E_povm _).2, (S.F_povm _).2, corr_one S.ψ S.ψ_unit, mul_one]
        exact hG.2

lemma corr_reindex {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (ψ : κ × κ → ℂ)
    (M N : Matrix κ κ ℂ) :
    corr (fun p : ι × ι => ψ (e p.1, e p.2)) (M.submatrix e e) (N.submatrix e e) =
      corr ψ M N := by
  unfold corr
  congr 1
  simp only [dotProduct, Matrix.mulVec, Matrix.kroneckerMap_apply, Matrix.submatrix_apply,
    Pi.star_apply]
  refine Fintype.sum_equiv (e.prodCongr e) _ _ fun x => ?_
  simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd]
  congr 1
  exact Fintype.sum_equiv (e.prodCongr e) _ _ fun y => rfl

lemma card_HF : Fintype.card HF = 5 := rfl

noncomputable def eHF : Fin 5 ≃ HF := (Fintype.equivFinOfCardEq card_HF).symm

lemma povm_reindex {ι κ α : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [Fintype α] (e : ι ≃ κ) {M : α → Matrix κ κ ℂ} (hM : IsPOVM M) :
    IsPOVM (fun a => (M a).submatrix e e) := by
  refine ⟨fun a => (hM.1 a).submatrix e, ?_⟩
  have : ∑ a, (M a).submatrix e e = (∑ a, M a).submatrix e e := by
    ext i j; simp [Matrix.sum_apply]
  rw [this, hM.2, Matrix.submatrix_one_equiv]

/-- the five-dimensional perfect strategy on `ℂ^5 ⊗ ℂ^5` -/
noncomputable def S5 : Strategy (Fin 5) (Fin 5) QA QB (Fin 5) (Fin 5) where
  ψ := fun p => psiFMS (eHF p.1, eHF p.2)
  ψ_unit := by
    have h := proposition_1.1
    unfold IsUnitVec at h ⊢
    rw [← h]
    exact Fintype.sum_equiv (eHF.prodCongr eHF) _ _ fun x => rfl
  E := fun q a => (idealM q a).submatrix eHF eHF
  E_povm := fun q => povm_reindex eHF (proposition_1.2.1 q)
  F := fun r b => (conjEff (idealN r b)).submatrix eHF eHF
  F_povm := fun r => povm_reindex eHF (proposition_1.2.2.1 r)

lemma winProb_S5 : winProb gFMS S5 = 1 := by
  rw [← proposition_1.2.2.2]
  unfold winProb winProbOf
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · exact corr_reindex eHF psiFMS _ _
  · rfl

theorem entangledValue_fms : entangledValue gFMS = 1 := by
  have hval : gFMS.Valid := by
    refine ⟨fun _ _ => by norm_num [gFMS], ?_⟩
    have hA : Fintype.card QA = 5 := rfl
    have hB : Fintype.card QB = 5 := rfl
    simp only [gFMS, Finset.sum_const, Finset.card_univ, hA, hB, nsmul_eq_mul]
    norm_num
  apply IsGreatest.csSup_eq
  refine ⟨⟨5, 5, S5, winProb_S5⟩, ?_⟩
  rintro _ ⟨dA, dB, S, rfl⟩
  exact winProb_le_one gFMS hval S

end W56E
end RightEntanglement

namespace RightEntanglement
namespace W56Z

open scoped ComplexOrder Matrix

/-- transport of a code along a relabelling of the shared state's basis -/
lemma codeUsing_reindex {V : Type} [Fintype V] (H : SimpleGraph V) (M : ℕ) {ι κ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (χ : κ × κ → ℂ)
    (h : CodeUsing H M (fun p : ι × ι => χ (e p.1, e p.2))) : CodeUsing H M χ := by
  obtain ⟨β, hρ, htr, hpsd, hsum, horth⟩ := h
  have hred : reducedB (fun p : ι × ι => χ (e p.1, e p.2)) = (reducedB χ).submatrix e e := by
    unfold reducedB coeffMat
    rw [← Matrix.submatrix_mul_equiv _ _ e e e]
    rfl
  refine ⟨fun i v => (β i v).submatrix e.symm e.symm, ?_, ?_, fun i v => (hpsd i v).submatrix _,
    fun i => ?_, fun i j v w hij hvw => ?_⟩
  · have := hρ.submatrix e.symm.injective
    rwa [hred, Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] at this
  · rw [← htr, hred]
    simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
    exact (Equiv.sum_comp e (fun k => reducedB χ k k)).symm
  · have : ∑ v, (β i v).submatrix e.symm e.symm = (∑ v, β i v).submatrix e.symm e.symm := by
      ext a b; simp [Matrix.sum_apply]
    rw [this, hsum i, hred, Matrix.submatrix_submatrix, Equiv.self_comp_symm,
      Matrix.submatrix_id_id]
  · rw [Matrix.submatrix_mul_equiv _ _ _ e.symm _, ← horth i j v w hij hvw]
    simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
    exact (Equiv.sum_comp e.symm (fun k => (β i v * β j w) k k))


lemma card_Q : Fintype.card (QA ⊕ QB) = 10 := rfl

noncomputable def eQ : QA ⊕ QB ≃ Fin 10 := Fintype.equivFinOfCardEq card_Q

noncomputable def partQ : QA × Fin 5 ⊕ QB × Fin 5 → Fin 10
  | .inl (x, _) => eQ (.inl x)
  | .inr (y, _) => eQ (.inr y)

lemma partQ_clique : ∀ v w, partQ v = partQ w → v ≠ w → (gameGraph gFMS).Adj v w := by
  intro v w h hvw
  rw [gameGraph, SimpleGraph.fromRel_adj]
  refine ⟨hvw, Or.inl ?_⟩
  rcases v with ⟨x, a⟩ | ⟨y, b⟩ <;> rcases w with ⟨x', a'⟩ | ⟨y', b'⟩
  · have hx : x = x' := Sum.inl_injective (eQ.injective h)
    subst hx
    exact ⟨rfl, fun ha => hvw (by rw [ha])⟩
  · exact absurd (eQ.injective h) (by simp)
  · exact absurd (eQ.injective h) (by simp)
  · have hy : y = y' := Sum.inr_injective (eQ.injective h)
    subst hy
    exact ⟨rfl, fun hb => hvw (by rw [hb])⟩

lemma alphaStarME_le_ten : alphaStarME (gameGraph gFMS) ≤ 10 := by
  unfold alphaStarME
  by_cases hne : {M : ℕ | ∃ (n : ℕ) (β : Fin M → QA × Fin 5 ⊕ QB × Fin 5 → Matrix (Fin n) (Fin n) ℂ),
      IsCode (gameGraph gFMS) ((n : ℂ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ)) β}.Nonempty
  · refine csSup_le hne ?_
    rintro M ⟨n, β, hc⟩
    exact (lemma_5 (gameGraph gFMS) 10 partQ partQ_clique _ β hc).1
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, csSup_empty]; exact Nat.zero_le _

/-- the Schmidt coefficients of `psiFMS` along `eHF` -/
noncomputable def lamF (i : Fin 5) : ℝ := if W56E.eHF i = none then 1 / 3 else Real.sqrt 2 / 3

lemma lamF_pos (i : Fin 5) : 0 < lamF i := by
  unfold lamF; split_ifs <;> positivity

lemma sum_HF (f : HF → ℝ) : ∑ i : Fin 5, f (W56E.eHF i) = f none + 4 * f (some (0, 0)) +
    (f (some (0, 1)) - f (some (0, 0))) + (f (some (1, 0)) - f (some (0, 0))) +
    (f (some (1, 1)) - f (some (0, 0))) := by
  rw [Equiv.sum_comp W56E.eHF f, Fintype.sum_option, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fin.sum_univ_two, Fin.sum_univ_two]
  ring

lemma lamF_norm : ∑ r, lamF r ^ 2 = 1 := by
  have h := sum_HF (fun h => (if h = none then (1:ℝ) / 3 else Real.sqrt 2 / 3) ^ 2)
  simp only [lamF] at h ⊢
  rw [h]
  simp only [reduceCtorEq, if_true, if_false, sub_self, add_zero]
  rw [div_pow, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

lemma lamF_sum : ∑ r, lamF r = (1 + 4 * Real.sqrt 2) / 3 := by
  have h := sum_HF (fun h => if h = none then (1:ℝ) / 3 else Real.sqrt 2 / 3)
  simp only [lamF] at h ⊢
  rw [h]
  simp only [reduceCtorEq, if_true, if_false, sub_self, add_zero]
  ring

lemma psiD_lamF : psiD lamF = W56E.S5.ψ := by
  funext p
  obtain ⟨i, j⟩ := p
  simp only [psiD, W56E.S5, lamF]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    rcases h : W56E.eHF i with _ | u
    · simp [psiFMS]
    · simp [psiFMS]
  · rw [if_neg hij]
    have hne : W56E.eHF i ≠ W56E.eHF j := fun h => hij (W56E.eHF.injective h)
    rcases hi : W56E.eHF i with _ | u <;> rcases hj : W56E.eHF j with _ | u'
    · exact absurd (hi.trans hj.symm) hne
    · simp [psiFMS]
    · simp [psiFMS]
    · have : u ≠ u' := fun h => hne (by rw [hi, hj, h])
      simp [psiFMS, this]

lemma sqrt_ratio (a S : ℝ) (ha : 0 ≤ a) :
    Real.sqrt (a / 3) / Real.sqrt (S / 3) = Real.sqrt a / Real.sqrt S := by
  rw [Real.sqrt_div ha, Real.sqrt_div' S (by norm_num : (0:ℝ) ≤ 3)]
  have : Real.sqrt 3 ≠ 0 := by positivity
  field_simp

lemma sqrt_sqrt_two : Real.sqrt (Real.sqrt 2) = (2:ℝ) ^ ((1:ℝ) / 4) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

lemma chiD_lamF : chiD lamF = fun p : Fin 5 × Fin 5 => chiFMS (W56E.eHF p.1, W56E.eHF p.2) := by
  funext p
  obtain ⟨i, j⟩ := p
  simp only [chiD, lamF_sum]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    unfold lamF
    rcases h : W56E.eHF i with _ | u
    · simp only [if_true, chiFMS]
      congr 1
      rw [sqrt_ratio 1 _ (by norm_num), Real.sqrt_one]
    · simp only [reduceCtorEq, if_false, chiFMS, if_true]
      congr 1
      rw [sqrt_ratio _ _ (by positivity), sqrt_sqrt_two]
  · rw [if_neg hij]
    have hne : W56E.eHF i ≠ W56E.eHF j := fun h => hij (W56E.eHF.injective h)
    rcases hi : W56E.eHF i with _ | u <;> rcases hj : W56E.eHF j with _ | u'
    · exact absurd (hi.trans hj.symm) hne
    · simp [chiFMS]
    · simp [chiFMS]
    · have : u ≠ u' := fun h => hne (by rw [hi, hj, h])
      simp [chiFMS, this]

end W56Z
end RightEntanglement

open RightEntanglement

theorem solution :
    Fintype.card (QA × Fin 5 ⊕ QB × Fin 5) = 50 ∧
      (∃ (O : Type) (_ : Fintype O) (N : Channel (QA × Fin 5 ⊕ QB × Fin 5) O),
        confusabilityGraph N = gameGraph gFMS) ∧
      alphaStar (gameGraph gFMS) = 10 ∧ alphaStarME (gameGraph gFMS) ≤ 9 ∧
      CodeUsing (gameGraph gFMS) 10 chiFMS := by
  have hval : gFMS.Valid := by
    refine ⟨fun _ _ => by norm_num [gFMS], ?_⟩
    have hA : Fintype.card QA = 5 := rfl
    have hB : Fintype.card QB = 5 := rfl
    simp only [gFMS, Finset.sum_const, Finset.card_univ, hA, hB, nsmul_eq_mul]
    norm_num
  have hq : Fintype.card QA + Fintype.card QB = 10 := rfl
  refine ⟨rfl, sec_2_3_confusability_graph _ (gameGraph gFMS), ?_, ?_, ?_⟩
  · have := (corollary_7 gFMS hval).1.mpr ⟨5, 5, W56E.S5, W56E.winProb_S5⟩
    rwa [hq] at this
  · have hne : alphaStarME (gameGraph gFMS) ≠ 10 := by
      intro h
      obtain ⟨dA, dB, S, hME, hw⟩ := (corollary_7 gFMS hval).2.mp (by rw [h, hq])
      exact absurd hw (corollary_4.1 dA dB S hME).ne
    have := W56Z.alphaStarME_le_ten
    omega
  · have h6 := (theorem_6 gFMS hval 5 W56Z.lamF W56Z.lamF_pos W56Z.lamF_norm).1.mp
      ⟨W56E.S5.E, W56E.S5.F, W56E.S5.E_povm, W56E.S5.F_povm, by
        rw [W56Z.psiD_lamF]; exact W56E.winProb_S5⟩
    rw [hq, W56Z.chiD_lamF] at h6
    exact W56Z.codeUsing_reindex _ _ W56E.eHF chiFMS h6
