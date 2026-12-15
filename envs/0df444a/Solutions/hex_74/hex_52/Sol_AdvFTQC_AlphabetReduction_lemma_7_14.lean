-- Prove2me | solution 1 for AdvFTQC.AlphabetReduction.lemma_7_14
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:12:28.791073+00:00
-- url     : https://prove2.me/submissions/082aba93-9be4-4169-aaad-01f149d70d4c

import Mathlib
import Definitions.hex_4f.hex_94.Def_AdvFTQC_AlphabetReduction_Concatenation

open scoped BigOperators Matrix
open AdvFTQC.AlphabetReduction

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable def dotB (R : Type) [Field R] (V : Type) [Fintype V] : LinearMap.BilinForm R (V → R) :=
  LinearMap.mk₂ R (fun x y => x ⬝ᵥ y) (fun a b c => add_dotProduct a b c)
    (fun r a b => smul_dotProduct r a b) (fun a b c => dotProduct_add a b c)
    (fun r a b => dotProduct_smul r a b)

theorem dotB_nondeg (R : Type) [Field R] (V : Type) [Fintype V] : (dotB R V).Nondegenerate := by
  constructor
  · intro x hx
    exact dotProduct_eq_zero x hx
  · intro y hy
    exact dotProduct_eq_zero y (fun w => by rw [dotProduct_comm]; exact hy w)

theorem dual_dual {R : Type} [Field R] [Fintype R] [DecidableEq R] {V : Type} [Fintype V] [DecidableEq V]
    (U : Submodule R (V → R)) : dual (dual U) = U := by
  have hrefl : (dotB R V).IsRefl := fun x y h => by
    change y ⬝ᵥ x = 0; rw [dotProduct_comm]; exact h
  have h1 : ∀ U : Submodule R (V → R), dual U = (dotB R V).orthogonal U := by
    intro U; ext x
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    constructor
    · intro h n hn; change n ⬝ᵥ x = 0; rw [dotProduct_comm]; exact h n hn
    · intro h n hn; have := h n hn; change n ⬝ᵥ x = 0 at this; rw [dotProduct_comm]; exact this
  rw [h1, h1, LinearMap.BilinForm.orthogonal_orthogonal (dotB_nondeg R V) hrefl]

theorem hamming_prod {R : Type} [Field R] [DecidableEq R] {V V' : Type} [Fintype V] [Fintype V']
    (c : V' × V → R) : hammingNorm c = ∑ v', hammingNorm (fun v => c (v', v)) := by
  classical
  simp only [hammingNorm, Finset.card_filter]
  rw [Fintype.sum_prod_type]

theorem weight_bound {R R' : Type} [Field R] [DecidableEq R] [Field R'] [DecidableEq R']
    {V V' : Type} [Fintype V] [Fintype V']
    (c : V' × V → R) (w : V' → R') (d d' : ℕ∞) (h1 : d' ≤ hammingNorm w)
    (h2 : ∀ v', w v' ≠ 0 → d ≤ hammingNorm (fun v => c (v', v))) :
    d * d' ≤ hammingNorm c := by
  classical
  rw [hamming_prod]
  calc d * d' ≤ d * (hammingNorm w : ℕ∞) := mul_le_mul_right h1 d
    _ = ∑ v' ∈ Finset.univ.filter (fun v' => w v' ≠ 0), d := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl
    _ ≤ ∑ v' ∈ Finset.univ.filter (fun v' => w v' ≠ 0), (hammingNorm (fun v => c (v', v)) : ℕ∞) :=
        Finset.sum_le_sum (fun v' hv' => h2 v' (Finset.mem_filter.mp hv').2)
    _ ≤ ∑ v', (hammingNorm (fun v => c (v', v)) : ℕ∞) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = _ := by push_cast; rfl

section
variable {R : Type} [Field R] [Fintype R] [DecidableEq R] {V K : Type} [Fintype V] [DecidableEq V]
  [Fintype K] [DecidableEq K]

theorem enc_mem (D : EncodedCode R V K Empty) (hns : D.toCSSCode.IsNonSubsystem)
    (henc : D.IsCSSEncoding) (z : (K ⊕ Empty) → R) : D.enc z ∈ D.CZ := by
  have h : D.encQ z ∈ LinearMap.range D.encQ := ⟨z, rfl⟩
  rw [henc.2.1] at h
  obtain ⟨t, ht, hte⟩ := h
  have hsup : D.CZ ⊔ dual D.CX = D.CZ := sup_eq_left.mpr hns
  have ht' : t ∈ D.CZ := by
    have ht2 : t ∈ D.CZ ⊔ dual D.CX := ht
    rwa [hsup] at ht2
  have h2 : D.enc z - t ∈ D.stab := by
    have h3 : D.stab.mkQ (D.enc z) = D.stab.mkQ t := hte.symm
    rw [← sub_eq_zero, ← map_sub] at h3
    exact (Submodule.Quotient.mk_eq_zero _).mp h3
  have h4 : D.enc z - t ∈ D.CZ := h2.1
  have h3 := D.CZ.add_mem h4 ht'
  simpa using h3

theorem enc_inj (D : EncodedCode R V K Empty) (henc : D.IsCSSEncoding) (z : (K ⊕ Empty) → R)
    (h : D.enc z ∈ D.stab) : z = 0 := by
  apply henc.1
  have : D.stab.mkQ (D.enc z) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr h
  simpa [EncodedCode.encQ] using this

theorem stab_eq (D : EncodedCode R V K Empty) (hns : D.toCSSCode.IsNonSubsystem) :
    D.stab = dual D.CX := inf_eq_right.mpr hns
end

section
variable {F F' : Type} [Field F] [Fintype F] [DecidableEq F] [Field F'] [Fintype F']
    [DecidableEq F'] [Algebra F F'] {V K V' K' : Type} [Fintype V] [DecidableEq V] [Fintype K]
    [DecidableEq K] [Fintype V'] [DecidableEq V'] [Fintype K'] [DecidableEq K']

def encK (C : EncodedCode F V K Empty) : (K → F) →ₗ[F] (V → F) :=
  C.enc ∘ₗ LinearMap.funLeft F F (Sum.elim id Empty.elim)

theorem inner_apply (C : EncodedCode F V K Empty) (φ : (K → F) ≃ₗ[F] F') (w : V' → F') (v' : V')
    (v : V) : concatInner C φ w (v', v) = encK C (φ.symm (w v')) v := rfl

theorem encK_zero (C : EncodedCode F V K Empty) (henc : C.IsCSSEncoding) (y : K → F)
    (h : encK C y ∈ C.stab) : y = 0 := by
  have := enc_inj C henc _ h
  funext k
  have h2 := congrFun this (Sum.inl k)
  simpa [LinearMap.funLeft] using h2

theorem distZ_part (φ : (K → F) ≃ₗ[F] F')
    (C : EncodedCode F V K Empty) (hC : C.toCSSCode.IsNonSubsystem) (hCenc : C.IsCSSEncoding)
    (C' : EncodedCode F' V' K' Empty) (hC' : C'.toCSSCode.IsNonSubsystem)
    (hC'enc : C'.IsCSSEncoding) :
    C.distZ * C'.distZ ≤ (concatCode C C' φ).distZ := by
  refine le_iInf₂ fun c hc => ?_
  obtain ⟨hc1, hc2⟩ := hc
  have hCX : dual (concatCode C C' φ).CX = concatStab C C' φ := dual_dual _
  have hc1' : c ∈ LinearMap.range (concatEnc C C' φ) ⊔ concatStab C C' φ := by
    have : (concatCode C C' φ).CZ ⊔ dual (concatCode C C' φ).CX
        = LinearMap.range (concatEnc C C' φ) ⊔ concatStab C C' φ := by
      rw [hCX]
      show (LinearMap.range _ ⊔ concatStab C C' φ) ⊔ concatStab C C' φ = _
      rw [sup_assoc, sup_idem]
    rw [← this]; exact hc1
  have hc2' : c ∉ concatStab C C' φ := by rw [← hCX]; exact hc2
  obtain ⟨_, ⟨x, rfl⟩, t, ht, rfl⟩ := Submodule.mem_sup.mp hc1'
  obtain ⟨_, ⟨s', hs', rfl⟩, _, ⟨s, hs, rfl⟩, rfl⟩ := Submodule.mem_sup.mp ht
  have hs'' : s' ∈ C'.stab := hs'
  obtain ⟨w, hw⟩ : ∃ w, w = C'.enc (concatInLin φ x) + s' := ⟨_, rfl⟩
  have hcw : concatEnc C C' φ x + (concatInner C φ s' + uncurryLin s)
      = concatInner C φ w + uncurryLin s := by
    rw [hw, map_add, add_assoc]; rfl
  rw [hcw] at hc2' ⊢
  have hwZ : w ∈ C'.CZ := by
    rw [hw]; exact C'.CZ.add_mem (enc_mem C' hC' hC'enc _) hs''.1
  have hwS : w ∉ C'.stab := by
    intro h
    apply hc2'
    refine Submodule.add_mem _ (Submodule.mem_sup_left ⟨w, h, rfl⟩)
      (Submodule.mem_sup_right ⟨s, hs, rfl⟩)
  have hwX : w ∉ dual C'.CX := fun h => hwS ⟨hwZ, h⟩
  have h1 : C'.distZ ≤ hammingNorm w :=
    iInf₂_le w ⟨Submodule.mem_sup_left hwZ, hwX⟩
  refine weight_bound _ w _ _ h1 ?_
  intro v' hv'
  have hblock : (fun v => (concatInner C φ w + uncurryLin s) (v', v))
      = encK C (φ.symm (w v')) + s v' := by
    funext v; rfl
  rw [hblock]
  have hsv : s v' ∈ C.stab := hs v' (Set.mem_univ _)
  have hbZ : encK C (φ.symm (w v')) + s v' ∈ C.CZ :=
    C.CZ.add_mem (enc_mem C hC hCenc _) hsv.1
  refine iInf₂_le _ ⟨Submodule.mem_sup_left hbZ, ?_⟩
  intro hX
  have : encK C (φ.symm (w v')) ∈ C.stab := by
    have h3 := C.stab.sub_mem (⟨hbZ, hX⟩ : _ ∈ C.stab) hsv
    simpa using h3
  have h4 := encK_zero C hCenc _ this
  exact hv' (by simpa using h4)
end

section
variable {F F' : Type} [Field F] [Fintype F] [DecidableEq F] [Field F'] [Fintype F']
    [DecidableEq F'] [Algebra F F'] {V K V' K' : Type} [Fintype V] [DecidableEq V] [Fintype K]
    [DecidableEq K] [Fintype V'] [DecidableEq V'] [Fintype K'] [DecidableEq K']

theorem dot_prod (c d : V' × V → F) :
    c ⬝ᵥ d = ∑ v', (fun v => c (v', v)) ⬝ᵥ (fun v => d (v', v)) := by
  simp only [dotProduct]
  rw [Fintype.sum_prod_type]

theorem distX_part (φ : (K → F) ≃ₗ[F] F')
    (C : EncodedCode F V K Empty) (hC : C.toCSSCode.IsNonSubsystem) (hCenc : C.IsCSSEncoding)
    (C' : EncodedCode F' V' K' Empty) (hC' : C'.toCSSCode.IsNonSubsystem)
    (hC'enc : C'.IsCSSEncoding) :
    C.distX * C'.distX ≤ (concatCode C C' φ).distX := by
  refine le_iInf₂ fun c hc => ?_
  obtain ⟨hc1, hc2⟩ := hc
  have hle : dual (concatCode C C' φ).CZ ≤ dual (concatStab C C' φ) := by
    intro y hy t ht
    exact hy t (Submodule.mem_sup_right ht)
  have hcW : c ∈ dual (concatStab C C' φ) := by
    have h : (concatCode C C' φ).CX ⊔ dual (concatCode C C' φ).CZ = dual (concatStab C C' φ) :=
      sup_eq_left.mpr hle
    rw [← h]; exact hc1
  -- the trace form
  have : FiniteDimensional F F' := Module.Finite.of_finite
  have hnd : (Algebra.traceForm F F').Nondegenerate := traceForm_nondegenerate F F'
  let μ : V' → Module.Dual F F' := fun v' =>
    (dotB F V (fun v => c (v', v))) ∘ₗ encK C ∘ₗ φ.symm.toLinearMap
  have hμ : ∀ v' x, μ v' x = (fun v => c (v', v)) ⬝ᵥ encK C (φ.symm x) := fun _ _ => rfl
  let a : V' → F' := fun v' => ((Algebra.traceForm F F').toDual hnd).symm (μ v')
  have ha : ∀ v' x, Algebra.trace F F' (a v' * x) = μ v' x := by
    intro v' x
    rw [← Algebra.traceForm_apply]
    exact LinearMap.BilinForm.apply_toDual_symm_apply (μ v') x
  have key : ∀ w : V' → F', c ⬝ᵥ concatInner C φ w = Algebra.trace F F' (a ⬝ᵥ w) := by
    intro w
    rw [dot_prod]
    simp only [dotProduct, map_sum, ha, hμ]
    rfl
  -- a ∈ CX'
  have haS : a ∈ dual C'.stab := by
    intro w hw
    have h0 : ∀ t : F', Algebra.trace F F' (a ⬝ᵥ (t • w)) = 0 := by
      intro t
      rw [← key]
      exact hcW _ (Submodule.mem_sup_left ⟨t • w, C'.stab.smul_mem t hw, rfl⟩)
    by_contra hne
    have h1 := h0 ((a ⬝ᵥ w)⁻¹)
    rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hne] at h1
    have h2 : ∀ t : F', Algebra.trace F F' t = 0 := by
      intro t
      have h3 := h0 ((a ⬝ᵥ w)⁻¹ * t)
      rwa [dotProduct_smul, smul_eq_mul, mul_assoc, mul_comm t, ← mul_assoc, inv_mul_cancel₀ hne,
        one_mul] at h3
    have h4 := hnd.1 1 (fun y => by rw [Algebra.traceForm_apply]; exact h2 _)
    exact one_ne_zero h4
  have haX : a ∈ C'.CX := by
    rw [stab_eq C' hC', dual_dual] at haS; exact haS
  -- a ∉ dual CZ'
  have haZ : a ∉ dual C'.CZ := by
    intro h
    apply hc2
    intro z hz
    obtain ⟨_, ⟨x, rfl⟩, t, ht, rfl⟩ := Submodule.mem_sup.mp hz
    rw [dotProduct_add, hcW t ht, add_zero]
    have : concatEnc C C' φ x = concatInner C φ (C'.enc (concatInLin φ x)) := rfl
    rw [this, key, h _ (enc_mem C' hC' hC'enc _), map_zero]
  have h1 : C'.distX ≤ hammingNorm a := iInf₂_le a ⟨Submodule.mem_sup_left haX, haZ⟩
  refine weight_bound _ a _ _ h1 ?_
  intro v' hv'
  have hbS : (fun v => c (v', v)) ∈ dual C.stab := by
    intro s hs
    have h := hcW (uncurryLin (Pi.single v' s)) (Submodule.mem_sup_right ⟨Pi.single v' s, ?_, rfl⟩)
    · rw [dot_prod, Finset.sum_eq_single v'] at h
      · simpa [uncurryLin] using h
      · intro b _ hb
        have : (fun v => uncurryLin (R := F) (Pi.single v' s) (b, v)) = 0 := by
          funext v; simp [uncurryLin, Pi.single_eq_of_ne hb]
        rw [this, dotProduct_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _
      by_cases hi : i = v'
      · subst hi; simpa using hs
      · simp [Pi.single_eq_of_ne hi]
  have hbX : (fun v => c (v', v)) ∈ C.CX := by
    rw [stab_eq C hC, dual_dual] at hbS; exact hbS
  refine iInf₂_le _ ⟨Submodule.mem_sup_left hbX, ?_⟩
  intro hZ
  apply hv'
  have hμ0 : μ v' = 0 := by
    ext x
    rw [hμ]
    exact hZ _ (enc_mem C hC hCenc _)
  show ((Algebra.traceForm F F').toDual hnd).symm (μ v') = 0
  rw [hμ0, map_zero]

theorem solution {F F' : Type} [Field F] [Fintype F] [DecidableEq F] [Field F'] [Fintype F']
    [DecidableEq F'] [Algebra F F'] {V K V' K' : Type} [Fintype V] [DecidableEq V] [Fintype K]
    [DecidableEq K] [Fintype V'] [DecidableEq V'] [Fintype K'] [DecidableEq K']
    (κ : ℕ) (hF' : Fintype.card F' = Fintype.card F ^ κ) (hK : Fintype.card K = κ)
    (φ : (K → F) ≃ₗ[F] F')
    (C : EncodedCode F V K Empty) (hC : C.toCSSCode.IsNonSubsystem) (hCenc : C.IsCSSEncoding)
    (C' : EncodedCode F' V' K' Empty) (hC' : C'.toCSSCode.IsNonSubsystem)
    (hC'enc : C'.IsCSSEncoding) :
    C.dist * C'.dist ≤ (concatCode C C' φ).dist := by
  refine le_min ?_ ?_
  · exact le_trans (mul_le_mul' (min_le_left _ _) (min_le_left _ _))
      (distX_part φ C hC hCenc C' hC' hC'enc)
  · exact le_trans (mul_le_mul' (min_le_right _ _) (min_le_right _ _))
      (distZ_part φ C hC hCenc C' hC' hC'enc)
end
