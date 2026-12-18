-- Prove2me | solution 1 for AdvFTQC.Codes.proposition_3_9
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:51:41.038357+00:00
-- url     : https://prove2.me/submissions/68301148-7ca4-4c66-8b78-bd39353f9dcf

import Mathlib
import Definitions.hex_63.hex_78.Def_AdvFTQC_Codes_LinearCode
import Definitions.hex_98.hex_2a.Def_AdvFTQC_Codes_CSSSubsystemCode

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open AdvFTQC.Codes

namespace P39

open PiTensorProduct

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {N : ι → Type*} [∀ i, Fintype (N i)]

lemma dot_tensorVec (a x : ∀ i, N i → F) :
    tensorVec a ⬝ᵥ tensorVec x = ∏ i, (a i ⬝ᵥ x i) := by
  unfold dotProduct tensorVec
  simp only [← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum]
  simp

lemma mem_dual_tensorCode (X : ∀ i, Submodule F (N i → F)) (v : (∀ i, N i) → F) :
    v ∈ dual (tensorCode X) ↔ ∀ x : ∀ i, N i → F, (∀ i, x i ∈ X i) → v ⬝ᵥ tensorVec x = 0 := by
  constructor
  · intro hv x hx
    exact hv _ (Submodule.subset_span ⟨x, hx, rfl⟩)
  · intro h c hc
    induction hc using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨x, hx, rfl⟩ := hy
      exact h x hx
    | zero => simp
    | add y z _ _ hy hz => rw [dotProduct_add, hy, hz, add_zero]
    | smul r y _ hy => rw [dotProduct_smul, hy, smul_zero]

lemma tensorVec_sub_mem_dual (X : ∀ i, Submodule F (N i → F)) (a a' : ∀ i, N i → F)
    (h : ∀ i, a i - a' i ∈ dual (X i)) :
    tensorVec a - tensorVec a' ∈ dual (tensorCode X) := by
  rw [mem_dual_tensorCode]
  intro x hx
  rw [sub_dotProduct, dot_tensorVec, dot_tensorVec, sub_eq_zero]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  have := h i (x i) (hx i)
  rw [sub_dotProduct, sub_eq_zero] at this
  exact this

/-- `tensorVec` as a multilinear map. -/
noncomputable def tvML : MultilinearMap F (fun i => N i → F) ((∀ i, N i) → F) :=
  MultilinearMap.pi (fun z => (MultilinearMap.mkPiAlgebra F ι F).compLinearMap
    (fun i => LinearMap.proj (R := F) (φ := fun _ : N i => F) (z i)))

lemma tvML_apply (c : ∀ i, N i → F) : tvML (F := F) c = tensorVec c := by
  funext z
  simp [tvML, MultilinearMap.mkPiAlgebra_apply, tensorVec]

/-- Dual families for a nondegenerate pairing. -/
lemma exists_dual_family {M : Type*} [Fintype M] (X : Submodule F (M → F)) (k : ℕ)
    (z : Fin k → (M → F)) (hz : ∀ c : Fin k → F, (∑ a, c a • z a) ∈ dual X → c = 0) :
    ∃ x : Fin k → (M → F), (∀ b, x b ∈ X) ∧ ∀ a b, z a ⬝ᵥ x b = if a = b then 1 else 0 := by
  let Φ : ↥X →ₗ[F] (Fin k → F) :=
    { toFun := fun x a => z a ⬝ᵥ (x : M → F)
      map_add' := by
        intro x y
        funext a
        simp [dotProduct_add]
      map_smul' := by
        intro r x
        funext a
        simp [dotProduct_smul] }
  have hsurj : Function.Surjective Φ := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    obtain ⟨f, hf0, hf⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hne)
      inferInstance
    set c : Fin k → F := fun a => f (fun j => if a = j then 1 else 0) with hc
    have hfy : ∀ y : Fin k → F, f y = ∑ a, y a * c a := by
      intro y
      conv_lhs => rw [pi_eq_sum_univ y]
      rw [map_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [map_smul, smul_eq_mul]
    have hmem : (∑ a, c a • z a) ∈ dual X := by
      intro x hx
      have h1 : f (Φ ⟨x, hx⟩) = 0 := by
        have : f (Φ ⟨x, hx⟩) ∈ (LinearMap.range Φ).map f :=
          Submodule.mem_map_of_mem (LinearMap.mem_range_self Φ _)
        rw [hf] at this
        exact (Submodule.mem_bot F).mp this
      rw [hfy] at h1
      rw [sum_dotProduct]
      simp only [smul_dotProduct, smul_eq_mul]
      rw [← h1]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
      ring
    have hc0 := hz c hmem
    apply hf0
    apply LinearMap.ext
    intro y
    rw [hfy]
    simp [hc0]
  choose x hx using fun b : Fin k => hsurj (Pi.single b 1)
  refine ⟨fun b => (x b : M → F), fun b => (x b).2, ?_⟩
  intro a b
  have := congrFun (hx b) a
  simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk] at this
  rw [this, Pi.single_apply]

section Main

variable (C : ∀ i, CSSCode F (N i))

/-- `(Cⁱ_X)^⊥` inside `Cⁱ_Z`. -/
abbrev Dq (i : ι) : Submodule F ↥(C i).CZ := (dual (C i).CX).comap (C i).CZ.subtype

/-- `C_Z + C_X^⊥` of the product. -/
abbrev Wp : Submodule F ((∀ i, N i) → F) :=
  (CSSCode.subsystemProduct C).CZ ⊔ dual (CSSCode.subsystemProduct C).CX

/-- `C_X^⊥` inside `C_Z + C_X^⊥`. -/
abbrev DWp : Submodule F ↥(Wp C) := (dual (CSSCode.subsystemProduct C).CX).comap (Wp C).subtype

lemma tensorVec_mem_Wp (a : ∀ i, N i → F) (ha : ∀ i, a i ∈ (C i).CZ) : tensorVec a ∈ Wp C :=
  Submodule.mem_sup_left (Submodule.subset_span ⟨a, ha, rfl⟩)

/-- `⊗ᵢ aᵢ` as a multilinear map `∏ᵢ Cⁱ_Z → C_Z + C_X^⊥`. -/
noncomputable def tvW : MultilinearMap F (fun i => ↥(C i).CZ) ↥(Wp C) :=
  (tvML.compLinearMap (fun i => (C i).CZ.subtype)).codRestrict (Wp C) (fun v => by
    rw [MultilinearMap.compLinearMap_apply, tvML_apply]
    exact tensorVec_mem_Wp C _ (fun i => (v i).2))

lemma tvW_apply (v : ∀ i, ↥(C i).CZ) :
    ((tvW C v : ↥(Wp C)) : (∀ i, N i) → F) = tensorVec (fun i => (v i : N i → F)) := by
  simp [tvW, tvML_apply]

/-- A linear section of `Cⁱ_Z → Cⁱ_Z/(Cⁱ_X)^⊥`. -/
noncomputable def sec (i : ι) : (↥(C i).CZ ⧸ Dq C i) →ₗ[F] ↥(C i).CZ :=
  Classical.choose ((Dq C i).mkQ.exists_rightInverse_of_surjective (Submodule.range_mkQ _))

lemma sec_spec (i : ι) (q : ↥(C i).CZ ⧸ Dq C i) : (Dq C i).mkQ (sec C i q) = q := by
  have := Classical.choose_spec
    ((Dq C i).mkQ.exists_rightInverse_of_surjective (Submodule.range_mkQ _))
  exact congrArg (fun g => g q) this

/-- The multilinear map on the factor quotients. -/
noncomputable def μ : MultilinearMap F (fun i => ↥(C i).CZ ⧸ Dq C i) (↥(Wp C) ⧸ DWp C) :=
  ((DWp C).mkQ.compMultilinearMap (tvW C)).compLinearMap (sec C)

/-- The Künneth map. -/
noncomputable def e₀ : PiTensorProduct F (fun i => ↥(C i).CZ ⧸ Dq C i) →ₗ[F] (↥(Wp C) ⧸ DWp C) :=
  PiTensorProduct.lift (μ C)

lemma e₀_tprod (a : ∀ i, N i → F) (ha : ∀ i, a i ∈ (C i).CZ) :
    e₀ C (PiTensorProduct.tprod F (fun i => Submodule.Quotient.mk ⟨a i, ha i⟩)) =
      Submodule.Quotient.mk ⟨tensorVec a, tensorVec_mem_Wp C a ha⟩ := by
  rw [e₀, PiTensorProduct.lift.tprod]
  simp only [μ, MultilinearMap.compLinearMap_apply, LinearMap.compMultilinearMap_apply,
    Submodule.mkQ_apply]
  rw [Submodule.Quotient.eq, Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub,
    tvW_apply]
  apply tensorVec_sub_mem_dual
  intro i
  have := sec_spec C i (Submodule.Quotient.mk ⟨a i, ha i⟩)
  rw [Submodule.mkQ_apply, Submodule.Quotient.eq] at this
  exact this

lemma e₀_surj : Function.Surjective (e₀ C) := by
  intro q
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨z, hz, d, hd, hzd⟩ := Submodule.mem_sup.mp w.2
  have key : ∀ (y : (∀ i, N i) → F) (hy : y ∈ (CSSCode.subsystemProduct C).CZ),
      ∃ t, e₀ C t = Submodule.Quotient.mk ⟨y, Submodule.mem_sup_left hy⟩ := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, ha, rfl⟩ := hy
      exact ⟨_, e₀_tprod C a ha⟩
    | zero =>
      refine ⟨0, ?_⟩
      rw [map_zero]
      symm
      rw [Submodule.Quotient.mk_eq_zero]
      exact Submodule.zero_mem _
    | add y y' hy hy' ih ih' =>
      obtain ⟨t, ht⟩ := ih
      obtain ⟨t', ht'⟩ := ih'
      refine ⟨t + t', ?_⟩
      rw [map_add, ht, ht', ← Submodule.Quotient.mk_add]
      rfl
    | smul r y hy ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨r • t, ?_⟩
      rw [map_smul, ht, ← Submodule.Quotient.mk_smul]
      rfl
  obtain ⟨t, ht⟩ := key z hz
  refine ⟨t, ?_⟩
  rw [ht, Submodule.Quotient.eq, Submodule.mem_comap, Submodule.coe_subtype,
    Submodule.coe_sub]
  have : (w : (∀ i, N i) → F) = z + d := hzd.symm
  simp only [this]
  rw [show z - (z + d) = -d by abel]
  exact Submodule.neg_mem _ hd

lemma e₀_inj [Fintype F] : Function.Injective (e₀ C) := by
  classical
  intro t₁ t₂ h12
  -- bases of the factor quotients and dual families
  let b : ∀ i, Module.Basis (Fin (Module.finrank F (↥(C i).CZ ⧸ Dq C i))) F
      (↥(C i).CZ ⧸ Dq C i) := fun i => Module.finBasis F _
  let z : ∀ i, Fin (Module.finrank F (↥(C i).CZ ⧸ Dq C i)) → (N i → F) :=
    fun i a => (sec C i (b i a) : N i → F)
  have hdual : ∀ i, ∃ x : Fin (Module.finrank F (↥(C i).CZ ⧸ Dq C i)) → (N i → F),
      (∀ β, x β ∈ (C i).CX) ∧ ∀ α β, z i α ⬝ᵥ x β = if α = β then 1 else 0 := by
    intro i
    apply exists_dual_family
    intro c hc
    have h1 : (∑ a, c a • sec C i (b i a)) ∈ Dq C i := by
      rw [Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sum]
      simpa [z] using hc
    have h2 : (Dq C i).mkQ (∑ a, c a • sec C i (b i a)) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact h1
    simp only [map_sum, map_smul, sec_spec] at h2
    exact funext (Fintype.linearIndependent_iff.mp (b i).linearIndependent c h2)
  choose x hxX hxz using hdual
  set B := Basis.piTensorProduct b with hB
  let w : (∀ i, Fin (Module.finrank F (↥(C i).CZ ⧸ Dq C i))) → ↥(Wp C) := fun α =>
    ⟨tensorVec (fun i => z i (α i)), tensorVec_mem_Wp C _ (fun i => (sec C i (b i (α i))).2)⟩
  have hBe : ∀ α, e₀ C (B α) = Submodule.Quotient.mk (w α) := by
    intro α
    rw [hB, Basis.piTensorProduct_apply, e₀, PiTensorProduct.lift.tprod]
    simp only [μ, MultilinearMap.compLinearMap_apply, LinearMap.compMultilinearMap_apply,
      Submodule.mkQ_apply]
    congr 1
  have hsum : ∀ t, e₀ C t = Submodule.Quotient.mk (∑ α, B.repr t α • w α) := by
    intro t
    conv_lhs => rw [← B.sum_repr t]
    rw [map_sum]
    simp only [map_smul, hBe]
    rw [show (Submodule.Quotient.mk (∑ α, B.repr t α • w α) : ↥(Wp C) ⧸ DWp C) =
      (DWp C).mkQ (∑ α, B.repr t α • w α) from rfl, map_sum]
    simp only [map_smul, Submodule.mkQ_apply]
  rw [hsum, hsum, Submodule.Quotient.eq, Submodule.mem_comap, Submodule.coe_subtype,
    Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_sum] at h12
  simp only [Submodule.coe_smul] at h12
  -- pair with the tensor words of the dual families
  have h2 : ∀ α β : ∀ i, Fin (Module.finrank F (↥(C i).CZ ⧸ Dq C i)),
      (∏ i, (if α i = β i then (1 : F) else 0)) = if α = β then 1 else 0 := by
    intro α β
    by_cases hαβ : α = β
    · subst hαβ
      simp
    · rw [if_neg hαβ]
      have : ∃ i, α i ≠ β i := by
        by_contra hcon
        push Not at hcon
        exact hαβ (funext hcon)
      obtain ⟨i, hi⟩ := this
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  have hpair : ∀ (c : (∀ i, Fin (Module.finrank F (↥(C i).CZ ⧸ Dq C i))) → F) β,
      (∑ α, c α • ((w α : ↥(Wp C)) : (∀ i, N i) → F)) ⬝ᵥ tensorVec (fun i => x i (β i)) = c β := by
    intro c β
    rw [sum_dotProduct]
    simp only [smul_dotProduct, w, dot_tensorVec, hxz, smul_eq_mul, h2, mul_ite, mul_one,
      mul_zero]
    rw [Finset.sum_ite_eq']
    simp
  have hc0 : ∀ β, B.repr t₁ β = B.repr t₂ β := by
    intro β
    have h1 := h12 (tensorVec (fun i => x i (β i)))
      (Submodule.subset_span ⟨fun i => x i (β i), fun i => hxX i (β i), rfl⟩)
    rw [sub_dotProduct, hpair, hpair, sub_eq_zero] at h1
    exact h1
  apply B.repr.injective
  ext β
  exact hc0 β

lemma finrank_Q (i : ι) (hCi : (C i).IsNonSubsystem) :
    Module.finrank F (↥(C i).CZ ⧸ Dq C i) = (C i).dimension := by
  unfold CSSCode.dimension
  have hsup : (C i).CZ ⊔ dual (C i).CX = (C i).CZ := sup_eq_left.mpr hCi
  rw [hsup]
  have h1 := Submodule.finrank_quotient_add_finrank (Dq C i)
  have h2 : Module.finrank F ↥(Dq C i) = Module.finrank F ↥(dual (C i).CX) :=
    (Submodule.comapSubtypeEquivOfLe hCi).finrank_eq
  omega

lemma finrank_Qp :
    Module.finrank F (↥(Wp C) ⧸ DWp C) = (CSSCode.subsystemProduct C).dimension := by
  show Module.finrank F (↥(Wp C) ⧸ DWp C) =
    Module.finrank F ↥(Wp C) - Module.finrank F ↥(dual (CSSCode.subsystemProduct C).CX)
  have h1 := Submodule.finrank_quotient_add_finrank (DWp C)
  have h2 : Module.finrank F ↥(DWp C) =
      Module.finrank F ↥(dual (CSSCode.subsystemProduct C).CX) :=
    (Submodule.comapSubtypeEquivOfLe (le_sup_right :
      dual (CSSCode.subsystemProduct C).CX ≤ Wp C)).finrank_eq
  omega

end Main

end P39

open P39 in
theorem solution {F : Type*} [Field F] [Fintype F] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {Nᵢ : ι → Type*} [∀ i, Fintype (Nᵢ i)]
    (C : ∀ i, CSSCode F (Nᵢ i)) (hC : ∀ i, (C i).IsNonSubsystem) :
    (CSSCode.subsystemProduct C).dimension = ∏ i, (C i).dimension ∧
    ∃ e : PiTensorProduct F (fun i => ↥(C i).CZ ⧸ (dual (C i).CX).comap (C i).CZ.subtype) ≃ₗ[F]
        (↥((CSSCode.subsystemProduct C).CZ ⊔ dual (CSSCode.subsystemProduct C).CX) ⧸
          (dual (CSSCode.subsystemProduct C).CX).comap
            ((CSSCode.subsystemProduct C).CZ ⊔ dual (CSSCode.subsystemProduct C).CX).subtype),
      ∀ (a : ∀ i, Nᵢ i → F) (ha : ∀ i, a i ∈ (C i).CZ),
        ∃ h : tensorVec a ∈
            (CSSCode.subsystemProduct C).CZ ⊔ dual (CSSCode.subsystemProduct C).CX,
          e (PiTensorProduct.tprod F (fun i => Submodule.Quotient.mk ⟨a i, ha i⟩)) =
            Submodule.Quotient.mk ⟨tensorVec a, h⟩ := by
  classical
  let e := LinearEquiv.ofBijective (e₀ C) ⟨e₀_inj C, e₀_surj C⟩
  refine ⟨?_, e, fun a ha => ⟨tensorVec_mem_Wp C a ha, e₀_tprod C a ha⟩⟩
  -- dimensions
  let b : ∀ i, Module.Basis (Fin (Module.finrank F (↥(C i).CZ ⧸ Dq C i))) F
      (↥(C i).CZ ⧸ Dq C i) := fun i => Module.finBasis F _
  have hB := Module.finrank_eq_card_basis (Basis.piTensorProduct b)
  rw [Fintype.card_pi] at hB
  simp only [Fintype.card_fin] at hB
  rw [← finrank_Qp C, ← e.finrank_eq, hB]
  exact Finset.prod_congr rfl (fun i _ => finrank_Q C i (hC i))
