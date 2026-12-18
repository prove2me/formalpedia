-- Prove2me | solution 1 for AdvFTQC.HomProduct.corollary_A_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:57:30.485454+00:00
-- url     : https://prove2.me/submissions/c9f32307-10c4-413e-937d-0aad32a46187

import Mathlib
import Definitions.hex_5e.hex_bc.Def_AdvFTQC_HomProduct_CSSCodes
import Definitions.hex_4c.hex_61.Def_AdvFTQC_HomProduct_HomologicalProduct
import Theorems.hex_12.hex_c2.Thm_AdvFTQC_HomProduct_proposition_A_3

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open AdvFTQC.Codes (dual tensorVec tensorCode)

namespace A4K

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

variable (C : ∀ i, AdvFTQC.HomProduct.CSSCode F (N i))

/-- `(Cⁱ_X)^⊥` inside `Cⁱ_Z`. -/
abbrev Dq (i : ι) : Submodule F ↥(C i).CZ := (dual (C i).CX).comap (C i).CZ.subtype

/-- `C_Z + C_X^⊥` of the product. -/
abbrev Wp : Submodule F ((∀ i, N i) → F) :=
  (AdvFTQC.HomProduct.CSSCode.subsystemProduct C).CZ ⊔ dual (AdvFTQC.HomProduct.CSSCode.subsystemProduct C).CX

/-- `C_X^⊥` inside `C_Z + C_X^⊥`. -/
abbrev DWp : Submodule F ↥(Wp C) := (dual (AdvFTQC.HomProduct.CSSCode.subsystemProduct C).CX).comap (Wp C).subtype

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
  have key : ∀ (y : (∀ i, N i) → F) (hy : y ∈ (AdvFTQC.HomProduct.CSSCode.subsystemProduct C).CZ),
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

end Main

end A4K

namespace A4

open AdvFTQC.HomProduct

variable {F : Type*} [Field F]

lemma dual_anti {N : Type*} [Fintype N] {A B : Submodule F (N → F)} (h : A ≤ B) :
    dual B ≤ dual A := fun x hx c hc => hx c (h hc)

lemma finrank_dual {N : Type*} [Fintype N] [DecidableEq N] (W : Submodule F (N → F)) :
    Module.finrank F W + Module.finrank F (dual W) = Fintype.card N := by
  set b := Pi.basisFun F N with hb
  have key : ∀ x w : N → F, b.toDual x w = x ⬝ᵥ w := by
    intro x w
    conv_lhs => rw [← b.sum_repr w]
    rw [map_sum]
    simp only [map_smul, Module.Basis.toDual_apply_left, smul_eq_mul, hb, Pi.basisFun_repr,
      dotProduct]
    exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  have hdual : dual W = W.dualAnnihilator.comap
      (b.toDualEquiv : (N → F) →ₗ[F] Module.Dual F (N → F)) := by
    ext x
    rw [Submodule.mem_comap, Submodule.mem_dualAnnihilator]
    constructor
    · intro hx w hw
      rw [LinearEquiv.coe_coe, Module.Basis.toDualEquiv_apply, key]
      exact hx w hw
    · intro hx w hw
      have := hx w hw
      rw [LinearEquiv.coe_coe, Module.Basis.toDualEquiv_apply, key] at this
      exact this
  have h1 := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  have h2 : Module.finrank F (dual W) = Module.finrank F W.dualAnnihilator := by
    rw [hdual, Submodule.comap_equiv_eq_map_symm]
    exact LinearEquiv.finrank_map_eq _ _
  rw [h2, h1, Module.finrank_fintype_fun_eq_card]

lemma dual_dual {N : Type*} [Fintype N] [DecidableEq N] (W : Submodule F (N → F)) :
    dual (dual W) = W := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · intro w hw x hx
    rw [dotProduct_comm]
    exact hx w hw
  · have h1 := finrank_dual W
    have h2 := finrank_dual (dual W)
    omega

/-- The abstract comparison between a code `C` with a Künneth isomorphism and the subsystem
product of its factors. -/
theorem zpart [Fintype F] {u : ℕ} {N : Fin u → Type*} [∀ i, Fintype (N i)] [∀ i, DecidableEq (N i)]
    (Ci : ∀ i, CSSCode F (N i)) (C : CSSCode F (∀ i, N i))
    (h1 : ∀ x : ∀ i, N i → F, (∀ i, x i ∈ (Ci i).CX) → tensorVec x ∈ C.CX)
    (h2 : ∀ c : ∀ i, N i → F, (∀ i, c i ∈ (Ci i).CZ) → tensorVec c ∈ C.CZ)
    (h3 : ∃ e : (PiTensorProduct F fun i => (Ci i).LogicalZ) ≃ₗ[F] C.LogicalZ,
        ∀ (c : ∀ i, ↥(Ci i).CZ) (hc : tensorVec (fun i => (c i : N i → F)) ∈ C.CZ),
          e (PiTensorProduct.tprod F (fun i => Submodule.Quotient.mk (c i))) =
            Submodule.Quotient.mk ⟨tensorVec (fun i => (c i : N i → F)), hc⟩) :
    (∃ hZ : C.CZ ≤ (CSSCode.subsystemProduct Ci).CZ ⊔ dual (CSSCode.subsystemProduct Ci).CX,
      ∃ hq : (dual C.CX).comap C.CZ.subtype ≤
          ((dual (CSSCode.subsystemProduct Ci).CX).comap
            ((CSSCode.subsystemProduct Ci).CZ ⊔ dual (CSSCode.subsystemProduct Ci).CX).subtype).comap
            (Submodule.inclusion hZ),
        Function.Bijective (Submodule.mapQ _ _ (Submodule.inclusion hZ) hq)) ∧
    ∀ [DecidableEq F], (CSSCode.subsystemProduct Ci).zDistance ≤ C.zDistance := by
  classical
  obtain ⟨e, he⟩ := h3
  set C' := CSSCode.subsystemProduct Ci with hC'
  -- `C'_X ⊆ C_X`, hence `C_X^⊥ ⊆ C'_X^⊥`
  have hXX : C'.CX ≤ C.CX := by
    show tensorCode (fun i => (Ci i).CX) ≤ C.CX
    rw [tensorCode, Submodule.span_le]
    rintro v ⟨x, hx, rfl⟩
    exact h1 x hx
  have hdd : dual C.CX ≤ dual C'.CX := dual_anti hXX
  -- every class of `C_Z / C_X^⊥` comes from `C'_Z`
  have hrep : ∀ t : PiTensorProduct F (fun i => (Ci i).LogicalZ), ∃ w : (∀ i, N i) → F,
      ∃ hw : w ∈ C.CZ, w ∈ C'.CZ ∧ e t = Submodule.Quotient.mk ⟨w, hw⟩ := by
    intro t
    induction t using PiTensorProduct.induction_on with
    | smul_tprod r f =>
      choose c hc using fun i => Submodule.Quotient.mk_surjective _ (f i)
      have hf : f = fun i => Submodule.Quotient.mk (c i) := funext (fun i => (hc i).symm)
      subst hf
      have hmem := h2 (fun i => (c i : N i → F)) (fun i => (c i).2)
      refine ⟨r • tensorVec (fun i => (c i : N i → F)), C.CZ.smul_mem r hmem,
        C'.CZ.smul_mem r (Submodule.subset_span ⟨_, fun i => (c i).2, rfl⟩), ?_⟩
      rw [map_smul, he _ hmem, ← Submodule.Quotient.mk_smul]
      rfl
    | add x y hx hy =>
      obtain ⟨w, hw, hw', hex⟩ := hx
      obtain ⟨w₂, hw₂, hw₂', hey⟩ := hy
      refine ⟨w + w₂, C.CZ.add_mem hw hw₂, C'.CZ.add_mem hw' hw₂', ?_⟩
      rw [map_add, hex, hey, ← Submodule.Quotient.mk_add]
      rfl
  have hZ : C.CZ ≤ C'.CZ ⊔ dual C'.CX := by
    intro v hv
    obtain ⟨t, ht⟩ := e.surjective (Submodule.Quotient.mk ⟨v, hv⟩)
    obtain ⟨w, hw, hw', hwe⟩ := hrep t
    rw [ht, Submodule.Quotient.eq, Submodule.mem_comap, Submodule.coe_subtype,
      Submodule.coe_sub] at hwe
    have hvw : v - w ∈ dual C'.CX := hdd hwe
    have : v = w + (v - w) := by abel
    rw [this]
    exact Submodule.add_mem_sup hw' hvw
  have hq : (dual C.CX).comap C.CZ.subtype ≤
      ((dual C'.CX).comap (C'.CZ ⊔ dual C'.CX).subtype).comap (Submodule.inclusion hZ) := by
    intro v hv
    rw [Submodule.mem_comap, Submodule.mem_comap]
    exact hdd hv
  -- the comparison map composed with `e` is the Künneth map of the subsystem product
  set φ := Submodule.mapQ _ _ (Submodule.inclusion hZ) hq with hφ
  have hcomp : ∀ t, φ (e t) = A4K.e₀ Ci t := by
    intro t
    have hlin : φ.comp e.toLinearMap = A4K.e₀ Ci := by
      apply PiTensorProduct.ext
      apply MultilinearMap.ext
      intro f
      choose c hc using fun i => Submodule.Quotient.mk_surjective _ (f i)
      have hf : f = fun i => Submodule.Quotient.mk (c i) := funext (fun i => (hc i).symm)
      subst hf
      have hmem := h2 (fun i => (c i : N i → F)) (fun i => (c i).2)
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.coe_comp, Function.comp_apply,
        LinearEquiv.coe_coe]
      rw [he _ hmem, hφ, Submodule.mapQ_apply]
      have := A4K.e₀_tprod Ci (fun i => (c i : N i → F)) (fun i => (c i).2)
      simp only [Subtype.coe_eta] at this
      rw [this]
      rfl
    exact congrArg (fun g => g t) hlin
  have hbij : Function.Bijective φ := by
    constructor
    · intro x₁ x₂ h12
      have h1' : A4K.e₀ Ci (e.symm x₁) = A4K.e₀ Ci (e.symm x₂) := by
        rw [← hcomp, ← hcomp, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
        exact h12
      have := A4K.e₀_inj Ci h1'
      exact e.symm.injective this
    · intro q
      obtain ⟨t, ht⟩ := A4K.e₀_surj Ci q
      exact ⟨e t, by rw [hcomp, ht]⟩
  refine ⟨⟨hZ, hq, hbij⟩, ?_⟩
  -- distances
  intro _
  unfold CSSCode.zDistance
  refine le_iInf₂ (fun c hc => le_iInf (fun hnot => ?_))
  have hc' : c ∈ C'.CZ ⊔ dual C'.CX := by
    obtain ⟨z, hz, y, hy, rfl⟩ := Submodule.mem_sup.mp hc
    exact Submodule.add_mem _ (hZ hz) (Submodule.mem_sup_right (hdd hy))
  have hnot' : c ∉ dual C'.CX := by
    intro hcd
    apply hnot
    obtain ⟨z, hz, y, hy, rfl⟩ := Submodule.mem_sup.mp hc
    have hzd : z ∈ dual C'.CX := by
      have : z = (z + y) - y := by abel
      rw [this]
      exact Submodule.sub_mem _ hcd (hdd hy)
    have h0 : φ (Submodule.Quotient.mk ⟨z, hz⟩) = 0 := by
      rw [hφ, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hzd
    have h0' : (Submodule.Quotient.mk ⟨z, hz⟩ : C.LogicalZ) = 0 := by
      apply hbij.1
      rw [h0, map_zero]
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h0'
    exact Submodule.add_mem _ h0' hy
  refine (iInf₂_le c hc').trans ?_
  exact iInf_le _ hnot'

end A4

open AdvFTQC.HomProduct A4 Matrix in
theorem solution {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (u : ℕ)
    {N R : Fin u → Type*} [∀ i, Fintype (N i)] [∀ i, DecidableEq (N i)]
    [∀ i, Fintype (R i)]
    (HX : ∀ i, Matrix (R i) (N i) F) (HZ : ∀ i, Matrix (R i) (N i) F)
    (hH : ∀ i, IsHomProductFactor (HX i) (HZ i)) :
    (∃ hX : (homologicalProduct HX HZ).CX ≤
          (CSSCode.subsystemProduct fun i => parityCheckCode (HX i) (HZ i)).CX ⊔
            AdvFTQC.Codes.dual (CSSCode.subsystemProduct fun i => parityCheckCode (HX i) (HZ i)).CZ,
        ∃ hq : (AdvFTQC.Codes.dual (homologicalProduct HX HZ).CZ).comap
              (homologicalProduct HX HZ).CX.subtype ≤
            ((AdvFTQC.Codes.dual (CSSCode.subsystemProduct fun i => parityCheckCode (HX i) (HZ i)).CZ).comap
              ((CSSCode.subsystemProduct fun i => parityCheckCode (HX i) (HZ i)).CX ⊔
                AdvFTQC.Codes.dual (CSSCode.subsystemProduct fun i =>
                  parityCheckCode (HX i) (HZ i)).CZ).subtype).comap
              (Submodule.inclusion hX),
          Function.Bijective (Submodule.mapQ _ _ (Submodule.inclusion hX) hq)) ∧
    (∃ hZ : (homologicalProduct HX HZ).CZ ≤
          (CSSCode.subsystemProduct fun i => parityCheckCode (HX i) (HZ i)).CZ ⊔
            AdvFTQC.Codes.dual (CSSCode.subsystemProduct fun i => parityCheckCode (HX i) (HZ i)).CX,
        ∃ hq : (AdvFTQC.Codes.dual (homologicalProduct HX HZ).CX).comap
              (homologicalProduct HX HZ).CZ.subtype ≤
            ((AdvFTQC.Codes.dual (CSSCode.subsystemProduct fun i => parityCheckCode (HX i) (HZ i)).CX).comap
              ((CSSCode.subsystemProduct fun i => parityCheckCode (HX i) (HZ i)).CZ ⊔
                AdvFTQC.Codes.dual (CSSCode.subsystemProduct fun i =>
                  parityCheckCode (HX i) (HZ i)).CX).subtype).comap
              (Submodule.inclusion hZ),
          Function.Bijective (Submodule.mapQ _ _ (Submodule.inclusion hZ) hq)) ∧
    (CSSCode.subsystemProduct fun i => parityCheckCode (HX i) (HZ i)).xDistance ≤
      (homologicalProduct HX HZ).xDistance ∧
    (CSSCode.subsystemProduct fun i => parityCheckCode (HX i) (HZ i)).zDistance ≤
      (homologicalProduct HX HZ).zDistance := by
  -- swapping `H_X` and `H_Z` transposes `∂`
  have hB : homBoundary HZ HX = (homBoundary HX HZ)ᵀ := by
    ext x y
    simp only [homBoundary, singleSectorSum, factorBoundary, Matrix.transpose_apply,
      Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases h : ∀ j, j ≠ i → x j = y j
    · have h' : ∀ j, j ≠ i → y j = x j := fun j hj => (h j hj).symm
      rw [if_pos h, if_pos h']
      exact Finset.sum_congr rfl (fun r _ => mul_comm _ _)
    · have h' : ¬ ∀ j, j ≠ i → y j = x j := fun h2 => h (fun j hj => (h2 j hj).symm)
      rw [if_neg h, if_neg h']
  have hswap : homologicalProduct HZ HX =
      ⟨(homologicalProduct HX HZ).CZ, (homologicalProduct HX HZ).CX⟩ := by
    show (⟨LinearMap.ker (homBoundary HZ HX)ᵀ.mulVecLin,
      LinearMap.ker (homBoundary HZ HX).mulVecLin⟩ : CSSCode F _) =
      ⟨LinearMap.ker (homBoundary HX HZ).mulVecLin, LinearMap.ker (homBoundary HX HZ)ᵀ.mulVecLin⟩
    rw [hB, Matrix.transpose_transpose]
  have hH' : ∀ i, IsHomProductFactor (HZ i) (HX i) := fun i =>
    ⟨(hH i).rank_HZ, (hH i).rank_HX, by
      have h := dual_anti (hH i).nonSubsystem
      show AdvFTQC.Codes.dual (LinearMap.ker (HZ i).mulVecLin) ≤ LinearMap.ker (HX i).mulVecLin
      have h2 : AdvFTQC.Codes.dual (AdvFTQC.Codes.dual (LinearMap.ker (HX i).mulVecLin)) =
          LinearMap.ker (HX i).mulVecLin := dual_dual _
      rw [← h2]
      exact h⟩
  obtain ⟨hA1, hA2⟩ := AdvFTQC.HomProduct.proposition_A_3 u HX HZ hH
  have hA3 := AdvFTQC.HomProduct.proposition_A_3 u HZ HX hH'
  rw [hswap] at hA3
  obtain ⟨hB1, hB2⟩ := hA3
  obtain ⟨hzp, hzd⟩ := zpart (fun i => parityCheckCode (HX i) (HZ i))
    (homologicalProduct HX HZ) hB1 hA1 hA2
  obtain ⟨hxp, hxd⟩ := zpart (fun i => parityCheckCode (HZ i) (HX i))
    (⟨(homologicalProduct HX HZ).CZ, (homologicalProduct HX HZ).CX⟩ : CSSCode F _) hA1 hB1 hB2
  exact ⟨hxp, hzp, hxd, hzd⟩
