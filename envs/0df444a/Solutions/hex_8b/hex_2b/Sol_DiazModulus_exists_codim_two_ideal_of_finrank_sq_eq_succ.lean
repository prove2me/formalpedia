-- Prove2me | solution 1 for DiazModulus.exists_codim_two_ideal_of_finrank_sq_eq_succ
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-12-09T13:33:46.175385+00:00
-- url     : https://prove2.me/submissions/d0b1792d-e923-4820-a273-5468ee368d4a

import Mathlib
import Theorems.hex_2e.hex_7f.Thm_DiazModulus_finrank_multiplier_add_one_of_finrank_sq_eq_succ
import Theorems.hex_37.hex_1b.Thm_DiazModulus_exists_algHom_of_mul_sub_smul_mem
import Theorems.hex_c6.hex_71.Thm_DiazModulus_exists_mul_mem_ker_of_mul_sub_smul_mem
import Theorems.hex_2d.hex_2a.Thm_DiazModulus_exists_subalgebra_of_one_mem_of_mul_le

open Polynomial

namespace DiazModulus

theorem exists_codim_two_ideal_of_finrank_sq_eq_succ_aux_step {k : Type*} [Field k] {A : Type*} [AddCommGroup A] [Module k A]
    (P : Submodule k A) [FiniteDimensional k P] (x : A) (hx : x ∉ P) :
    Module.finrank k ↥(P ⊔ k ∙ x) = Module.finrank k P + 1 := by
  have hx0 : x ≠ 0 := fun h => hx (h ▸ P.zero_mem)
  have hinf : P ⊓ (k ∙ x) = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    obtain ⟨hy1, hy2⟩ := Submodule.mem_inf.1 hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy2
    by_cases hc : c = 0
    · simp [hc]
    exfalso; apply hx
    have := P.smul_mem c⁻¹ hy1
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq P (k ∙ x)
  rw [hinf, finrank_bot, finrank_span_singleton hx0] at h1
  omega

theorem exists_codim_two_ideal_of_finrank_sq_eq_succ_aux_dec {k : Type*} [Field k] {A : Type*} [AddCommGroup A] [Module k A]
    (P Q : Submodule k A) [FiniteDimensional k Q] (hPQ : P ≤ Q) (x : A) (hxQ : x ∈ Q) (hxP : x ∉ P)
    (hd : Module.finrank k P + 1 = Module.finrank k Q) :
    ∀ q ∈ Q, ∃ p ∈ P, ∃ c : k, q = p + c • x := by
  haveI : FiniteDimensional k P := Submodule.finiteDimensional_of_le hPQ
  have hle : P ⊔ (k ∙ x) ≤ Q := sup_le hPQ ((Submodule.span_singleton_le_iff_mem _ _).2 hxQ)
  haveI : FiniteDimensional k ↥(P ⊔ k ∙ x) := Submodule.finiteDimensional_of_le hle
  have heq : P ⊔ (k ∙ x) = Q :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [exists_codim_two_ideal_of_finrank_sq_eq_succ_aux_step P x hxP]; omega)
  intro q hq
  rw [← heq] at hq
  obtain ⟨p, hp, z, hz, rfl⟩ := Submodule.mem_sup.1 hq
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  exact ⟨p, hp, c, rfl⟩

/-- Lemma K (as used in Steps 6–7): an ideal `I ⊆ S` of `B = k[S]` of codimension 2 in `S`, with
`dim B ≥ dim I + 4` (`B/I ≅ k[x]/(μ)`, `deg μ ≥ 4`). -/
theorem exists_codim_two_ideal_of_finrank_sq_eq_succ {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A] [FiniteDimensional k A] (S : Submodule k A) (h1 : (1 : A) ∈ S)
    (h2 : Module.finrank k ↥(S * S) = Module.finrank k S + 1) (h3 : S * S * S ≠ S * S) :
    ∃ I : Submodule k A, I ≤ S ∧ Module.finrank k I + 2 = Module.finrank k S ∧
      (∀ x ∈ I, ∀ y ∈ Algebra.adjoin k (S : Set A), x * y ∈ I) ∧
      Module.finrank k I + 4 ≤ Module.finrank k (Algebra.adjoin k (S : Set A)) := by
  classical
  -- the multiplier space M
  let M : Submodule k A := S ⊓ ⨅ (t : A) (_ : t ∈ S), S.comap (LinearMap.mulRight k t)
  have hM : ∀ x, x ∈ M ↔ x ∈ S ∧ ∀ t ∈ S, x * t ∈ S := by
    intro x
    simp only [M, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap,
      LinearMap.mulRight_apply]
  have hMd := finrank_multiplier_add_one_of_finrank_sq_eq_succ S h1 h2 h3 M hM
  have hMS : M ≤ S := fun x hx => ((hM x).1 hx).1
  have hM1 : (1 : A) ∈ M := (hM 1).2 ⟨h1, fun t ht => by rw [one_mul]; exact ht⟩
  have hMM : M * M ≤ M := Submodule.mul_le.2 (fun x hx y hy => (hM _).2
    ⟨((hM x).1 hx).2 y ((hM y).1 hy).1, fun t ht => by
      rw [mul_assoc]; exact ((hM x).1 hx).2 _ (((hM y).1 hy).2 t ht)⟩)
  obtain ⟨M0, hM0⟩ := exists_subalgebra_of_one_mem_of_mul_le M hM1 hMM
  have hM0mem : ∀ x, x ∈ M0 ↔ x ∈ M := fun x => by rw [← Subalgebra.mem_toSubmodule, hM0]
  have hM0d : Module.finrank k M0 = Module.finrank k M := by rw [← hM0]; rfl
  -- a ∈ S ∖ M
  obtain ⟨a, haS, haM⟩ : ∃ a ∈ S, a ∉ M := by
    by_contra h
    push_neg at h
    have := Submodule.finrank_mono (show S ≤ M from fun x hx => h x hx)
    omega
  have hdecS := exists_codim_two_ideal_of_finrank_sq_eq_succ_aux_dec M S hMS a haS haM hMd
  -- the character
  have haM0 : a ∉ M0 := by rw [hM0mem]; exact haM
  obtain ⟨ε, hε⟩ := exists_algHom_of_mul_sub_smul_mem M0 a haM0 (fun x hx => by
    have hxa : x * a ∈ S := ((hM x).1 ((hM0mem x).1 hx)).2 a haS
    obtain ⟨m, hm, c, hmc⟩ := hdecS _ hxa
    exact ⟨c, by rw [hmc, add_sub_cancel_right, hM0mem]; exact hm⟩)
  have hεI := exists_mul_mem_ker_of_mul_sub_smul_mem M0 ε a hε
  -- I = ker ε
  let ε' : M0 →ₗ[k] k := ε.toLinearMap
  let jK : LinearMap.ker ε' →ₗ[k] A := M0.val.toLinearMap.comp (LinearMap.ker ε').subtype
  have hjK : Function.Injective jK := fun x y h => Subtype.ext (Subtype.ext h)
  let I := LinearMap.range jK
  have hI : ∀ x, x ∈ I ↔ ∃ hx : x ∈ M0, ε ⟨x, hx⟩ = 0 := by
    intro x
    constructor
    · rintro ⟨z, rfl⟩; exact ⟨z.1.2, z.2⟩
    · rintro ⟨hx, h0⟩; exact ⟨⟨⟨x, hx⟩, h0⟩, rfl⟩
  have hεsurj : Function.Surjective ε' := fun c => ⟨algebraMap k M0 c, by simp [ε']⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker ε'
  rw [LinearMap.range_eq_top.2 hεsurj, finrank_top, Module.finrank_self] at hrk
  have hId : Module.finrank k I = Module.finrank k (LinearMap.ker ε') :=
    LinearMap.finrank_range_of_inj hjK
  have hIM : I ≤ M := fun x hx => (hM0mem x).1 ((hI x).1 hx).1
  have h1I : (1 : A) ∉ I := by
    rintro h
    obtain ⟨hx, h0⟩ := (hI 1).1 h
    have : (⟨1, hx⟩ : M0) = 1 := rfl
    rw [this, map_one] at h0
    exact one_ne_zero h0
  have hdecM := exists_codim_two_ideal_of_finrank_sq_eq_succ_aux_dec I M hIM 1 hM1 h1I (by omega)
  -- I is an ideal of k[S]
  have hIa : ∀ x ∈ I, x * a ∈ I := by
    intro x hx
    obtain ⟨hx0, hxe⟩ := (hI x).1 hx
    obtain ⟨y, hy, hye⟩ := hεI ⟨x, hx0⟩ hxe
    rw [← hy]; exact (hI _).2 ⟨y.2, hye⟩
  have hIMm : ∀ x ∈ I, ∀ m ∈ M, x * m ∈ I := by
    intro x hx m hm
    obtain ⟨hx0, hxe⟩ := (hI x).1 hx
    have hm0 := (hM0mem m).2 hm
    refine (hI _).2 ⟨M0.mul_mem hx0 hm0, ?_⟩
    have : (⟨x * m, M0.mul_mem hx0 hm0⟩ : M0) = ⟨x, hx0⟩ * ⟨m, hm0⟩ := rfl
    rw [this, map_mul, hxe, zero_mul]
  have hIS : ∀ x ∈ I, ∀ s ∈ S, x * s ∈ I := by
    intro x hx s hs
    obtain ⟨m, hm, c, rfl⟩ := hdecS s hs
    rw [mul_add, mul_smul_comm]
    exact I.add_mem (hIMm x hx m hm) (I.smul_mem c (hIa x hx))
  have hIadj : ∀ x ∈ I, ∀ y ∈ Algebra.adjoin k (S : Set A), x * y ∈ I := by
    intro x hx y hy
    revert x
    induction hy using Algebra.adjoin_induction with
    | mem y hy => exact fun x hx => hIS x hx y hy
    | algebraMap c =>
      intro x hx
      rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]; exact I.smul_mem c hx
    | add y z _ _ hy hz =>
      intro x hx
      rw [mul_add]; exact I.add_mem (hy x hx) (hz x hx)
    | mul y z _ _ hy hz =>
      intro x hx
      rw [← mul_assoc]; exact hz _ (hy x hx)
  refine ⟨I, hIM.trans hMS, by omega, hIadj, ?_⟩
  -- the chain I < I + k < I + k + ka < ... + ka² < ... + ka³ inside k[S]
  have hSS : S ≤ S * S := fun s hs => by simpa using Submodule.mul_mem_mul hs h1
  have haa : a * a ∈ S * S := Submodule.mul_mem_mul haS haS
  have haaS : a * a ∉ S := by
    intro h
    apply haM
    refine (hM a).2 ⟨haS, fun t ht => ?_⟩
    obtain ⟨m, hm, c, rfl⟩ := hdecS t ht
    rw [mul_add, mul_smul_comm, mul_comm a m]
    exact S.add_mem (((hM m).1 hm).2 a haS) (S.smul_mem c h)
  have hS2 : S * S ≤ S ⊔ k ∙ (a * a) := by
    refine Submodule.mul_le.2 (fun s hs t ht => ?_)
    obtain ⟨m, hm, c, rfl⟩ := hdecS s hs
    obtain ⟨m', hm', c', rfl⟩ := hdecS t ht
    have e : (m + c • a) * (m' + c' • a) =
        (m * (m' + c' • a) + c • (m' * a)) + (c * c') • (a * a) := by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
      rw [mul_comm a m', mul_comm c' c]; abel
    rw [e]
    refine Submodule.add_mem_sup (S.add_mem (((hM m).1 hm).2 _ (S.add_mem (hMS hm')
      (S.smul_mem c' haS))) (S.smul_mem c (((hM m').1 hm').2 a haS))) ?_
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have haaa : a * a * a ∉ S * S := by
    intro h
    apply h3
    apply le_antisymm
    · refine Submodule.mul_le.2 (fun u hu t ht => ?_)
      obtain ⟨s, hs, z, hz, rfl⟩ := Submodule.mem_sup.1 (hS2 hu)
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
      obtain ⟨m, hm, e, rfl⟩ := hdecS t ht
      obtain ⟨i, hi, d, rfl⟩ := hdecM m hm
      have hia : i * (a * a) ∈ I := hIadj i hi _
        (Subalgebra.mul_mem _ (Algebra.subset_adjoin haS) (Algebra.subset_adjoin haS))
      have e' : (s + c • (a * a)) * (i + d • 1 + e • a) =
          s * (i + d • 1 + e • a) + c • (i * (a * a)) + (c * d) • (a * a) +
            (c * e) • (a * a * a) := by
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, mul_one]
        rw [mul_comm (a * a) i, mul_comm d c, mul_comm e c]; abel
      rw [e']
      refine (S * S).add_mem ((S * S).add_mem ((S * S).add_mem (Submodule.mul_mem_mul hs ht) ?_) ?_) ?_
      · exact (S * S).smul_mem c (hSS (hIM.trans hMS hia))
      · exact (S * S).smul_mem _ haa
      · exact (S * S).smul_mem _ h
    · intro u hu
      simpa using Submodule.mul_mem_mul hu h1
  -- the chain
  let I1 := I ⊔ k ∙ (1 : A)
  let I2 := I1 ⊔ k ∙ a
  let I3 := I2 ⊔ k ∙ (a * a)
  let I4 := I3 ⊔ k ∙ (a * a * a)
  have hI1M : I1 ≤ M := sup_le hIM ((Submodule.span_singleton_le_iff_mem _ _).2 hM1)
  have hI2S : I2 ≤ S := sup_le (hI1M.trans hMS) ((Submodule.span_singleton_le_iff_mem _ _).2 haS)
  have hI3S : I3 ≤ S * S := sup_le (hI2S.trans hSS) ((Submodule.span_singleton_le_iff_mem _ _).2 haa)
  have hd1 : Module.finrank k I1 = Module.finrank k I + 1 := exists_codim_two_ideal_of_finrank_sq_eq_succ_aux_step I 1 h1I
  have hd2 : Module.finrank k I2 = Module.finrank k I1 + 1 := exists_codim_two_ideal_of_finrank_sq_eq_succ_aux_step I1 a (fun h => haM (hI1M h))
  have hd3 : Module.finrank k I3 = Module.finrank k I2 + 1 := exists_codim_two_ideal_of_finrank_sq_eq_succ_aux_step I2 (a * a) (fun h => haaS (hI2S h))
  have hd4 : Module.finrank k I4 = Module.finrank k I3 + 1 := exists_codim_two_ideal_of_finrank_sq_eq_succ_aux_step I3 (a * a * a) (fun h => haaa (hI3S h))
  set Bs := Algebra.adjoin k (S : Set A)
  have haB : a ∈ Bs := Algebra.subset_adjoin haS
  have hI4B : I4 ≤ Subalgebra.toSubmodule Bs := by
    refine sup_le (sup_le (sup_le (sup_le ?_ ?_) ?_) ?_) ?_
    · exact fun x hx => Algebra.subset_adjoin (hMS (hIM hx))
    · exact (Submodule.span_singleton_le_iff_mem _ _).2 Bs.one_mem
    · exact (Submodule.span_singleton_le_iff_mem _ _).2 haB
    · exact (Submodule.span_singleton_le_iff_mem _ _).2 (Bs.mul_mem haB haB)
    · exact (Submodule.span_singleton_le_iff_mem _ _).2 (Bs.mul_mem (Bs.mul_mem haB haB) haB)
  have hfin := Submodule.finrank_mono hI4B
  have hBs : Module.finrank k (Subalgebra.toSubmodule Bs) = Module.finrank k Bs := rfl
  omega

end DiazModulus

open Polynomial in
open DiazModulus in
theorem solution {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A] [FiniteDimensional k A] (S : Submodule k A) (h1 : (1 : A) ∈ S)
    (h2 : Module.finrank k ↥(S * S) = Module.finrank k S + 1) (h3 : S * S * S ≠ S * S) :
    ∃ I : Submodule k A, I ≤ S ∧ Module.finrank k I + 2 = Module.finrank k S ∧
      (∀ x ∈ I, ∀ y ∈ Algebra.adjoin k (S : Set A), x * y ∈ I) ∧
      Module.finrank k I + 4 ≤ Module.finrank k (Algebra.adjoin k (S : Set A)) :=
  DiazModulus.exists_codim_two_ideal_of_finrank_sq_eq_succ S h1 h2 h3
