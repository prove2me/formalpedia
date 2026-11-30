-- Prove2me | solution 1 for GlobalTheory.SupMeas.exists_supMeas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:54:21.252862+00:00
-- url     : https://prove2.me/submissions/d57610df-412d-44c8-a34f-5ff1fd0e6d6c

import Mathlib
import Definitions.hex_26.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupMeas
import Definitions.hex_e6.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemidirectQuotientMeasureConjugationInvariantStatement
import Definitions.hex_24.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugationMeasurePreservingSemidirectStatement
import Definitions.hex_c6.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemidirectMeasureRestrictionNormalPartStatement
import Definitions.hex_11.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CountableTransversalMeasureExtensionStatement
import Definitions.hex_ed.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalizingElementFundamentalDomainScalingStatement
import Definitions.hex_9d.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientMeasureConjugationInvariant
import Theorems.hex_0d.hex_dc.Thm_GlobalTheory_SupMeas_mem_sup_exists_mul
import Theorems.hex_a5.hex_2b.Thm_GlobalTheory_SupMeas_haar_invariances
import Theorems.hex_22.hex_5f.Thm_GlobalTheory_T_conjugation_measure_preserving_semidirect
import Theorems.hex_92.hex_ec.Thm_GlobalTheory_T_countable_transversal_measure_extension
import Theorems.hex_11.hex_b5.Thm_GlobalTheory_T_normalizing_element_fundamental_domain_scaling
import Theorems.hex_2e.hex_05.Thm_GlobalTheory_T_semidirect_measure_restriction_normal_part
import Theorems.hex_ff.hex_d4.Thm_GlobalTheory_T_semidirect_quotient_measure_conjugation_invariant


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Pointwise
open GlobalTheory GlobalTheory.SupMeas
namespace GlobalTheory.SupMeas
theorem _root_.solution : ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (N Q : Subgroup G) [Countable Q] (m : G), IsClosed (N : Set G) → (∀ q ∈ Q, ∀ n ∈ N, q * n * q⁻¹ ∈ N) → (∀ n ∈ N, m * n * m⁻¹ ∈ N ∧ m⁻¹ * n * m ∈ N) → (∀ q ∈ Q, m⁻¹ * q * m * q⁻¹ ∈ N) → ∀ νN : Measure N, νN.IsHaarMeasure → ∀ E : Set N, IsFundamentalDomain (Q.subgroupOf N) E νN → νN E ≠ 0 → νN E ≠ ⊤ → ∀ c : ENNReal, c ≠ 0 → c ≠ ⊤ → (∀ S : Set N, c * νN (Subtype.val ⁻¹' ((fun g => m⁻¹ * g * m) '' (Subtype.val '' S))) = νN S) → Q.map (MulAut.conj m⁻¹).toMonoidHom ≤ Q ⊔ N ∧ ∃ ν : Measure ↥(Q ⊔ N), SFinite ν ∧ MeasurePreserving (fun p : ↥(Q ⊔ N) => p⁻¹) ν ν ∧ (∀ γ ∈ Q.subgroupOf (Q ⊔ N), MeasurePreserving (fun p : ↥(Q ⊔ N) => γ * p) ν ν) ∧ (∀ γ ∈ (Q.map (MulAut.conj m⁻¹).toMonoidHom).subgroupOf (Q ⊔ N), MeasurePreserving (fun p : ↥(Q ⊔ N) => γ * p) ν ν) ∧ ∃ E₁ E₂ : Set ↥(Q ⊔ N), IsFundamentalDomain (Q.subgroupOf (Q ⊔ N)) E₁ ν ∧ IsFundamentalDomain ((Q.map (MulAut.conj m⁻¹).toMonoidHom).subgroupOf (Q ⊔ N)) E₂ ν ∧ c * ν E₂ = ν E₁ ∧ ν E₁ ≠ 0 ∧ ν E₁ ≠ ⊤ := by
  intro G _ _ _ _ _ _ _ _ N Q _ m hN hQ hm hmQ νN hνN E hE hE0 hEtop c hc0 hctop hmod
  have memQ₂ : ∀ x, x ∈ Q.map (MulAut.conj m⁻¹).toMonoidHom ↔ ∃ q ∈ Q, m⁻¹ * q * m = x := by
    intro x; simp [Subgroup.mem_map, MulAut.conj_apply]
  have hle : Q.map (MulAut.conj m⁻¹).toMonoidHom ≤ Q ⊔ N := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := (memQ₂ x).1 hx
    have e : m⁻¹ * q * m = (m⁻¹ * q * m * q⁻¹) * q := by group
    rw [e]; exact Subgroup.mul_mem _ (Subgroup.mem_sup_right (hmQ q hq)) (Subgroup.mem_sup_left hq)
  refine ⟨hle, ?_⟩
  have hdec := mem_sup_exists_mul N Q hQ
  have hnorm : ∀ h ∈ Q ⊔ N, ∀ n ∈ N, h * n * h⁻¹ ∈ N := by
    intro h hh n hn
    obtain ⟨n₀, hn₀, q, hq, rfl⟩ := hdec h hh
    have e : n₀ * q * n * (n₀ * q)⁻¹ = n₀ * (q * n * q⁻¹) * n₀⁻¹ := by group
    rw [e]; exact N.mul_mem (N.mul_mem hn₀ (hQ q hq n hn)) (N.inv_mem hn₀)
  haveI : LocallyCompactSpace N := hN.locallyCompactSpace
  haveI : SecondCountableTopology N := TopologicalSpace.Subtype.secondCountableTopology _
  haveI : Countable (Q.subgroupOf N) :=
    Function.Injective.countable (f := fun x : Q.subgroupOf N => (⟨(x : N), x.2⟩ : Q))
      (fun x y hxy => Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val hxy)))
  obtain ⟨hR, hI, hφ⟩ := haar_invariances (Q.subgroupOf N) νN E hE hE0 hEtop
  have hC : ∀ h ∈ Q ⊔ N, ∀ f : N → N, (∀ n, (f n : G) = h * n * h⁻¹) → MeasurePreserving f νN νN := by
    intro h hh f hf
    obtain ⟨n₀, hn₀, q, hq, rfl⟩ := hdec h hh
    let φ : N ≃* N :=
      { toFun := fun n => ⟨q * n * q⁻¹, hQ q hq n n.2⟩
        invFun := fun n => ⟨q⁻¹ * n * q, by simpa using hQ q⁻¹ (Q.inv_mem hq) n n.2⟩
        left_inv := fun n => Subtype.ext (by simp [mul_assoc])
        right_inv := fun n => Subtype.ext (by simp [mul_assoc])
        map_mul' := fun a b => Subtype.ext (by simp [mul_assoc]) }
    have hφc : Continuous φ := continuous_induced_rng.2
      ((continuous_const.mul continuous_subtype_val).mul continuous_const)
    have hφs : Continuous φ.symm := continuous_induced_rng.2
      ((continuous_const.mul continuous_subtype_val).mul continuous_const)
    have hmp := hφ φ hφc hφs
      (fun γ hγ => by
        rw [Subgroup.mem_subgroupOf] at hγ ⊢
        exact Q.mul_mem (Q.mul_mem hq hγ) (Q.inv_mem hq))
      (fun γ hγ => by
        rw [Subgroup.mem_subgroupOf] at hγ ⊢
        exact Q.mul_mem (Q.mul_mem (Q.inv_mem hq) hγ) hq)
    have e : f = (fun x => (⟨n₀, hn₀⟩ : N) * x) ∘ (· * (⟨n₀, hn₀⟩ : N)⁻¹) ∘ φ := by
      funext x; apply Subtype.ext; rw [hf]
      simp only [Function.comp_apply, Subgroup.coe_mul, Subgroup.coe_inv]
      change _ = n₀ * (q * x * q⁻¹ * n₀⁻¹)
      group
    rw [e]
    exact (measurePreserving_mul_left νN _).comp ((hR _).comp hmp)
  obtain ⟨hSF, hL⟩ := GlobalTheory.T.semidirect_quotient_measure_conjugation_invariant N Q hdec hnorm νN hR hC
  have hInv := GlobalTheory.T.conjugation_measure_preserving_semidirect N Q hnorm νN hR hI hC
  have hmass := GlobalTheory.T.semidirect_measure_restriction_normal_part N Q hN hdec νN hR
  have covQ : ∀ h ∈ Q ⊔ N, ∃ r ∈ Q, r * h ∈ N := by
    intro h hh
    obtain ⟨n, hn, q, hq, rfl⟩ := hdec h hh
    refine ⟨q⁻¹, Q.inv_mem hq, ?_⟩
    have e : q⁻¹ * (n * q) = q⁻¹ * n * q⁻¹⁻¹ := by group
    rw [e]; exact hQ _ (Q.inv_mem hq) n hn
  have covQ₂ : ∀ h ∈ Q ⊔ N, ∃ r ∈ Q.map (MulAut.conj m⁻¹).toMonoidHom, r * h ∈ N := by
    intro h hh
    obtain ⟨n, hn, q, hq, rfl⟩ := hdec h hh
    refine ⟨m⁻¹ * q⁻¹ * m, (memQ₂ _).2 ⟨q⁻¹, Q.inv_mem hq, rfl⟩, ?_⟩
    have e : m⁻¹ * q⁻¹ * m * (n * q) = (m⁻¹ * q⁻¹ * m * q⁻¹⁻¹) * (q⁻¹ * n * q⁻¹⁻¹) := by group
    rw [e]; exact N.mul_mem (hmQ _ (Q.inv_mem hq)) (hQ _ (Q.inv_mem hq) n hn)
  haveI : Countable (Q.map (MulAut.conj m⁻¹).toMonoidHom) :=
    Function.Surjective.countable (f := fun q : Q => (⟨(MulAut.conj m⁻¹).toMonoidHom q, Subgroup.mem_map_of_mem _ q.2⟩ :
      Q.map (MulAut.conj m⁻¹).toMonoidHom))
      (fun x => by obtain ⟨q, hq, e⟩ := Subgroup.mem_map.1 x.2; exact ⟨⟨q, hq⟩, Subtype.ext e⟩)
  have hE' := GlobalTheory.T.normalizing_element_fundamental_domain_scaling N Q m hN hm νN E hE c hc0 hmod
  refine ⟨supMeas N Q νN, hSF, hInv, fun γ _ => hL γ, fun γ _ => hL γ, _, _,
    GlobalTheory.T.countable_transversal_measure_extension N Q Q hN covQ νN _ hmass hL E hE, GlobalTheory.T.countable_transversal_measure_extension N Q _ hN covQ₂ νN _ hmass hL _ hE', ?_, ?_, ?_⟩
  · rw [hmass, hmass]; exact hmod E
  · rw [hmass]; exact hE0
  · rw [hmass]; exact hEtop
end GlobalTheory.SupMeas
