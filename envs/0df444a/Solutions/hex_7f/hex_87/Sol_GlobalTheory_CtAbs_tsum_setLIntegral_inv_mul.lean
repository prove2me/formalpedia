-- Prove2me | solution 1 for GlobalTheory.CtAbs.tsum_setLIntegral_inv_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:53:18.702156+00:00
-- url     : https://prove2.me/submissions/324bc84b-7a27-42df-9f1b-515804400515

import Mathlib
import Definitions.hex_8e.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainIndicatorTsumOne
import Definitions.hex_6d.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainSubgroupMeasureConst
import Definitions.hex_d0.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralFundamentalDomainEqConstantTerm
import Theorems.hex_a6.hex_55.Thm_GlobalTheory_CtAbs_tsum_eq_tsum_quotient
import Theorems.hex_66.hex_21.Thm_GlobalTheory_CtAbs_countable_subgroupOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped Pointwise
open GlobalTheory GlobalTheory.CtAbs
namespace GlobalTheory.CtAbs
theorem _root_.solution {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
    [MeasurableInv G] (N Γ : Subgroup G) [Countable Γ] (ν : Measure N) [ν.IsMulLeftInvariant]
    (hinv : MeasurePreserving (fun u : N => u⁻¹) ν ν)
    (hnorm : ∀ γ ∈ Γ, ∀ u ∈ N, γ * u * γ⁻¹ ∈ N)
    (hconj : ∀ γ ∈ Γ, ∀ f : G → ENNReal, Measurable f →
      ∫⁻ u, f (u.1 * γ) ∂ν = ∫⁻ u, f (γ * u.1) ∂ν)
    (𝓕 : Set N) (h𝓕 : IsFundamentalDomain (Γ.subgroupOf N) 𝓕 ν)
    (β : G → ENNReal) (hβ : Measurable β) (g : G) :
    ∑' γ : Γ, ∫⁻ u in 𝓕, β ((u : G)⁻¹ * ((γ : G) * g)) ∂ν
      = ∫⁻ u in 𝓕, ∑' γ : Γ, β ((γ : G) * u * g) ∂ν := by
  classical
  haveI := countable_subgroupOf N Γ
  have hmulN : ∀ a : N, Measurable (fun x : N => a * x) := fun a =>
    ((measurable_const_mul (a : G)).comp measurable_subtype_coe).subtype_mk
  haveI : MeasurableConstSMul (Γ.subgroupOf N) N := ⟨fun c => hmulN (c : N)⟩
  haveI : SMulInvariantMeasure (Γ.subgroupOf N) N ν := ⟨fun c s hs => by
    show ν ((fun x : N => (c : N) * x) ⁻¹' s) = ν s
    rw [← Measure.map_apply (hmulN _) hs, map_mul_left_eq_self]⟩
  set K : Subgroup Γ := N.subgroupOf Γ with hK

  let eKN : K ≃ Γ.subgroupOf N :=
    { toFun := fun k => ⟨⟨((k : Γ) : G), Subgroup.mem_subgroupOf.1 k.2⟩,
        Subgroup.mem_subgroupOf.2 (k : Γ).2⟩
      invFun := fun ε => ⟨⟨((ε : N) : G), Subgroup.mem_subgroupOf.1 ε.2⟩,
        Subgroup.mem_subgroupOf.2 (ε : N).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  haveI : Countable (Γ ⧸ K) := (QuotientGroup.mk_surjective (s := K)).countable
  have hcoset : ∀ s : Γ, ∑' k : K, ∫⁻ u in 𝓕, β ((u : G)⁻¹ * (((s * (k : Γ) : Γ) : G) * g)) ∂ν
      = ∫⁻ u in 𝓕, ∑' k : K, β ((s : G) * ((k : Γ) : G) * u * g) ∂ν := by
    intro s
    have hmemN : ∀ k : K, (s : G) * ((k : Γ) : G)⁻¹ * (s : G)⁻¹ ∈ N := fun k =>
      hnorm _ s.2 _ (N.inv_mem (Subgroup.mem_subgroupOf.1 k.2))
    have hmemΓ : ∀ k : K, (s : G) * ((k : Γ) : G)⁻¹ * (s : G)⁻¹ ∈ Γ := fun k =>
      Γ.mul_mem (Γ.mul_mem s.2 (Γ.inv_mem (k : Γ).2)) (Γ.inv_mem s.2)
    have hmemN' : ∀ ε : Γ.subgroupOf N, (s : G)⁻¹ * ((ε : N) : G)⁻¹ * (s : G) ∈ N := by
      intro ε
      have := hnorm _ (Γ.inv_mem s.2) _ (N.inv_mem (ε : N).2)
      rwa [inv_inv] at this
    have hmemΓ' : ∀ ε : Γ.subgroupOf N, (s : G)⁻¹ * ((ε : N) : G)⁻¹ * (s : G) ∈ Γ := fun ε =>
      Γ.mul_mem (Γ.mul_mem (Γ.inv_mem s.2) (Γ.inv_mem (Subgroup.mem_subgroupOf.1 ε.2))) s.2
    let e : K ≃ Γ.subgroupOf N :=
      { toFun := fun k => ⟨⟨(s : G) * ((k : Γ) : G)⁻¹ * (s : G)⁻¹, hmemN k⟩, hmemΓ k⟩
        invFun := fun ε => ⟨⟨(s : G)⁻¹ * ((ε : N) : G)⁻¹ * (s : G), hmemΓ' ε⟩,
          Subgroup.mem_subgroupOf.2 (hmemN' ε)⟩
        left_inv := fun k => Subtype.ext <| Subtype.ext <| by dsimp; group
        right_inv := fun ε => Subtype.ext <| Subtype.ext <| by dsimp; group }
    have hh : Measurable (fun v : N => β ((v : G)⁻¹ * ((s : G) * g))) :=
      hβ.comp (measurable_subtype_coe.inv.mul_const _)
    have hf2 : Measurable (fun x : G => β (x * g)) := hβ.comp (measurable_mul_const g)
    calc ∑' k : K, ∫⁻ u in 𝓕, β ((u : G)⁻¹ * (((s * (k : Γ) : Γ) : G) * g)) ∂ν
        = ∑' k : K, ∫⁻ u in 𝓕, β ((((e k • u : N)) : G)⁻¹ * ((s : G) * g)) ∂ν := by
          refine tsum_congr fun k => lintegral_congr fun u => ?_
          congr 1
          simp only [e, Equiv.coe_fn_mk, Subgroup.smul_def, smul_eq_mul, Subgroup.coe_mul]
          group
      _ = ∑' ε : Γ.subgroupOf N, ∫⁻ u in 𝓕, β ((((ε • u : N)) : G)⁻¹ * ((s : G) * g)) ∂ν :=
          e.tsum_eq (fun ε => ∫⁻ u in 𝓕, β ((((ε • u : N)) : G)⁻¹ * ((s : G) * g)) ∂ν)
      _ = ∫⁻ v, β ((v : G)⁻¹ * ((s : G) * g)) ∂ν := (h𝓕.lintegral_eq_tsum'' (fun v : N => β ((v : G)⁻¹ * ((s : G) * g)))).symm
      _ = ∫⁻ v, β ((v : G) * (s : G) * g) ∂ν := by
          have hm3 : Measurable (fun v : N => β ((v : G) * (s : G) * g)) :=
            hβ.comp ((measurable_subtype_coe.mul_const _).mul_const _)
          rw [← hinv.lintegral_comp hm3]
          refine lintegral_congr fun v => ?_
          simp only [Subgroup.coe_inv, mul_assoc]
      _ = ∫⁻ v, β ((s : G) * (v : G) * g) ∂ν := hconj s s.2 _ hf2
      _ = ∑' ε : Γ.subgroupOf N, ∫⁻ u in 𝓕, β ((s : G) * ((ε • u : N) : G) * g) ∂ν :=
          h𝓕.lintegral_eq_tsum'' (fun v : N => β ((s : G) * (v : G) * g))
      _ = ∫⁻ u in 𝓕, ∑' ε : Γ.subgroupOf N, β ((s : G) * ((ε • u : N) : G) * g) ∂ν := by
          rw [lintegral_tsum]
          intro ε
          exact (hβ.comp (((measurable_const_mul _).comp
            (measurable_subtype_coe.comp (hmulN (ε : N)))).mul_const _)).aemeasurable
      _ = ∫⁻ u in 𝓕, ∑' k : K, β ((s : G) * ((k : Γ) : G) * u * g) ∂ν := by
          refine lintegral_congr fun u => ?_
          rw [← eKN.tsum_eq]
          refine tsum_congr fun k => ?_
          simp only [eKN, Equiv.coe_fn_mk, Subgroup.smul_def, smul_eq_mul, Subgroup.coe_mul, mul_assoc]
  calc ∑' γ : Γ, ∫⁻ u in 𝓕, β ((u : G)⁻¹ * ((γ : G) * g)) ∂ν
      = ∑' q : Γ ⧸ K, ∑' k : K, ∫⁻ u in 𝓕, β ((u : G)⁻¹ * (((q.out * (k : Γ) : Γ) : G) * g)) ∂ν :=
        tsum_eq_tsum_quotient K (fun γ : Γ => ∫⁻ u in 𝓕, β ((u : G)⁻¹ * ((γ : G) * g)) ∂ν)
    _ = ∑' q : Γ ⧸ K, ∫⁻ u in 𝓕, ∑' k : K, β (((q.out : Γ) : G) * ((k : Γ) : G) * u * g) ∂ν :=
        tsum_congr fun q => hcoset q.out
    _ = ∫⁻ u in 𝓕, ∑' q : Γ ⧸ K, ∑' k : K, β (((q.out : Γ) : G) * ((k : Γ) : G) * u * g) ∂ν := by
        rw [lintegral_tsum]
        intro q
        refine (Measurable.ennreal_tsum fun k => ?_).aemeasurable
        exact hβ.comp ((measurable_subtype_coe.const_mul _).mul_const _)
    _ = ∫⁻ u in 𝓕, ∑' γ : Γ, β ((γ : G) * u * g) ∂ν := by
        refine lintegral_congr fun u => ?_
        rw [tsum_eq_tsum_quotient K (fun γ : Γ => β ((γ : G) * u * g))]
        simp only [Subgroup.coe_mul]
end GlobalTheory.CtAbs
