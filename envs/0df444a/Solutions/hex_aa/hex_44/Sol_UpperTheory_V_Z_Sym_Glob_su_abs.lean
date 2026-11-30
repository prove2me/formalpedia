-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Glob.su_abs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:22:58.071191+00:00
-- url     : https://prove2.me/submissions/887048d8-1a4e-43a4-88fa-38c085383e40

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_c1.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_FormsFin
import Definitions.hex_57.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinSUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace UpperTheory.V.Z.Sym.Glob
open NumberField IsDedekindDomain Matrix
private theorem fin_reps {A X : Type} [Finite X] (φ : A → X) (r : A → A → Prop) (h : ∀ a b, φ a = φ b → r a b) :
    ∃ S : Finset A, ∀ a, ∃ s ∈ S, r s a := by
  classical
  have hf : (Set.range fun x : Set.range φ => x.2.choose).Finite := Set.finite_range _
  refine ⟨hf.toFinset, fun a => ⟨(⟨φ a, a, rfl⟩ : Set.range φ).2.choose, hf.mem_toFinset.2 ⟨_, rfl⟩, h _ _ ?_⟩⟩
  exact (⟨φ a, a, rfl⟩ : Set.range φ).2.choose_spec
section Local
variable {K : Type} [Field K] {Δ : K}
end Local
section Global
variable {F : Type} [Field F] [NumberField F] {Δ : F}
end Global
end UpperTheory.V.Z.Sym.Glob
end
end

set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Glob
open NumberField IsDedekindDomain Matrix
namespace UpperTheory.V.Z.Sym.Glob
theorem _root_.solution {Γ G X : Type} [Group Γ] [Group G] [Finite X] (ι : Γ →* G) (Γ₁ : Subgroup Γ) (N K U : Subgroup G) [hN : N.Normal]
    (h₁ : ∀ γ ∈ Γ₁, ι γ ∈ N) (hU : U.relIndex K ≠ 0)
    (hcls : ∃ Y : Finset G, ∀ g, ∃ γ, ∃ y ∈ Y, ∃ k ∈ K, g = ι γ * y * k) (x : G) (P : Γ → Prop) (c : Γ → X)
    (hP : ∀ γ, ∀ k ∈ K, ∀ y, ι γ * (y * k * y⁻¹) ∈ N → P γ)
    (hc : ∀ γ γ', P γ → P γ' → c γ = c γ' → ∃ z, ι z ∈ K ∧ ι z ∈ Subgroup.center G ∧ γ' * γ⁻¹ * z⁻¹ ∈ Γ₁) :
    ∃ S : Finset N, ∀ g : N, ∃ γ ∈ Γ₁, ∃ s ∈ S, ∃ u : N, x⁻¹ * u * x ∈ U ∧ (g : G) = ι γ * s * u := by
  classical
  obtain ⟨Y, hY⟩ := hcls
  choose γ y hy k hk e using fun g : N => hY (g * x)
  let yy : N → Y := fun g => ⟨y g, hy g⟩
  let b : N → N := fun g => Function.invFun yy (yy g)
  have hb : ∀ g, y (b g) = y g := fun g => congrArg Subtype.val (Function.invFun_eq (f := yy) ⟨g, rfl⟩)
  have rel : ∀ g g' : N, y g = y g' → (g' : G) = ι (γ g' * (γ g)⁻¹) * g * (x * ((k g)⁻¹ * k g') * x⁻¹) := by
    intro g g' h
    have e1 : (g : G) = ι (γ g) * y g * k g * x⁻¹ := by rw [← e g]; group
    have e2 : (g' : G) = ι (γ g') * y g * k g' * x⁻¹ := by rw [h, ← e g']; group
    rw [map_mul, map_inv, e1, e2]; group
  have hPg : ∀ g, P (γ g * (γ (b g))⁻¹) := by
    intro g
    refine hP _ _ (mul_mem (inv_mem (hk (b g))) (hk g)) x ?_
    have h := rel (b g) g (hb g)
    have h2 := mul_mem (inv_mem (hN.conj_mem _ (b g).2 (ι (γ g * (γ (b g))⁻¹)))) g.2
    convert h2 using 1
    conv_rhs => rw [h]
    group
  obtain ⟨S₁, hS₁⟩ := fin_reps (fun g : N => (yy g, c (γ g * (γ (b g))⁻¹)))
    (fun g g' => ∃ δ ∈ Γ₁, ∃ w ∈ K, (g' : G) = ι δ * g * (x * w * x⁻¹)) (by
      intro g g' h
      have h1 : yy g = yy g' := congrArg Prod.fst h
      have hbb : b g = b g' := by simp only [b, h1]
      obtain ⟨z, hz, hzc, hz1⟩ := hc _ _ (hPg g) (hPg g') (congrArg Prod.snd h)
      refine ⟨_, hz1, ι z * ((k g)⁻¹ * k g'), mul_mem hz (mul_mem (inv_mem (hk g)) (hk g')), ?_⟩
      have hcm := Subgroup.mem_center_iff.1 hzc ((g : G) * x)
      have := rel g g' (congrArg Subtype.val h1)
      rw [hbb]
      calc (g' : G) = ι (γ g' * (γ g)⁻¹) * (ι z)⁻¹ * (ι z * (g * x)) * ((k g)⁻¹ * k g') * x⁻¹ := by
            conv_lhs => rw [this]
            group
        _ = _ := by
            rw [← hcm]
            simp only [map_mul, map_inv]
            group)
  choose s hs δ hδ w hw e' using hS₁
  have : Finite (K ⧸ U.subgroupOf K) := by
    have : (U.subgroupOf K).FiniteIndex := ⟨hU⟩
    infer_instance
  obtain ⟨S, hS⟩ := fin_reps (fun g : N => ((⟨s g, hs g⟩ : S₁), ((⟨w g, hw g⟩ : K) : K ⧸ U.subgroupOf K)))
    (fun g g' => ∃ δ ∈ Γ₁, ∃ u : N, x⁻¹ * u * x ∈ U ∧ (g' : G) = ι δ * g * u) (by
      intro g g' h
      have h1 : s g = s g' := congrArg Subtype.val (congrArg Prod.fst h)
      have h2 : (w g)⁻¹ * w g' ∈ U := Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (congrArg Prod.snd h :
        ((⟨w g, hw g⟩ : K) : K ⧸ U.subgroupOf K) = (⟨w g', hw g'⟩ : K)))
      have h3 : (g' : G) = ι (δ g' * (δ g)⁻¹) * g * (x * ((w g)⁻¹ * w g') * x⁻¹) := by
        conv_lhs => rw [e' g', ← h1]
        conv_rhs => rw [e' g]
        simp only [map_mul, map_inv]
        group
      have h4 := mul_mem (hδ g') (inv_mem (hδ g))
      refine ⟨_, h4, ⟨x * ((w g)⁻¹ * w g') * x⁻¹, ?_⟩, ?_, h3⟩
      · have h5 := mul_mem (inv_mem (mul_mem (h₁ _ h4) g.2)) g'.2
        convert h5 using 1
        conv_rhs => rw [h3]
        group
      · convert h2 using 1
        group)
  refine ⟨S, fun g => ?_⟩
  obtain ⟨s, hs, δ, hδ, u, hu, e⟩ := hS g
  exact ⟨δ, hδ, s, hs, u, hu, e⟩
end UpperTheory.V.Z.Sym.Glob
