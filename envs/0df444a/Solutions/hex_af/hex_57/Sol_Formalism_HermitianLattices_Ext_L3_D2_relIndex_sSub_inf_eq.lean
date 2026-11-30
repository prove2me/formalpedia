-- Prove2me | solution 1 for Formalism.HermitianLattices.Ext.L3.D2.relIndex_sSub_inf_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T08:26:12.55521+00:00
-- url     : https://prove2.me/submissions/4564f825-7e3f-46f4-915c-39432aa705b8

import Definitions.hex_07.hex_43.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_SurjectiveOfNondegenerate
import Definitions.hex_aa.hex_22.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_RelIndexSSubInfEq
import Theorems.hex_27.hex_a4.Thm_Formalism_HermitianLattices_Ext_L3_D2_mul_inv_mem_iff
import Theorems.hex_16.hex_cd.Thm_Formalism_HermitianLattices_Ext_L3_D2_exists_newton
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_7a.hex_cf.Thm_Formalism_HermitianLattices_Ext_L3_D2_IA_phi_apply
import Theorems.hex_26.hex_95.Thm_Formalism_HermitianLattices_Ext_L3_D2_IA_sesq_scale
import Theorems.hex_02.hex_a1.Thm_Formalism_HermitianLattices_Ext_L3_D2_IA_star_phi
import Theorems.hex_fc.hex_bf.Thm_Formalism_HermitianLattices_Ext_L3_D2_exists_dual_bound
import Theorems.hex_ef.hex_9d.Thm_Formalism_HermitianLattices_Ext_L3_D2_exists_smul_le
import Theorems.hex_bf.hex_0c.Thm_Formalism_HermitianLattices_Ext_L3_D2_mem_sSub
import Theorems.hex_b9.hex_83.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_succ
import Theorems.hex_22.hex_a2.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_zero
import Theorems.hex_be.hex_24.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_succ
import Theorems.hex_92.hex_dd.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_zero
import Theorems.hex_20.hex_5a.Thm_Formalism_HermitianLattices_Ext_L3_HU_exists_newton
import Theorems.hex_9d.hex_cf.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_eq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_zero
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_zero



set_option autoImplicit false
open NumberField Module
noncomputable section
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.L3 Formalism.HermitianLattices.Ext.L3.D2
variable {K F : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F] [Algebra F K]
variable {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V]
namespace Formalism.HermitianLattices.Ext.L3.D2
theorem _root_.solution (hK : Formalism.HermitianLatticesTheory.IsCMUnram K) (hF : IsFixF K F)
    {h : V →ₗ⋆[K] V →ₗ[K] K} (hs : h.IsSymm) (hd : IsTotPosDef h) {A₀ : Submodule (𝓞 K) V}
    (hA₀ : Submodule.IsLattice K A₀) (hA₀i : Formalism.HermitianLatticesTheory.IsIntegralLat h A₀) {B₀ : Submodule (𝓞 K) V}
    (hB₀ : Submodule.IsLattice K B₀) (hB₀i : Formalism.HermitianLatticesTheory.IsIntegralLat h B₀) {𝔭 : Ideal (𝓞 F)} (h𝔭 : 𝔭.IsMaximal) :
    ∃ c₀ : ℕ, ∀ c ≥ c₀, ∃ k₀ : ℕ, ∀ k ≥ k₀,
      sSub h (locF 𝔭 B₀) 𝔭 (k + c) ⊓ glSub (locF 𝔭 A₀) ≤ sSub h (locF 𝔭 A₀) 𝔭 k ⊓ glSub (locF 𝔭 B₀) ∧
      sesqL (locF 𝔭 B₀) 𝔭 (k + c) ≤ sesqL (locF 𝔭 A₀) 𝔭 k ∧
      (sSub h (locF 𝔭 B₀) 𝔭 (k + c) ⊓ glSub (locF 𝔭 A₀)).relIndex
          (sSub h (locF 𝔭 A₀) 𝔭 k ⊓ glSub (locF 𝔭 B₀)) =
        (hermL (locF 𝔭 B₀) 𝔭 (k + c)).relIndex (hermL (locF 𝔭 A₀) 𝔭 k) := by
  obtain ⟨r, hr⟩ := exists_smul_le hA₀ hB₀ h𝔭
  obtain ⟨r', hr'⟩ := exists_smul_le hB₀ hA₀ h𝔭
  obtain ⟨e, he⟩ := exists_dual_bound hK hF hs hd hA₀ h𝔭
  refine ⟨2 * r, fun c hc => ⟨c + 2 * e + 2 * r' + r + r' + 1, fun k hk => ?_⟩⟩

  have hGA : ∀ {X : V ≃ₗ[K] V}, X ∈ sSub h (locF 𝔭 A₀) 𝔭 k ⊓ glSub (locF 𝔭 B₀) →
      X ∈ glSub (locF 𝔭 A₀) ∧ X ∈ glSub (locF 𝔭 B₀) := fun hX =>
    ⟨(mem_sSub.mp (Subgroup.mem_inf.mp hX).1).1, (Subgroup.mem_inf.mp hX).2⟩
  have hphiA : ∀ {X : V ≃ₗ[K] V}, X ∈ sSub h (locF 𝔭 A₀) 𝔭 k ⊓ glSub (locF 𝔭 B₀) →
      IA.phi h X ∈ hermL (locF 𝔭 A₀) 𝔭 k := by
    intro X hX
    refine ⟨fun x y => IA.star_phi hs X x y, fun x hx y hy => ?_⟩
    rw [IA.phi_apply]
    exact (mem_sSub.mp (Subgroup.mem_inf.mp hX).1).2 x hx y hy
  have hsesq : sesqL (locF 𝔭 B₀) 𝔭 (k + c) ≤ sesqL (locF 𝔭 A₀) 𝔭 k := fun s hs' =>
    IA.sesq_scale hF h𝔭 hr s (n := k) (m := k + c) (by omega) hs'
  have hHG : sSub h (locF 𝔭 B₀) 𝔭 (k + c) ⊓ glSub (locF 𝔭 A₀) ≤
      sSub h (locF 𝔭 A₀) 𝔭 k ⊓ glSub (locF 𝔭 B₀) := by
    intro X hX
    obtain ⟨hXB, hXA⟩ := Subgroup.mem_inf.mp hX
    obtain ⟨hXBgl, hXBv⟩ := mem_sSub.mp hXB
    refine Subgroup.mem_inf.mpr ⟨mem_sSub.mpr ⟨hXA, fun x hx y hy => ?_⟩, hXBgl⟩
    have := IA.sesq_scale hF h𝔭 hr (IA.phi h X) (n := k) (m := k + c) (by omega)
      (fun x hx y hy => by rw [IA.phi_apply]; exact hXBv x hx y hy) x hx y hy
    rwa [IA.phi_apply] at this
  refine ⟨hHG, hsesq, ?_⟩
  set G := sSub h (locF 𝔭 A₀) 𝔭 k ⊓ glSub (locF 𝔭 B₀) with hGdef
  set H := sSub h (locF 𝔭 B₀) 𝔭 (k + c) ⊓ glSub (locF 𝔭 A₀) with hHdef
  set HA := hermL (locF 𝔭 A₀) 𝔭 k with hHAdef
  set HB := hermL (locF 𝔭 B₀) 𝔭 (k + c) with hHBdef

  have key : ∀ X Y : G, (QuotientGroup.mk X : G ⧸ H.subgroupOf G) = QuotientGroup.mk Y ↔
      IA.phi h (X : V ≃ₗ[K] V)⁻¹ - IA.phi h (Y : V ≃ₗ[K] V)⁻¹ ∈ HB := by
    intro X Y
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
    have hX := hGA (inv_mem X.2)
    have hY := hGA (inv_mem Y.2)
    have := mul_inv_mem_iff hs (𝔭 := 𝔭) (n := k + c) hX.1 hX.2 hY.1 hY.2
    rw [inv_inv] at this
    rw [← this]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    try exact Iff.rfl
  have hmk : ∀ X : G, IA.phi h (X : V ≃ₗ[K] V)⁻¹ ∈ HA := fun X => hphiA (inv_mem X.2)
  have keyA : ∀ a b : HA, (QuotientAddGroup.mk a : HA ⧸ HB.addSubgroupOf HA) = QuotientAddGroup.mk b ↔
      (a : V →ₗ⋆[K] V →ₗ[K] K) - b ∈ HB := by
    intro a b
    rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_add,
      AddSubgroup.coe_neg]
    constructor
    · intro hab
      have := HB.neg_mem hab
      rwa [neg_add_eq_sub, neg_sub] at this
    · intro hab
      have := HB.neg_mem hab
      rwa [neg_sub, sub_eq_neg_add] at this
  let f : G ⧸ H.subgroupOf G → HA ⧸ HB.addSubgroupOf HA :=
    Quotient.lift (fun X : G => (QuotientAddGroup.mk ⟨_, hmk X⟩ : HA ⧸ HB.addSubgroupOf HA))
      (fun X Y hXY => (keyA _ _).mpr ((key X Y).mp (Quotient.sound hXY)))
  have hinj : Function.Injective f := by
    intro q₁ q₂
    induction q₁ using QuotientGroup.induction_on with
    | H X =>
    induction q₂ using QuotientGroup.induction_on with
    | H Y =>
    intro hXY
    exact (key X Y).mpr ((keyA _ _).mp hXY)
  have hsurj : Function.Surjective f := by
    intro q
    induction q using QuotientAddGroup.induction_on with
    | H Z =>
    obtain ⟨X, hXG, hXZ⟩ := exists_newton hK hF hs hd hA₀ hA₀i hB₀ h𝔭 hr hr' he (c := c) (k := k)
      (by omega) Z.2
    refine ⟨QuotientGroup.mk ⟨X⁻¹, inv_mem hXG⟩, ?_⟩
    show (QuotientAddGroup.mk ⟨_, hmk ⟨X⁻¹, inv_mem hXG⟩⟩ : HA ⧸ HB.addSubgroupOf HA) =
      QuotientAddGroup.mk Z
    rw [keyA]
    simpa only [inv_inv] using hXZ
  show Nat.card (G ⧸ H.subgroupOf G) = Nat.card (HA ⧸ HB.addSubgroupOf HA)
  exact Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)
end Formalism.HermitianLattices.Ext.L3.D2
