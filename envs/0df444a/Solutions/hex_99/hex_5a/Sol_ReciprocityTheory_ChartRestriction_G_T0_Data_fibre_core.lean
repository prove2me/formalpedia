-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.T0.Data.fibre_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T09:40:56.199148+00:00
-- url     : https://prove2.me/submissions/a3a4e6f7-4d9a-4c17-bff8-011c63c09ec2

import Definitions.hex_ca.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_KTFiniteDimensional
import Definitions.hex_ec.hex_37.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_SacSuccAbove
import Theorems.hex_62.hex_b6.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_emb_mem_ST
import Theorems.hex_6f.hex_a9.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_emb_ext
import Theorems.hex_d3.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_exists_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.T0
open NumberField MvPolynomial
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]
  {Ω : ι → Type} [∀ c, Field (Ω c)] [∀ c, Algebra K (Ω c)]
  {WT : Type} [AddCommGroup WT]
  {A : ι → Type} [∀ c, CommRing (A c)] [∀ c, Algebra (Ω c) (A c)] [∀ c, Algebra K (A c)]
  [∀ c, Algebra (𝓞 K) (A c)]
  {𝒜 : (c : ι) → WT → Submodule (Ω c) (A c)}
open ReciprocityTheory.ChartRestriction.G.T0.Data
variable (d : Data K ι Ω WT A)
variable (hd : d.AxH 𝒜) (h : d.S1) (c : ι) (sg : K →+* ℂ) (pt : TVar d.D d.N → ℂ)
  (hpt : ∀ q : MvPolynomial (TVar d.D d.N) K, q ≠ 0 → eval₂ sg pt q ≠ 0)
include hd
namespace ReciprocityTheory.ChartRestriction.G.T0.Data
theorem _root_.solution :
    letI : Algebra (KTf K d.D d.N) (OmS (Ω c) d.D d.N) := (d.KTtoS h c).toAlgebra
    letI : Algebra (KTf K d.D d.N) ℂ := (tauPev sg pt hpt).toAlgebra
    Function.Injective (fun σ : OmS (Ω c) d.D d.N →ₐ[KTf K d.D d.N] ℂ =>
        (σ : OmS (Ω c) d.D d.N →+* ℂ).comp (algebraMap (Ω c) (OmS (Ω c) d.D d.N))) ∧
      Set.range (fun σ : OmS (Ω c) d.D d.N →ₐ[KTf K d.D d.N] ℂ =>
        (σ : OmS (Ω c) d.D d.N →+* ℂ).comp (algebraMap (Ω c) (OmS (Ω c) d.D d.N))) =
        d.ST c sg (fun i j => pt (i.succ, j)) := by
  letI : Algebra (KTf K d.D d.N) (OmS (Ω c) d.D d.N) := (d.KTtoS h c).toAlgebra
  letI : Algebra (KTf K d.D d.N) ℂ := (tauPev sg pt hpt).toAlgebra
  have hcomm : ∀ σ : OmS (Ω c) d.D d.N →ₐ[KTf K d.D d.N] ℂ,
      (σ : OmS (Ω c) d.D d.N →+* ℂ).comp (d.KTtoS h c) = tauPev sg pt hpt :=
    fun σ => RingHom.ext fun z => σ.commutes z
  refine ⟨fun σ₁ σ₂ he => ?_, ?_⟩
  · apply AlgHom.coe_ringHom_injective
    exact d.emb_ext h c sg pt hpt _ _ (hcomm σ₁) (hcomm σ₂) he
  · ext P
    constructor
    · rintro ⟨σ, rfl⟩
      exact d.emb_mem_ST hd h c sg pt hpt _ (hcomm σ)
    · intro hP
      obtain ⟨σ, h1, h2⟩ := d.exists_emb hd h c sg pt hpt P hP
      exact ⟨{ σ with commutes' := fun z => RingHom.congr_fun h1 z }, h2⟩
end ReciprocityTheory.ChartRestriction.G.T0.Data
