-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.LevelExpansions.combine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:42:40.39413+00:00
-- url     : https://prove2.me/submissions/c32226bb-cd60-4b0c-826c-1c2c20f1fdae

import Definitions.hex_7e.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ExpansionLowCoeffsIntegral
import Definitions.hex_c1.hex_79.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_PiNSOfPi
import Definitions.hex_4c.hex_01.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelFPfB
import Definitions.hex_65.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_TmulMkLMemInvLOfValAtMemFilC
import Theorems.hex_c9.hex_ff.Thm_Formalism_MainNotions_N_Ln34_UnivLinkPf_univLinkPf_JP
import Theorems.hex_54.hex_d4.Thm_Formalism_MainNotions_N_Ln34_UnivLinkPf_univLinkPf_PiNS_anti


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.LevelExpansions
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.DescentValuation TensorProduct
open Formalism.MainNotions.N.Ln34.UnivLinkPf PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
variable {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L)
    {Pt : ZMod n → LL → (K →ₐ[Qp] LL) → Prop} {π' Eπ : LetA O n} {h' M σ : ℕ} {c : ZMod n}
    {α : FrA W π' Eπ h' M c} {β : FrB W π' Eπ h' M c}
variable (hfr : IsFrame W Pt π' Eπ h' M σ c α β) (hc1 : IsCrys PD T₁.ρ) (hc2 : IsCrys PD T₂.ρ)
    (hj1 : ∀ τ, JumpsInV PD T₁.ρ τ (Set.Icc (-(h' : ℤ)) h'))
    (hj2 : ∀ τ, JumpsInV PD T₂.ρ τ (Set.Icc (-(h' : ℤ)) h'))
    (hMF1 : ModelF W T₁ Pt π' Eπ h' M c α β) (hMF2 : ModelF W T₂ Pt π' Eπ h' M c α β) (hM : 1 ≤ M)
include hMF2 hM
namespace Formalism.MainNotions.N.Ln34.LevelExpansions
theorem _root_.solution (ρ y : ℕ) (o : O) (X XK XN : ↥(LamLA W T₂ π' Eπ h' c ⊤))
    (hX : ((PD.p : ℕ) : O) ^ y • X = o • XK + XN)
    (hK : ∀ z hz, α T₂ XK = mkP W T₂ π' Eπ h' M c z hz → LiftsBy W F π' Eπ h' ρ c z)
    (hN : ∀ z hz, α T₂ XN = mkP W T₂ π' Eπ h' M c z hz → LiftsBy W F π' Eπ h' ρ c z)
    (z : W.DD T₂) (hz : z ∈ LamPS W T₂ Eπ h' c) (hα : α T₂ X = mkP W T₂ π' Eπ h' M c z hz)
    (hzI : z ∈ InvS W T₂ π' Eπ h' 1 c) : LiftsBy W F π' Eπ h' (ρ + y) c z := by
  obtain ⟨zK, hzK⟩ := Submodule.Quotient.mk_surjective _ (α T₂ XK)
  obtain ⟨zN, hzN⟩ := Submodule.Quotient.mk_surjective _ (α T₂ XN)
  obtain ⟨-, wK, hwK, hK'⟩ := hK zK zK.2 hzK.symm
  obtain ⟨-, wN, hwN, hN'⟩ := hN zN zN.2 hzN.symm
  have h1 := congrArg (α T₂) hX
  rw [map_smul, map_add, map_smul, hα, ← hzK, ← hzN] at h1
  have hJ : Submodule.Quotient.mk (((PD.p : ℕ) : O) ^ y • (⟨z, hz⟩ : ↥(LamPS W T₂ Eπ h' c)) -
      (o • zK + zN)) = (0 : QLamP W T₂ π' Eπ h' M c) := by
    rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, Submodule.Quotient.mk_add,
      Submodule.Quotient.mk_smul, sub_eq_zero]
    exact h1
  have hP : ((PD.p : ℕ) : O) ^ y • z - (o • (zK : W.DD T₂) + zN) ∈ PiNS W T₂ π' 1 :=
    univLinkPf_PiNS_anti W T₂ π' hM (univLinkPf_JP W T₂ hMF2 hM _ hJ)
  refine ⟨hzI, o • wK + wN, Submodule.add_mem _ (Submodule.smul_mem _ _ hwK) hwN, ?_⟩
  have h2 := Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ (((PD.p : ℕ) : O) ^ ρ) hP) (Submodule.smul_mem _ o hK')) hN'
  convert h2 using 1
  rw [map_add, LinearMap.map_smul_of_tower, pow_add]
  module
end Formalism.MainNotions.N.Ln34.LevelExpansions
