-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.framepf_hh_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:27:19.659852+00:00
-- url     : https://prove2.me/submissions/dcce592d-42b7-4dc1-a331-14ae67f67afa

import Definitions.hex_8b.hex_4f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfPhi
import Definitions.hex_ab.hex_8f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_InvLiftPfA
import Definitions.hex_eb.hex_95.Def_Formalism_SharpRestriction_LevelLetterCocycles_ClassMapStep
import Definitions.hex_92.hex_63.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfNat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {W : LocWach PD LL O v n}
variable {T₁ T₂ : LocLat G Qp LL O} (f : LatHom T₁.L T₂.L)
    (hfN : ∀ x ∈ W.N T₁, W.map f x ∈ W.N T₂) (π' : LetA O n) (c : ZMod n)
namespace Formalism.MainNotions.N.Ln34
theorem _root_.solution (M : ℕ) (lσ : O)
    (hinj : ∀ x ∈ PiNS W T₂ π' 1, W.γD T₂ W.gam x - x ∈ PiNS W T₂ π' M → x ∈ PiNS W T₂ π' M)
    (hh₁ : LcQ W T₁ π' c →ₗ[O] W.DD T₁) (hh₂ : LcQ W T₂ π' c →ₗ[O] W.DD T₂)
    (hγ₁ : ∀ ℓ, W.γD T₁ W.gam (hh₁ ℓ) - hh₁ ℓ ∈ PiNS W T₁ π' M)
    (hγ₂ : ∀ ℓ, W.γD T₂ W.gam (hh₂ ℓ) - hh₂ ℓ ∈ PiNS W T₂ π' M)
    (hm₁ : ∀ z hz, hh₁ (mkL W T₁ π' c z hz) - lσ • z ∈ PiNS W T₁ π' 1)
    (hm₂ : ∀ z hz, hh₂ (mkL W T₂ π' c z hz) - lσ • z ∈ PiNS W T₂ π' 1) (ℓ : LcQ W T₁ π' c) :
    hh₂ (framepf_Lmap f hfN π' c ℓ) - W.map f (hh₁ ℓ) ∈ PiNS W T₂ π' M := by
  apply hinj
  · obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ ℓ
    have h1 := hm₂ _ (framepf_map_NcS f hfN (c - 1) hz)
    have h2 := framepf_map_PiNS f hfN π' 1 (hm₁ z hz)
    have h3 := Submodule.sub_mem _ h1 h2
    rw [map_sub, LinearMap.map_smul_of_tower, sub_sub_sub_cancel_right] at h3
    exact h3
  · have h3 := Submodule.sub_mem _ (hγ₂ (framepf_Lmap f hfN π' c ℓ)) (framepf_map_PiNS f hfN π' M (hγ₁ ℓ))
    rw [map_sub, W.map_γ] at h3
    rw [map_sub]
    convert h3 using 1
    abel
end Formalism.MainNotions.N.Ln34
