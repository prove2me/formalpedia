-- Prove2me | solution 1 for GlobalTheory.Cris.ChernExists.exists_isChern
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:12:35.940037+00:00
-- url     : https://prove2.me/submissions/918d6281-2d78-42be-a1ec-e7b1f0d6ab1d

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_36.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineH2SmallCoverBijectiveStatement
import Definitions.hex_37.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DpExpEqSumRangeOfVanish
import Definitions.hex_e8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration
import Definitions.hex_22.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsChernExistsUniqueAndIso
import Theorems.hex_e1.hex_c4.Thm_GlobalTheory_Cris_ChernExists_exists_cocycle
import Theorems.hex_9f.hex_aa.Thm_GlobalTheory_Cris_ChernExists_evalAt_spMap
import Theorems.hex_33.hex_01.Thm_GlobalTheory_Cris_ChernExists_evU_cocycle
import Theorems.hex_d8.hex_15.Thm_GlobalTheory_T_crystalline_H2_small_cover_bijective
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
open GlobalTheory GlobalTheory.Cris GlobalTheory.Cris.ChernExists
variable {R : Type} [CommRing R] {I : Ideal R} {γ : DividedPowers I} {X : Scheme.{0}} {s : X ⟶ Sp R}
universe v u
variable {C : Type u} [Category.{v} C] (G : C ⥤ Thick γ s)
namespace GlobalTheory.Cris.ChernExists
theorem _root_.solution (L : LB X) (hL : L.IsLB) : ∃ z, IsChern γ s L z := by
  let i : (IsSmall γ s L.U).FullSubcategory → L.ι := fun T ↦ T.property.choose
  have hi : ∀ T, ⊤ ≤ T.obj.x ⁻¹ᵁ L.U (i T) := fun T ↦ T.property.choose_spec
  obtain ⟨u, ℓ, h1, h2⟩ := exists_cocycle (IsSmall γ s L.U).ι
    (fun T T' φ ↦ evalAt T'.obj.x (L.U (i T') ⊓ L.U (i T))
      (le_inf (hi T') (φ.hom.le_preimage (hi T))) (L.g (i T') (i T)).val)
    (fun T T' φ ↦ (Units.isUnit _).map _) fun T T' T'' φ ψ ↦ by
      have e := congrArg Units.val (evU_cocycle T''.obj.x hL (hi T'') (ψ.hom.le_preimage (hi T'))
        ((φ ≫ ψ).hom.le_preimage (hi T)))
      refine e.symm.trans ((mul_comm _ _).trans ?_)
      exact congrArg₂ (· * ·) (evalAt_spMap ψ.hom.φ₀ T'.obj.x T''.obj.x ψ.hom.pt _ _ _).symm rfl
  obtain ⟨z, hz⟩ := (GlobalTheory.T.crystalline_H2_small_cover_bijective R I γ X s L.ι L.U hL.cover).2 (CatCoh.H2.mk _ ℓ)
  exact ⟨z, i, hi, u, ℓ, h1, h2, hz⟩
end GlobalTheory.Cris.ChernExists
