-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HodgeChar0.weilIs_one_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:31:30.849648+00:00
-- url     : https://prove2.me/submissions/53d58cf9-dae9-4d1a-b520-d8be7e6c17a2

import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_8d.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorGenericStatement
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_04.hex_dc.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RegularUnitPoints
import Definitions.hex_5e.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptAwayFromPrimes
import Theorems.hex_ec.hex_ac.Thm_GlobalTheory_CompanionTheory_Ar_HodgeChar0_exists_theta_one
import Theorems.hex_cd.hex_72.Thm_GlobalTheory_CommutatorPairing_commIsOf_iff
import Theorems.hex_ee.hex_64.Thm_GlobalTheory_CommutatorPairing_gm_unitRes
import Theorems.hex_ea.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_ArithVariety_exists_chart_5599c818fd08
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_e5.hex_5d.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_inj
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeChar0
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.CommutatorPairing
attribute [local instance] Over.cartesianMonoidalCategory
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left} {k : ℤ}
namespace GlobalTheory.CompanionTheory.Ar.HodgeChar0
theorem _root_.solution (hL : L.IsLB) {T : Over S} {y : T ⟶ A} {c : Γ(T.left, ⊤)ˣ}
    (H : WeilIs A L k 1 y c) : c = 1 := by
  refine unit_ext fun p _ => ?_
  obtain ⟨V, hp, ⟨_, θy, _, hy⟩, hc⟩ := H p
  obtain ⟨θ, h1, hθ⟩ := exists_theta_one (k := k) (A := A) hL (overRes V)
  have hC := hc θ θy (by rw [h1, comp_one]) hy
  rw [commIsOf_iff hL] at hC
  let z : (overRes V).left := ⟨p, hp⟩
  choose J hJ using fun ψ : (overRes V).left ⟶ A.left => exists_chart hL (ψ z)
  have hJ' : Good L z J := hJ
  have h2 := hC (overRes V) (𝟙 _) 1 z J hJ'
  rw [commVal, hθ _ _ _ _ _ hJ', hθ _ _ _ _ _ hJ', h1, comp_one, _root_.one_mul, _root_.one_mul, _root_.mul_one,
    mul_inv_cancel] at h2
  have g : gm (V.ι) z ⊤ c = gm (V.ι) z ⊤ 1 := by
    rw [map_one]
    refine Eq.trans ?_ h2.symm
    exact ((gm_unitRes V c (𝟙 _) z).trans (by rw [Category.id_comp])).symm
  exact gm_inj V.ι z (U := ⊤) (U' := ⊤) (show V.ι z ∈ (⊤ : T.left.Opens) from trivial)
    (show V.ι z ∈ (⊤ : T.left.Opens) from trivial) g
end GlobalTheory.CompanionTheory.Ar.HodgeChar0
