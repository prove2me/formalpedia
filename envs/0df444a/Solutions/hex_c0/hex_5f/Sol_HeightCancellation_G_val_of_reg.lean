-- Prove2me | solution 1 for HeightCancellation.G.val_of_reg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T11:58:59.380969+00:00
-- url     : https://prove2.me/submissions/c028a896-a6fb-4541-b97c-860370e0ba3b

import Definitions.hex_14.hex_72.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_SingSt
import Definitions.hex_3f.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptFiniteExtension
import Definitions.hex_24.hex_05.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GramMatrixTwoFrames
import Definitions.hex_57.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemAbLocusIff
import Definitions.hex_06.hex_83.Def_Development_WeilBound_CoreStatements_JacobiBlockDeterminants_ExistsColFrame
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_88.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_ne_zero
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open HeightCancellation HeightCancellation.G
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open SquareStatements.Sing
open scoped ComplexOrder
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {z : Spec (CommRingCat.of ℂ) ⟶ X}
  {r : ℕ}
namespace HeightCancellation.G
theorem _root_.solution {A A' : Matrix (Fin r) (Fin r) Ω} (hξ : IsCptGen ξ) (hz : genPt ξ ⤳ centre z)
    (hA : ∀ p q, A p q ∈ regAt ξ ⟨centre z, hz⟩) (hA' : ∀ p q, A' p q ∈ regAt ξ ⟨centre z, hz⟩) (e : A' * A = 1) :
    ∃ h : Matrix (Fin r) (Fin r) ℂ, h.det ≠ 0 ∧ ∀ p q, ValAt ξ z (A p q) (h p q) := by
  choose s hs using hA
  choose s' hs' using hA'
  let S : Matrix (Fin r) (Fin r) (X.presheaf.stalk (centre z)) := Matrix.of s
  let S' : Matrix (Fin r) (Fin r) (X.presheaf.stalk (centre z)) := Matrix.of s'
  let g : X.presheaf.stalk (centre z) →+* Ω := genMap ξ ⟨centre z, hz⟩
  let φ : X.presheaf.stalk (centre z) →+* ℂ := (Scheme.stalkClosedPointTo z).hom
  have e1 : S.map g = A := by ext p q; exact hs p q
  have e2 : S'.map g = A' := by ext p q; exact hs' p q
  have e3 : S' * S = 1 := by
    have : (S' * S).map g = (1 : Matrix (Fin r) (Fin r) (X.presheaf.stalk (centre z))).map g := by
      rw [Matrix.map_mul, e1, e2, e, Matrix.map_one _ (map_zero _) (map_one _)]
    ext p q
    exact hξ.inj ⟨centre z, hz⟩ (congrFun (congrFun this p) q)
  have e4 : S'.map φ * S.map φ = 1 := by
    rw [← Matrix.map_mul, e3, Matrix.map_one _ (map_zero _) (map_one _)]
  exact ⟨S.map φ, (Matrix.isUnit_det_of_left_inverse e4).ne_zero, fun p q => ⟨hz, s p q, hs p q, rfl⟩⟩
end HeightCancellation.G
