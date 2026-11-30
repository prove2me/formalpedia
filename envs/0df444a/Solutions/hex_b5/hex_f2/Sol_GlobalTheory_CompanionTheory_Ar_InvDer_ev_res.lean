-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.InvDer.ev_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:13:35.782571+00:00
-- url     : https://prove2.me/submissions/e5511005-0b80-4b72-b9f4-0756cb38cd8a

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_7c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecMapCompAppLE
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.InvDer
variable {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G]
variable {X : Scheme.{0}} {V : X.Opens} (hV : IsAffineOpen V)
namespace GlobalTheory.CompanionTheory.Ar.InvDer
theorem _root_.solution {C : Type} [CommRing C] (y : Sp C ⟶ X) {V V' : X.Opens} (le : V' ≤ V) (h : ⊤ ≤ y ⁻¹ᵁ V)
    (h' : ⊤ ≤ y ⁻¹ᵁ V') (g : Γ(X, V)) : ev y V' h' ((X.presheaf.map (homOfLE le).op).hom g) = ev y V h g := by
  have e : (X.presheaf.map (homOfLE le).op) ≫ y.appLE V' ⊤ h' = y.appLE V ⊤ h := Scheme.Hom.map_appLE _ _ _
  show (Scheme.ΓSpecIso _).hom.hom ((y.appLE V' ⊤ h').hom ((X.presheaf.map (homOfLE le).op).hom g)) =
    (Scheme.ΓSpecIso _).hom.hom ((y.appLE V ⊤ h).hom g)
  rw [← e]
  rfl
end GlobalTheory.CompanionTheory.Ar.InvDer
