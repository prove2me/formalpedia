-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.FinFrame.val_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:50:38.951242+00:00
-- url     : https://prove2.me/submissions/aed08c76-155c-4244-bd76-08d1ce026171

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_da.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsValues
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_9f.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeDominantCompat
import Definitions.hex_3c.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianPartLatticeEigenCompat
import Theorems.hex_92.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_smul
import Theorems.hex_84.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_smul
import Theorems.hex_35.hex_90.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_pt_smul
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.PtHt
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.PtHt GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.FinFrame
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X} {G : Over X} [GrpObj G]
  {Li : Type} [AddCommGroup Li] [Module Ω Li]
variable {F : Type} [Field F] {w : Sp F ⟶ X} {V : Type} [AddCommGroup V] [Module F V]
  {M : LieModel G ξ Li} {ML : LieModel G w V}
namespace GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.FinFrame
theorem _root_.solution {a : Ω} {r : F} {e : Li} {x : V} (ha : ValAt ξ w a r) (he : M.ValAt w e (ML.pt x)) :
    M.ValAt w (a • e) (ML.pt (r • x)) := by
  obtain ⟨h, σ, rfl, rfl⟩ := ha
  rw [ML.pt_smul]
  exact he.smul h σ
end GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.FinFrame
