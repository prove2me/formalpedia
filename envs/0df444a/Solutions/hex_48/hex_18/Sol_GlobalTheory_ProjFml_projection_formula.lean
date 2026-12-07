-- Prove2me | solution 1 for GlobalTheory.ProjFml.projection_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:22:31.530467+00:00
-- url     : https://prove2.me/submissions/b65d59df-688b-46c9-908a-827dd429816c

import Mathlib
import Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
import Definitions.hex_0c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteCohOfForallModification
import Definitions.hex_67.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualPullback
import Definitions.hex_31.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistHomModuleIsoStatement
import Definitions.hex_5b.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PushforwardHomAdjunctionIsoStatement
import Definitions.hex_6d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PushforwardTwistHomDualIso
import Theorems.hex_29.hex_a1.Thm_GlobalTheory_ProjFml_nonempty_iso_dual
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_0b.hex_16.Thm_GlobalTheory_VB_IsVB_isIso_toBidual_of_local_frames
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_2c.hex_ac.Thm_GlobalTheory_VB_IsVB_twist
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (toMod)
open GlobalTheory.VB
open GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
open GlobalTheory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ProjFml
namespace GlobalTheory.ProjFml
theorem _root_.solution : ∀ (X Y : Scheme.{0}) (ρ : Y ⟶ X) (E : X.Modules) (r : ℕ), IsVB E r → ∀ (M : LB Y), M.IsLB → Nonempty ((Scheme.Modules.pushforward ρ).obj (twist ((Scheme.Modules.pullback ρ).obj E) M) ≅ homMod (dual E) ((Scheme.Modules.pushforward ρ).obj (twist (structureModule Y) M))) ∧ Nonempty ((Scheme.Modules.pushforward ρ).obj (twist ((Scheme.Modules.pullback ρ).obj (dual E)) M) ≅ homMod E ((Scheme.Modules.pushforward ρ).obj (twist (structureModule Y) M))) := by
  intro X Y ρ E r h M _
  refine ⟨nonempty_iso_dual X Y ρ E r h M, ?_⟩
  have := h.isIso_toBidual_of_local_frames
  obtain ⟨e⟩ := nonempty_iso_dual X Y ρ (dual E) r h.dual M
  exact ⟨e ≪≫ homIsoLeft (asIso (cartierDualToBidual E)).symm _⟩
end GlobalTheory.ProjFml
