-- Prove2me | solution 1 for GlobalTheory.ShFam.KitCheck.normDet_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:10:46.716483+00:00
-- url     : https://prove2.me/submissions/88eb826a-ee50-4831-a73a-3e92673a2505

import Mathlib
import Definitions.hex_3c.hex_a3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsKitWithKitWith
import Definitions.hex_12.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SSupCompSecId
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReferenceMetricMulDualEqOne
import Definitions.hex_79.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagNonempty
import Definitions.hex_9f.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyToroidalBoundaryDataOfSncStatement
import Definitions.hex_31.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBoundaryOfTorusDataStatement
import Definitions.hex_e3.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAt
import Definitions.hex_90.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NatCastMemNonunitsOfInduces
import Definitions.hex_74.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBettiOfFlatStatement
import Definitions.hex_e4.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlatSectionIsFlatStatement
import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne
import Definitions.hex_93.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotMemPlaceholder
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_a8.hex_6e.Thm_GlobalTheory_WeightFamily_Reading_Isometric_cast
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.Toroidal GlobalTheory.TrueGeo GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.ProjVar GlobalTheory.Cartier
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.KitCheck
variable {D : D7}
variable {st : StFams D} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ} {L : CmList A} {jC : JC D}
namespace GlobalTheory.ShFam.KitCheck
theorem _root_.solution {k : KitT s L jC} {d : s.Comp → D.what₂.Tau → ℝ} (h : IsKitOf st A N j S κ s L jC k d) :
    ∃ (e : k.pad.Pt = Pt s) (x : ToroidalCompactificationData s), ∀ p τ y,
      k.pad.normDetT p τ y = normDetAt s p true τ (cast e y) ((flatSt s k.Φ (metsOf x k.Φ)).sv τ (cast e y)) ∧
      k.pad.normDetH p τ y = normDetAt s p false τ (cast e y) ((flatSt s k.Φ (metsOf x k.Φ)).sv τ (cast e y)) := by
  obtain ⟨x, P, cts, hj, hA, h⟩ := h
  have e := h.pad
  generalize k.pad = Q at e ⊢
  subst e
  exact ⟨rfl, x, fun _ _ _ => ⟨rfl, rfl⟩⟩
end GlobalTheory.ShFam.KitCheck
