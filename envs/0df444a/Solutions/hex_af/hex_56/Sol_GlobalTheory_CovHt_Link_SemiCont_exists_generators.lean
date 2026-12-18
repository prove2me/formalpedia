-- Prove2me | solution 1 for GlobalTheory.CovHt.Link.SemiCont.exists_generators
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-17T21:55:38.917809+00:00
-- url     : https://prove2.me/submissions/00cd28f6-da51-41cf-9b52-c71eeb581957

import Mathlib
import Definitions.hex_51.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DrAtNonneg
import Definitions.hex_45.hex_40.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GrNormPosOfBasis
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DualGramInterpGram
import Definitions.hex_23.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineEigenframeFlag
import Definitions.hex_20.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TangentBasisOfSplitTorsion
import Definitions.hex_da.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineStableTangentBasis
import Definitions.hex_9d.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreModelChartValues
import Definitions.hex_3f.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicPointAffineApprox
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_2a.hex_ed.Thm_GlobalTheory_HTMap_FP_Full_at
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_1d.hex_5e.Thm_GlobalTheory_SS_OrdProd_InSpan_closure
import Theorems.hex_cb.hex_b1.Thm_GlobalTheory_SymLin_Rep_out
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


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
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Pad.Guard GlobalTheory.TrueGeo GlobalTheory.Cartier
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.FlagEmb (StabBasis Tn)
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.CovHt.Link.SemiCont
namespace GlobalTheory.CovHt.Link.SemiCont
theorem _root_.solution (R : Type) [CommRing R] (h : (Int.castRingHom R).FiniteType) :
    ∃ G : Finset R, ∀ (C : Type) [NormedField C] [IsUltrametricDist C] (χ : R →+* C),
      (∀ g ∈ G, χ g ∈ intO C) → ∀ a, χ a ∈ intO C := by
  have h' : Algebra.FiniteType ℤ R := by
    have := RingHom.finiteType_algebraMap (A := ℤ) (B := R)
    rw [← this]
    exact h
  obtain ⟨G, hG⟩ := h'.out
  refine ⟨G, fun C _ _ χ hχ a => ?_⟩
  have h1 : Subring.closure (G : Set R) ≤ (intO C).comap χ := Subring.closure_le.2 fun g hg => hχ g hg
  have h2 : a ∈ Algebra.adjoin ℤ (G : Set R) := hG ▸ Algebra.mem_top
  rw [Algebra.adjoin_int] at h2
  exact h1 h2
end GlobalTheory.CovHt.Link.SemiCont
