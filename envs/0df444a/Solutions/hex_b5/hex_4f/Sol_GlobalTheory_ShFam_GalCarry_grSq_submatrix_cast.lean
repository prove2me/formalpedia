-- Prove2me | solution 1 for GlobalTheory.ShFam.GalCarry.grSq_submatrix_cast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T02:10:11.265571+00:00
-- url     : https://prove2.me/submissions/4022d0ec-a427-4dbd-b9a0-b13afb3223ca

import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Definitions.hex_e3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedGenericRelationDegrees
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_a8.hex_6e.Thm_GlobalTheory_WeightFamily_Reading_Isometric_cast


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.GalCarry
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.GalCarry
open GlobalTheory.ShFam GlobalTheory.GradedNorm GlobalTheory.ProjVar.Var
namespace GlobalTheory.ShFam.GalCarry
theorem _root_.solution {m m' : ℕ} (h : m = m') (M : Matrix (Fin m') (Fin m') ℂ) (i : Fin m) :
    grSq (M.submatrix (Fin.cast h) (Fin.cast h)) i = grSq M (Fin.cast h i) := by
  subst h
  rfl
end GlobalTheory.ShFam.GalCarry
