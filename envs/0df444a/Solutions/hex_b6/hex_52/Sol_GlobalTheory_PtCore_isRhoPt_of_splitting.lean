-- Prove2me | solution 1 for GlobalTheory.PtCore.isRhoPt_of_splitting
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:49:23.295094+00:00
-- url     : https://prove2.me/submissions/349481b6-d1c2-4538-8683-4f869c0ad40f

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_49.hex_02.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_LatticeConditions
import Definitions.hex_0a.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BlockComplementLattice
import Definitions.hex_76.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TwistedTriples
import Definitions.hex_15.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsJumpMultiset
import Definitions.hex_bd.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_T2SpaceCoefficientRing
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRhoPtOfSplitting

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory GlobalTheory.PtCore
variable (D : D7)
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.BlockJumps
namespace GlobalTheory.PtCore
theorem _root_.solution (i : D.nd.Loc) (π : D.nd.X i)
    (r : Formalism.MainNotions.N.GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)) (ρ : Formalism.MainNotions.N.GE D.nd →* GL (Fin D.R.r) (D.nd.O i))
    (hr : IsHeckeGalois D.nd i π r) (h : BlockRepresentationsSemisimple.IsComplement D.nd i r ρ) : LatticeConditions.IsRhoPt D i π ρ := by
  obtain ⟨e, he⟩ := h.rho
  exact ⟨h.cont, r, hr, e, fun g u => he g u⟩
end GlobalTheory.PtCore
