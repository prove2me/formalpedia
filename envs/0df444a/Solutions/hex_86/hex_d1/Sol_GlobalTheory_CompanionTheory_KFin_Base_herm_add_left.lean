-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KFin.Base.herm_add_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:14:18.663131+00:00
-- url     : https://prove2.me/submissions/2198496d-5036-4487-b501-f00586a302b0

import Mathlib
import Definitions.hex_b0.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHermRingRat
import Definitions.hex_32.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NonemptyAlgHomOfNotIsField
import Definitions.hex_19.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitEqNormCompletionTensorOfIsInertAt
import Definitions.hex_d0.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianValuationSplitCriterionStatement
import Definitions.hex_51.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianSplitRankOneStatement
import Definitions.hex_62.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitOrderFgIdealProductStatement
import Definitions.hex_a9.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MaxEvenLatticeRankOneSplitStatement
import Definitions.hex_d5.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjugationInvariantValuationFieldStatement
import Definitions.hex_77.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorFixedByInvolutionIsBaseStatement
import Definitions.hex_c5.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitLocalTensorProductSwapStatement
import Definitions.hex_df.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalHermitianHasBase
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.KFin
open Formalism.UG (cT)
open scoped TensorProduct NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KFin GlobalTheory.CompanionTheory.KFin.Base
namespace GlobalTheory.CompanionTheory.KFin.Base
theorem _root_.solution {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] {c : R →+* R} {h : V → V → R} (hH : IsHerm c h)
    (x y z : V) : h (x + y) z = h x z + h y z := by
  rw [hH.symm, hH.add_right, map_add, ← hH.symm, ← hH.symm]
end GlobalTheory.CompanionTheory.KFin.Base
