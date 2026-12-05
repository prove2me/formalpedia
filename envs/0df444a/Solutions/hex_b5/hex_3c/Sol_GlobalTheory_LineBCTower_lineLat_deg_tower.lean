-- Prove2me | solution 1 for GlobalTheory.LineBCTower.lineLat_deg_tower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T22:49:49.884771+00:00
-- url     : https://prove2.me/submissions/c6afa8af-656d-44ee-9147-a75de265c85a

import Mathlib
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_87.hex_08.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConjInvIff_a2aa89bece1d147f
import Definitions.hex_dc.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogHeightBoundFromInequalityStatement
import Definitions.hex_ff.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeBaseChangeStatement
import Definitions.hex_bb.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiFibrationLieLatticeFullStatement
import Definitions.hex_db.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetSlopeDegreeInequalityStatement
import Definitions.hex_60.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_PosSemidefOfForallCombination
import Definitions.hex_59.hex_09.Def_ReciprocityTheory_GeometryOfNumbers_MatrixArithmetic_WeakMatSt
import Definitions.hex_9f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeBaseChangeLineDegree
import Theorems.hex_49.hex_9f.Thm_GlobalTheory_LineBCTower_latBC_tower
import Theorems.hex_9a.hex_04.Thm_GlobalTheory_LineBCTower_isBC_tower
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_29.hex_a6.Thm_GlobalTheory_Published_SiegelModel_latBC_fg
import Theorems.hex_3a.hex_91.Thm_GlobalTheory_Published_SiegelModel_lineLat_fg
import Theorems.hex_f2.hex_4c.Thm_GlobalTheory_T_hermitian_lattice_base_change


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LieHt
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.LineBCTower
namespace GlobalTheory.LineBCTower
theorem _root_.solution : ∀ (K K' K'' : Type) [Field K] [NumberField K] [Field K'] [NumberField K'] [Field K''] [NumberField K''] [Algebra K K'] [Algebra K' K''] [Algebra K K''] [IsScalarTower K K' K''] (m : ℕ) (h : HermFam K (Fin m → K)) (h' : HermFam K' (Fin m → K')) (h'' : HermFam K'' (Fin m → K'')) (L : Submodule (𝓞 K) (Fin m → K)) (x : Fin m → K'), Full L → IsBC h h' → IsBC h h'' → Full (latBC K'' L) ∧ deg h'' (lineLat (latBC K'' L) (fun i => algebraMap K' K'' (x i))) = deg h' (lineLat (latBC K' L) x) := by
  intro K K' K'' _ _ _ _ _ _ _ _ _ _ m h h' h'' L x hL h1 h2
  refine ⟨(GlobalTheory.T.hermitian_lattice_base_change K K'' m h L hL.1).2.1 hL, ?_⟩
  have hL' : (latBC K' L).FG := GlobalTheory.Published.SiegelModel.latBC_fg K' hL.1
  have h12 : IsBC h' h'' := isBC_tower h1 h2
  obtain ⟨_, _, hA⟩ := GlobalTheory.T.hermitian_lattice_base_change K' K'' m h' (latBC K' L) hL'
  obtain ⟨_, _, hB⟩ := GlobalTheory.T.hermitian_lattice_base_change K' K'' m h' (lineLat (latBC K' L) x)
    (GlobalTheory.Published.SiegelModel.lineLat_fg hL' x)
  rw [latBC_tower K K' K'' m L, ← (hA h'' h12).2.2 x]
  exact (hB h'' h12).1
end GlobalTheory.LineBCTower
