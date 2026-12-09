-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SiegelND.sdW_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-09T00:01:28.665572+00:00
-- url     : https://prove2.me/submissions/df8da5ed-b76b-4833-bd00-414d3cc0d53d

import Mathlib
import Definitions.hex_fa.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaPartD
import Definitions.hex_75.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundUnitary
import Definitions.hex_15.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SecondOnCommonRangeOfSecond
import Definitions.hex_71.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousHermPart
import Definitions.hex_2d.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSelfDualSiegelWeilMeasures
import Theorems.hex_b8.hex_27.Thm_GlobalTheory_CompanionTheory_SiegelND_selfDual_map_of
import Theorems.hex_5b.hex_05.Thm_GlobalTheory_CompanionTheory_SiegelND_tupOf_tupInv
import Theorems.hex_ea.hex_2f.Thm_GlobalTheory_CompanionTheory_SiegelND_tupInv_tupOf
import Theorems.hex_a0.hex_b3.Thm_GlobalTheory_CompanionTheory_SiegelND_tupInv_add
import Theorems.hex_05.hex_37.Thm_GlobalTheory_CompanionTheory_SiegelND_continuous_tupInv
import Theorems.hex_34.hex_5f.Thm_GlobalTheory_CompanionTheory_SiegelND_continuous_tupOf
import Theorems.hex_59.hex_6c.Thm_GlobalTheory_CompanionTheory_SiegelND_borel_tup
import Theorems.hex_b0.hex_8f.Thm_GlobalTheory_CompanionTheory_SiegelND_pairing_tup
import Theorems.hex_77.hex_2f.Thm_Formalism_IndefR_Eqv_ae_facts
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_b9.hex_c3.Thm_GlobalTheory_MixModel_lattice_Mx
import Theorems.hex_56.hex_c3.Thm_GlobalTheory_Orb_isHermND_gram
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_61.hex_7c.Thm_GlobalTheory_SiegelWeilLitCompare_selfDual_of_covolOne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.SiegelND
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelND
variable {D : D7} {m r : ℕ}
namespace GlobalTheory.CompanionTheory.SiegelND
theorem _root_.solution (V : HSp D) {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsCharAF D.host.F ψ) {μ : Measure (Mx D V.rank r)}
    {𝓕 : Set (Mx D V.rank r)} (hμ : IsCovolOne (ratMx D V.rank r) μ 𝓕) :
    SdW D.host.F D.host.E D.sp.cm.sig V.rank V.gram (AF D.host.F) ψ r (μ.map tupInv) := by
  obtain ⟨i1, -, -, -, -, -⟩ := lattice_Mx D V.rank r
  haveI : BorelSpace (Mx D V.rank r) := ⟨rfl⟩
  haveI : BorelSpace (Fin r → Fin V.rank → AE D) := borel_tup
  obtain ⟨j1, -⟩ := Formalism.IndefR.Eqv.ae_facts D
  exact selfDual_map_of (χ' := fun X Y => ψ (BR (AF D.host.F) D.sp.cm.sig V.gram X Y)) tupInv tupOf tupOf_tupInv
    tupInv_tupOf tupInv_add continuous_tupInv continuous_tupOf
    (GlobalTheory.SiegelWeilLitCompare.selfDual_of_covolOne (isHermND_gram V) hψ hμ) (fun x y => pairing_tup V ψ x y)
end GlobalTheory.CompanionTheory.SiegelND
