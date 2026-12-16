-- Prove2me | solution 1 for GlobalTheory.SepPer.AdelicFromReal.mulVec_sub_mem_of_triple_product_fixing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T12:15:57.498514+00:00
-- url     : https://prove2.me/submissions/bb6a06a6-736e-4e3b-89fb-d198614e7eac

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_9d.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableScalarActionMultiplicityMapValuesStatement
import Definitions.hex_e9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryEmbeddingContinuousMulRational
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_97.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicUnitaryHaarEqMapProdRealFiniteStatement
import Definitions.hex_0f.hex_79.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CongruencePreimageVolumeFiniteStatement
import Definitions.hex_f7.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemIdealSmulAdelicPointRationalLatticeStatement
import Definitions.hex_e9.hex_11.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentPeriodAdelicClausesOfReal
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_8d.hex_b8.Thm_Formalism_GrowthSums_KapPrime_u1
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_dd.hex_01.Thm_ReciprocityTheory_PGsh_Up_u1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SepPer GlobalTheory.SepPer.AdelicFromReal
variable {D : D7}
namespace GlobalTheory.SepPer.AdelicFromReal
theorem _root_.solution {n : ℕ} {R : Type} [CommRing R] (A B C : Matrix (Fin n) (Fin n) R) (u0 u1 : Fin n → R) (H : Set (Fin n → R))
    (hk : (A * B * C) *ᵥ u0 - u0 ∈ H) (hC : C *ᵥ u0 = u0) (hB : B *ᵥ u0 = u1) (hA : A *ᵥ u0 = u0) : A *ᵥ (u1 - u0) ∈ H := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hC, hB] at hk
  rw [Matrix.mulVec_sub, hA]
  exact hk
end GlobalTheory.SepPer.AdelicFromReal
