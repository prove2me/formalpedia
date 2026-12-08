-- Prove2me | solution 1 for GlobalTheory.EigRows.heckeOn_partR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T03:57:17.895797+00:00
-- url     : https://prove2.me/submissions/359da131-6cb7-4c8c-9bbf-2ab5a342caf0

import Mathlib
import Definitions.hex_95.hex_a3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GoodIdempotentFixesMemGoodTypeSpace
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_bf.hex_f9.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_NHkRow
import Definitions.hex_d2.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalHeckeScalarOnSphericalVectors
import Definitions.hex_c9.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeEqSmulOfIsot
import Definitions.hex_ea.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowTypeHasSphericalHeckeEigensystem
import Definitions.hex_1e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoordLattice
import Definitions.hex_e8.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DivisorsAtInvDualLabelAndStabilizerMul
import Definitions.hex_de.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankWeightComponentEq
import Definitions.hex_a5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAnti
import Definitions.hex_f7.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelOperatorsAtPrimeOffLevelDatum
import Definitions.hex_68.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftLevelsGoodPrimesProperties
import Definitions.hex_c4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartConjMem
import Definitions.hex_3b.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGoodRowHeckeOfOcc
import Theorems.hex_dd.hex_10.Thm_GlobalTheory_EigRows_heckeOn_of_mem_partFull
import Theorems.hex_6a.hex_ef.Thm_GlobalTheory_EigRows_IsDiagOpAt_full
import Theorems.hex_4a.hex_2d.Thm_GlobalTheory_EigRows_partR_le_partFull
import Theorems.hex_ef.hex_a5.Thm_GlobalTheory_EigRows_rank_Wc
import Theorems.hex_b7.hex_ad.Thm_GlobalTheory_EigRows_exists_local
import Theorems.hex_e4.hex_c5.Thm_GlobalTheory_EigRows_inv_levTriv
import Theorems.hex_be.hex_ce.Thm_GlobalTheory_EigTie_EigParAt_full
import Theorems.hex_6d.hex_d6.Thm_GlobalTheory_HeckeParts_SphAt_full
import Theorems.hex_d9.hex_de.Thm_GlobalTheory_HeckeParts_sum_eq_of_isDC
import Theorems.hex_bc.hex_a4.Thm_GlobalTheory_IdemModTwo_exists_local
import Theorems.hex_16.hex_92.Thm_GlobalTheory_Published_HeckeLAdicCharacter_full


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EigRows
open IsDedekindDomain NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx
  Formalism.IndefR.RecTie GlobalTheory.Mem.R3
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.IndefR.principalLevelFrame.instCMHostI
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type}
  {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
  {R : RealDat D A3.A Ks} {F : Face D A3.A} {X0 : BaseLevelRowSide D}
namespace GlobalTheory.EigRows
theorem _root_.solution (Y : Read (A3 := A3) R F X0) (hL : R.toLevCh.Is A3.A.μ0) (i : Fin D.R.m)
    {P : HeightOneSpectrum (𝓞 D.host.E)} (hP : ∀ PP ∈ R.Pg, PP ≠ P ∧ ¬ Lev.IsConjPl PP P) {k : ℕ} (hk : k ≤ D.R.r)
    {α : GA D (Wc D i)} (hα : IsHeckeAt (Wc D i) P k α) {Rs : Finset (GA D (Wc D i))} (hR : Bridge.IsDC (levTriv R i) α Rs)
    (σ : D.what₂.FT) {z : Mult.MMap (R.MW i (sg0 D A3.A))} (hz : z ∈ partR Y i σ) :
    Mult.heckeOn (R.MW i (sg0 D A3.A)) Rs z = rowEig Y i σ P (diagLab D.R.r k) • z := by
  obtain ⟨B, hB, hD⟩ := exists_local (F := F) hL i hP hk hα
  have h := partR_le_partFull Y ∅ i σ hz
  have e := heckeOn_of_mem_partFull h hB.full
  rw [rank_Wc] at e
  rw [← e]
  exact MultilinearMap.ext fun v => funext fun g => GlobalTheory.HeckeParts.sum_eq_of_isDC hR hD (z v) (inv_levTriv i h.1 v) g
end GlobalTheory.EigRows
