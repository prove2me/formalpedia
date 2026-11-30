-- Prove2me | solution 1 for GlobalTheory.Mass.Levels.measure_toReal_eq_mass
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:06:34.373509+00:00
-- url     : https://prove2.me/submissions/6ada1dd5-a709-4a9b-ba90-12785dc6f0c7

import Mathlib
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_00.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletedLatticeStabilizerCompactOpen
import Definitions.hex_c0.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmDataIsCMExtAndGramIsHermND
import Definitions.hex_58.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasureToRealEqMass
import Theorems.hex_ac.hex_69.Thm_GlobalTheory_Mass_Levels_comap_toLev
import Theorems.hex_ba.hex_9a.Thm_GlobalTheory_Mass_Levels_measure_comap_finE
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_fc.hex_2c.Thm_GlobalTheory_Mass_FiniteClasses_measure_toReal
import Theorems.hex_da.hex_01.Thm_GlobalTheory_Mass_IsFinProj_measure_toReal
import Theorems.hex_95.hex_ec.Thm_GlobalTheory_Mass_existsUnique_isFinProj
import Theorems.hex_f7.hex_ab.Thm_GlobalTheory_Mem_Vol_cmData_isCMExt_and_gram_isHermND
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Lev MeasureTheory NumberField Matrix
open Formalism.UG (bc inclE stabAt IsTotDef Jpq)
open Formalism.L2.DIV (UA UQ UR Cl Gam)
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.Levels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (V : HSp D) (K : Subgroup (GL (Fin V.rank) (EAf D)))
variable {V K}
namespace GlobalTheory.Mass.Levels
theorem _root_.solution (hd : IsTotDef D.sp.cm.sig V.gram)
    (hc : IsCompact (toLev V K : Set (HA (Af D.host.F) D.sp.cm.sig V.gram)))
    (ho : IsOpen (toLev V K : Set (HA (Af D.host.F) D.sp.cm.sig V.gram))) {μ : Measure (GA D V)}
    (hμ : IsMeasLevDef V K μ) {𝓕 : Set (GA D V)} (h𝓕 : IsFundamentalDomain (GQ V) 𝓕 μ) :
    (μ 𝓕).toReal = unitaryMass D.sp.cm.sig V.gram (toLev V K) := by
  have h := GlobalTheory.Mem.Vol.cmData_isCMExt_and_gram_isHermND _ _ D.sp.cm
  obtain ⟨π, hπ, -⟩ := existsUnique_isFinProj D.sp.cm.sig V.gram
  haveI := hμ.1
  refine hπ.measure_toReal h.1 (h.2 V) hd hc ho μ ?_ h𝓕
  rw [comap_toLev V K hπ]
  exact measure_comap_finE hμ
end GlobalTheory.Mass.Levels
