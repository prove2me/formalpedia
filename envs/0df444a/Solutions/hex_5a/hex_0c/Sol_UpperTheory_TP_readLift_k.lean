-- Prove2me | solution 1 for UpperTheory.TP.readLift_k
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:30:02.821107+00:00
-- url     : https://prove2.me/submissions/2e7568ad-d372-48a7-b779-4cf805754b32

import Definitions.hex_10.hex_8a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_BlockDeterminants_ReadLift
import Definitions.hex_98.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_SplitStab
import Definitions.hex_28.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_IsLatRepL
import Definitions.hex_53.hex_10.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_ThetaBasicK
import Definitions.hex_2f.hex_dc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_GalTPDefs
import Definitions.hex_b8.hex_e7.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_TPGReadLift
import Theorems.hex_1d.hex_21.Thm_UpperTheory_TP_real_part_k
import Theorems.hex_14.hex_0c.Thm_UpperTheory_TP_split_part_k
import Theorems.hex_e9.hex_ff.Thm_Formalism_FrobeniusOrbits_Cond_aut
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_05.hex_d6.Thm_UpperTheory_MU_aut


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.PRep Formalism.BasicNotions
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory UpperTheory.TP
open scoped Classical
namespace UpperTheory.TP
theorem _root_.solution : _root_.UpperTheory.TP.Tools_k → _root_.UpperTheory.TP.LiftAut_k → AbsIso → _root_.UpperTheory.TP.ReadLift_k := by
  intro T hL hA E _ _ _ B n d X W M χX χW om hP hn e e' he he' U U' pr hU hU' hp f₀ hf₀ φ hφ φf hfin hne
  obtain ⟨Θ, hΘ⟩ := hL E B n d X W M χX χW om hP hn e e' he he'
  have hne' : pr (Θ ⟨pure f₀ φf, pure_mem_pol_pk hf₀ hfin⟩ φ) ≠ 0 := by
    rw [(hΘ ⟨_, pure_mem_pol_pk hf₀ hfin⟩ φ (hU.aut φ hφ)).1]
    exact hne
  exact ⟨fun w lam' hT => _root_.UpperTheory.TP.real_part_k hP Θ hΘ hp hf₀ (hU.aut φ hφ) hfin hne' hT,
    fun v t τ τ' hτ hτ' => _root_.UpperTheory.TP.split_part_k T hA hP he he' Θ hΘ hU hU' hp hf₀ hφ hfin hne' t τ τ' hτ hτ'⟩
end UpperTheory.TP
