-- Prove2me | solution 1 for GlobalTheory.Mem.Top.V4.Model.ev_ramD_mem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:53:51.856163+00:00
-- url     : https://prove2.me/submissions/65f65405-ec82-4b12-99b2-da5aa331e814

import Mathlib
import Definitions.hex_86.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RationalRootsDef
import Definitions.hex_63.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsMuIsRamified
import Definitions.hex_f3.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_NotMtStableOfFree
import Definitions.hex_4d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoordMapBasisFun
import Definitions.hex_3f.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsProvisionalDivX
import Definitions.hex_6e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsParametersOver
import Definitions.hex_2c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNsmulMemOfSpan
import Definitions.hex_7c.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FourMulRootLt
import Definitions.hex_e4.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsStagesClauses
import Theorems.hex_7e.hex_7f.Thm_Formalism_BasicNotions_primeClass_d
import Theorems.hex_81.hex_ca.Thm_GlobalTheory_Mem_Pre_level_split
import Theorems.hex_38.hex_ab.Thm_GlobalTheory_Mem_Top_V4_Model_ev_exists_sizeData
import Theorems.hex_34.hex_29.Thm_GlobalTheory_Mem_Top_V4_Model_ev_imp
import Theorems.hex_7d.hex_11.Thm_GlobalTheory_Mem_Top_V4_Model_mem_of_ramD
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.V4 GlobalTheory.Mem.Top.V4.Model
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits Formalism.L2.Host Formalism.L2.GlobalTheoryTheory GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem NumberField IsDedekindDomain
theorem solution : Ev fun K => ∀ (X : Stages) (f : Fr X.B.toPre) (T : TwDat X.B) (c : _root_.GlobalTheory.Mem.Top.V4.Core K X f T) (w : X.B.places.Pl),
    X.B.places.resChar w = X.B.host.d → w ∈ c.Wt :=
  ev_imp ev_exists_sizeData fun K H X f T c w hw => by
    obtain ⟨L, a, b, d⟩ := H X f T c
    have hd : X.B.host.cls X.B.host.d = PrimeClass.ramD := primeClass_d X.B.host.toHostRaw
    have hg : ∀ i, X.B.host.d ≠ X.B.host.g i := fun i e => by
      have h := X.B.toPre.level_split _ (X.B.host.g_level i)
      rw [← e, hd] at h
      exact absurd h (by decide)
    refine mem_of_ramD c L a b d w ?_ (by rw [hw]; exact hd)
    rw [hw]
    intro h
    rcases Finset.mem_insert.1 h with h | h
    · exact hg 0 h
    · exact hg 1 (Finset.mem_singleton.1 h)
