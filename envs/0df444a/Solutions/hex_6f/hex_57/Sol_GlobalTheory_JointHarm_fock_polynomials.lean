-- Prove2me | solution 1 for GlobalTheory.JointHarm.fock_polynomials
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:53:19.54717+00:00
-- url     : https://prove2.me/submissions/cf3b1176-158a-4ca4-8a7b-8409847bb672

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_bb.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PderivEqZeroOfColOp
import Definitions.hex_87.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ColumnDegrees
import Definitions.hex_72.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivationProdPow
import Definitions.hex_fd.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEqMulMinorPoly
import Definitions.hex_e5.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowColWeightsAgree
import Definitions.hex_20.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FnShapeOfJointShape
import Definitions.hex_13.hex_25.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LengthAddLeOfDisjoint
import Definitions.hex_08.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AbsSubOfDisjoint
import Theorems.hex_2f.hex_56.Thm_GlobalTheory_JointHarm_IsSide_homog_of_type
import Theorems.hex_73.hex_ec.Thm_GlobalTheory_JointHarm_joint_harmonics
import Theorems.hex_2e.hex_c8.Thm_GlobalTheory_FockAlg_isFockIsometry_of_fockData
import Theorems.hex_5e.hex_21.Thm_GlobalTheory_JointHarm_IsSide_degW_le
import Theorems.hex_fd.hex_ea.Thm_GlobalTheory_JointHarm_fischer
import Theorems.hex_1f.hex_09.Thm_GlobalTheory_JointHarm_isPC_conjTranspose
import Theorems.hex_37.hex_c4.Thm_GlobalTheory_JointHarm_isSide_one
import Theorems.hex_5f.hex_12.Thm_GlobalTheory_JointHarm_isSide_two
import Theorems.hex_b6.hex_bc.Thm_GlobalTheory_JointHarm_lineKroneckerLeftMatrix_conjTranspose
import Theorems.hex_f1.hex_c9.Thm_GlobalTheory_JointHarm_lineKroneckerRightMatrix_conjTranspose
import Theorems.hex_f0.hex_1e.Thm_GlobalTheory_JointHarm_mem_harm1
import Theorems.hex_76.hex_45.Thm_GlobalTheory_JointHarm_mem_harm2
import Theorems.hex_74.hex_75.Thm_GlobalTheory_JointHarm_odd_kron1
import Theorems.hex_d9.hex_02.Thm_GlobalTheory_JointHarm_odd_kron2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.FockAlg
open GlobalTheory GlobalTheory.JointHarm
open Formalism.MainNotions.SchurIrreducible
namespace GlobalTheory.JointHarm
theorem _root_.solution (X : ProvA) : admH2 X := by
  intro p q r s
  have hι := isFockIsometry_of_fockData (X.fock p q r s)
  have hinj := (X.fock p q r s).ι_inj
  refine ⟨fun d μ P hd hP => isSide_one.degW_le Function.bijective_id hd hP,
    fun d μ P hd hP => isSide_two.degW_le Prod.swap_bijective hd hP,
    fun μ P h0 ht hh => isSide_one.homog_of_type hι hinj Function.bijective_id h0 ht
      ((mem_harm1 P).1 hh),
    fun μ P h0 ht hh => isSide_two.homog_of_type hι hinj Prod.swap_bijective h0 ht
      ((mem_harm2 P).1 hh),
    fun μ μ' => joint_harmonics μ μ', fun u1 u2 _ d => ?_⟩
  refine fischer hι hinj {M | (u1 = true ∧ ∃ Z, IsPC Z ∧ M = kron1 r s Z) ∨
    (u2 = true ∧ ∃ Z, IsPC Z ∧ M = kron2 p q Z)} ?_ ?_ d _ _ (fun P hP => ?_) fun P => ?_
  · rintro _ (⟨-, Z, hZ, rfl⟩ | ⟨-, Z, hZ, rfl⟩)
    exacts [odd_kron1 hZ, odd_kron2 hZ]
  · rintro _ (⟨h, Z, hZ, rfl⟩ | ⟨h, Z, hZ, rfl⟩)
    exacts [⟨_, .inl ⟨h, _, isPC_conjTranspose hZ, rfl⟩, lineKroneckerLeftMatrix_conjTranspose Z⟩,
      ⟨_, .inr ⟨h, _, isPC_conjTranspose hZ, rfl⟩, lineKroneckerRightMatrix_conjTranspose Z⟩]
  · exact ⟨fun h Z hZ => hP _ (.inl ⟨h, Z, hZ, rfl⟩), fun h Z hZ => hP _ (.inr ⟨h, Z, hZ, rfl⟩)⟩
  · constructor
    · rintro ⟨Q, hQ, ⟨h, Z, hZ, rfl⟩ | ⟨h, Z, hZ, rfl⟩⟩
      exacts [⟨Q, hQ, _, .inl ⟨h, Z, hZ, rfl⟩, rfl⟩, ⟨Q, hQ, _, .inr ⟨h, Z, hZ, rfl⟩, rfl⟩]
    · rintro ⟨Q, hQ, _, ⟨h, Z, hZ, rfl⟩ | ⟨h, Z, hZ, rfl⟩, rfl⟩
      exacts [⟨Q, hQ, .inl ⟨h, Z, hZ, rfl⟩⟩, ⟨Q, hQ, .inr ⟨h, Z, hZ, rfl⟩⟩]
end GlobalTheory.JointHarm
