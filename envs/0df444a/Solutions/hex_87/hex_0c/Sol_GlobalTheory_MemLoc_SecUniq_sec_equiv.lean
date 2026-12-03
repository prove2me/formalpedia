-- Prove2me | solution 1 for GlobalTheory.MemLoc.SecUniq.sec_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:04:24.678356+00:00
-- url     : https://prove2.me/submissions/8881bfcc-afe9-4c13-947c-319bff8aad88

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_df.hex_72.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaBdRPlusSurjectiveKerUnitsEquivariantStatement
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_7d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusSimpleRootsSectionUniqueEquivariant
import Theorems.hex_03.hex_32.Thm_GlobalTheory_MemLoc_SecUniq_sigA_zA
import Theorems.hex_ac.hex_1c.Thm_GlobalTheory_MemLoc_SecUniq_sigDp_aDp
import Theorems.hex_9c.hex_bb.Thm_GlobalTheory_MemLoc_SecUniq_sec_uniq
import Theorems.hex_ab.hex_f2.Thm_GlobalTheory_T_thetaBdRPlus_surjective_ker_units_equivariant
import Theorems.hex_9a.hex_57.Thm_P2M_FrobeniusComplexCoe_Bridge_RingBasics__C_coe_e56a5bd41671
import Theorems.hex_1d.hex_69.Thm_P2M_GlobalTheory_RingBasics__C_coe_8a27c7944a94


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.SecUniq
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.MemLoc.SecUniq
theorem _root_.solution (o : Om l →+* Per.BdRp l) (ho : IsSec o) (g : Per.Gq l) (x : Om l) :
    Per.σDp g (o x) = o (g x) := by
  have h : IsSec (((Per.σDp g).comp o).comp (g.symm : Om l →+* Om l)) := by
    constructor
    · intro x
      change Per.θD l (Per.σDp g (o (g.symm x))) = _
      rw [(GlobalTheory.T.thetaBdRPlus_surjective_ker_units_equivariant l).2.2.2.2, ho.th, GlobalTheory.RingBasics.σC_coe, AlgEquiv.apply_symm_apply]
    · intro z
      change Per.σDp g (o (g.symm (algebraMap ℚ_[l] (Om l) (z : ℚ_[l])))) = _
      rw [AlgEquiv.commutes, ho.z, sigDp_aDp, sigA_zA]
  have := RingHom.congr_fun (sec_uniq o ho _ h) (g x)
  rw [← this]
  change _ = Per.σDp g (o (g.symm (g x)))
  rw [AlgEquiv.symm_apply_apply]
end GlobalTheory.MemLoc.SecUniq
