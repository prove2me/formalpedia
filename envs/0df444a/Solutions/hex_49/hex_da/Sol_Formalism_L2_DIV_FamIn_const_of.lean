-- Prove2me | solution 1 for Formalism.L2.DIV.FamIn.const_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:28:05.644164+00:00
-- url     : https://prove2.me/submissions/4ac0d19e-a356-4817-a0b0-557f698ed802

import Mathlib
import Definitions.hex_dd.hex_d9.Def_Formalism_LocalToGlobal_Divisibility_LiftLat
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_a1.hex_60.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ConjugateWeightLatticeOfGeneral
import Definitions.hex_33.hex_5b.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_CommutingTwist
import Definitions.hex_dc.hex_f7.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ClassSumDualGeOfFamily
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Theorems.hex_4e.hex_0e.Thm_Formalism_L2_DIV_BlockDat_lf_mem_resSet_of_mem_ixFin
import Theorems.hex_ab.hex_25.Thm_Formalism_L2_DIV_BlockDat_lf_coeff_zero_of_mem_resSet

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.L2.Indef
open CyclotomicLifting
open CyclotomicLifting
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef
open Formalism.L2.DIV.FamIn
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 T : Type}
  {m : ℕ} (A : FamIn K G Pl0 T m)
namespace Formalism.L2.DIV.FamIn
theorem _root_.solution (h0 : ∀ P, A.heckeR A.μ0 (P, 0) = 1) :
    ∀ Sg ∈ (A.fam.R A.fam.μ0).ixFin A.fam.X, ∀ P, (Sg P).coeff 0 = 1 := by
  intro Sg hSg P
  exact (A.fam.R A.fam.μ0).lf_coeff_zero_of_mem_resSet h0 ((A.fam.R A.fam.μ0).lf_mem_resSet_of_mem_ixFin hSg) P
end Formalism.L2.DIV.FamIn
