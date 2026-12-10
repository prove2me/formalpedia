-- Prove2me | solution 1 for GlobalTheory.ConjTwist.Test.inf_of_baseOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T06:08:17.348625+00:00
-- url     : https://prove2.me/submissions/0dfea561-da3b-4431-88d4-9fc2cbe9a135

import Mathlib
import Definitions.hex_82.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ToUnitsCompToCircle
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCcIsEquivAtSerOfOneMapRowOfCore
import Definitions.hex_e4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaLiftInfinityTypesAtRealPlace
import Definitions.hex_03.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SqEqOneOfFixDat
import Theorems.hex_63.hex_4a.Thm_GlobalTheory_ConjTwist_BaseOf_exponent
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_01.hex_56.Thm_GlobalTheory_PairInfTypes_infTypesAt
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_89.hex_fd.Thm_GlobalTheory_TwistFactorCompare_eq_one_of_chrEq_one
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ConjTwist GlobalTheory.ConjTwist.Test
open GlobalTheory.ExportSeries
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {i : Fin D.R.m}
namespace GlobalTheory.ConjTwist.Test
theorem _root_.solution {B : Base (Vc D i) (Wc D i)} (h : BaseOf R i B) (hL : R.toLevCh.Is A.μ0) (τ : D.what₂.Tau) :
    HasInfExp D B.mu0 τ ((B.w.c τ : ℚ) - ((B.w.p τ : ℚ) - B.w.q τ) / 2 + 1 / 2) := by
  rw [h.exponent, h.mu0]
  have h1 := (GlobalTheory.PairInfTypes.infTypesAt D T0 R.toLevCh A.μ0 hL i A.μ0 τ).mu
  have hx : R.xi A.μ0 = 1 :=
    MonoidHom.ext fun x => GlobalTheory.TwistFactorCompare.eq_one_of_chrEq_one (hL.xi_base ▸ hL.xi A.μ0) x
  have e : R.toLevCh.mu A.μ0 ((i : ℕ) + 1) = R.mu0 ((i : ℕ) + 1) := by
    change R.mu0 ((i : ℕ) + 1) * R.xi A.μ0 = _
    rw [hx, mul_one]
  rwa [e] at h1
end GlobalTheory.ConjTwist.Test
