-- Prove2me | solution 1 for GlobalTheory.JacMono.line_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T03:01:26.957793+00:00
-- url     : https://prove2.me/submissions/17871291-fb3c-4a42-88bd-d3b9727b15a2

import Mathlib
import Definitions.hex_5b.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SymRead
import Definitions.hex_8e.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevTrue
import Definitions.hex_98.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RatioOKOfRootOfUnity
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_a0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualSplitComponentIsLatticeStabilizerEq
import Definitions.hex_c4.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticeAtPlaceSplitsHyperbolicPlusCore
import Definitions.hex_22.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSelfDualLatticeAtPlaceLatticeCompletion
import Definitions.hex_18.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSplitPointWeilCharConductorOneOfUnits
import Definitions.hex_b5.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MonoAtOfJacFrame
import Theorems.hex_a5.hex_0b.Thm_GlobalTheory_JacMono_conj_eps
import Theorems.hex_2e.hex_9f.Thm_GlobalTheory_JacMono_colMul_smul
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_e1.hex_d0.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_adj
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_3f.hex_ff.Thm_Formalism_FourierDecayAlt_P_LEx1_adj
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d2.hex_ef.Thm_Formalism_FourierDecayAlt_P_LEx2_adj
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_cd.hex_c4.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_adj
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_1d.hex_a5.Thm_GlobalTheory_FinPl_FrameLat_latV_supp
import Theorems.hex_9f.hex_08.Thm_GlobalTheory_IwaDecomp_hermAt_colMul
import Theorems.hex_b4.hex_58.Thm_GlobalTheory_IwaPlace_LocSD_isSDAt_latV
import Theorems.hex_22.hex_01.Thm_GlobalTheory_IwaPlace_mulVec_mem_idAt
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.RootEx GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.SplitWeil GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.LocMod GlobalTheory.MiS GlobalTheory.MiTop GlobalTheory.Fam ValuativeRel
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (latV MonoAt idAt intAt colMul Lat SplitPt Pl)
open GlobalTheory.IwaPlace GlobalTheory.IwaDecomp GlobalTheory.FinPl.FrameLat
noncomputable section
open GlobalTheory GlobalTheory.JacMono
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable (q : SplitPt D k)
variable {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ) {L : Lat S} {L₀ : Lat S₀}
namespace GlobalTheory.JacMono
theorem _root_.solution (hL : IsSelfDualC S L) (M M' : Mx D S.rank ρ) (i : Fin ρ)
    (h1 : colMul M i (q.e + cA D q.e) ∈ latV S L (· = q.v)) (h2 : colMul M' i (q.e + cA D q.e) ∈ latV S L (· = q.v))
    {y : Fin S.rank → AE D} (hy : y ∈ latV S L (· = q.v)) :
    colMul M i (((adj M' * gA S) *ᵥ y) i) ∈ latV S L (· = q.v) := by
  have hs : ((adj M' * gA S) *ᵥ y) i ∈ idAt D (· = q.v) := mulVec_mem_idAt _ (latV_supp hy) i
  have h3 := ((LocSD.isSDAt_latV D S L q.v hL).2.2 y (latV_supp hy)).1 hy _ h2
  rw [hermAt_colMul, conj_eps, (idem_iff q _).1 hs] at h3
  have h4 := smul_mem hL h1 h3
  rwa [colMul_smul, mul_comm, (idem_iff q _).1 hs] at h4
end GlobalTheory.JacMono
