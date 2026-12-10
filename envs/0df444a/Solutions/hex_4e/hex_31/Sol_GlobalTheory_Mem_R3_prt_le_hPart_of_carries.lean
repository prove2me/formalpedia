-- Prove2me | solution 1 for GlobalTheory.Mem.R3.prt_le_hPart_of_carries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T08:14:02.074238+00:00
-- url     : https://prove2.me/submissions/fd114990-2a5c-4507-a589-235966afaa93

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_53.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasEigEigOfType
import Definitions.hex_8c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreClausesOfWeakCharacterisation
import Definitions.hex_ff.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchurConstantsExistOnChainOfCuspRapidDecay
import Definitions.hex_fd.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointInjectiveOnPart
import Definitions.hex_cd.hex_df.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LiftIntegOfCuspRapidDecay
import Definitions.hex_3f.hex_14.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftLevelsGoodPrimesPropertiesStatement
import Definitions.hex_66.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowTypePartLeEigensystemPartStatement
import Definitions.hex_ca.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullAlgebraPartLeSplitHeckePartStatement
import Definitions.hex_67.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckePolynomialsOfCarriedEigensystemStatement
import Definitions.hex_09.hex_16.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrtLeHPartOfCarries
import Theorems.hex_05.hex_09.Thm_GlobalTheory_Mem_R3_isSF_ssetF_base
import Theorems.hex_d7.hex_56.Thm_Formalism_HermitianLatticeCounting_Final_LocalIntegralStructure_thmB
import Theorems.hex_0f.hex_b4.Thm_GlobalTheory_AdjPart_adjoint_injective_on_part
import Theorems.hex_68.hex_e6.Thm_GlobalTheory_Chain_LiftConv_liftInteg_of_cuspRapidDecay
import Theorems.hex_42.hex_6f.Thm_GlobalTheory_CoreOfWeak_core_of_weak
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Hk3_schurAll_of_cuspRapidDecay
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_39.hex_93.Thm_GlobalTheory_T_full_algebra_part_le_split_hecke_part
import Theorems.hex_5e.hex_4c.Thm_GlobalTheory_T_heckePolynomials_of_carried_eigensystem
import Theorems.hex_33.hex_4b.Thm_GlobalTheory_T_rowTypePart_le_eigensystemPart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3
set_option maxHeartbeats 1000000
namespace GlobalTheory.Mem.R3
theorem _root_.solution : GlobalTheory.Published.WeilRepresentationUnitaryPair → GlobalTheory.Published.DiscreteSeriesExists → GlobalTheory.Published.HarishChandraFinite → GlobalTheory.Published.CuspRapidDecay → ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 I0 T : Type) (A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat3 D A3 Ks) (F : Face3 D A3) (cG : G0 R.Pg D.R.r ≃* G0g D.nd) (X0 : BaseLevelRowSide D) (Y : Read (A3 := A3) R.toRealDat F.lv2 X0), Pins R F cG → Holds R F → HostHyp D → ∀ (π : D.what₂.FT) c p, HasEig R F Y π c → R.Carries p c → (Y.Ish.prt : D.what₂.FT → Submodule ℂ (AmbT (R.MY 0))) π ≤ (hPart (R.MY 0) (levG _ (R.βY 0) (R.dat0 R.triv)) (A3.A.ok A3.A.μ0) R.pl A3.A.q (RealDat.polE (A := A3.A) p.1.1)).map (PiTensorProduct.lift : Mult.MMap (R.MY 0) ≃ₗ[ℂ] _).toLinearMap := by
  intro _ _ _ hR D G _ _ Pl0 I0 T A3 Ks _ _ _ R F cG X0 Y hP hH _ π c p hE hc
  obtain ⟨hC, hSF, -, -⟩ := GlobalTheory.CoreOfWeak.core_of_weak R F hP.char hH.aux.ex
  have hS := GlobalTheory.Hk3.schurAll_of_cuspRapidDecay hR R.toRealDat
  have hμ : Y.tupT D.what₂.mu0 = A3.A.μ0 := by rw [← Y.tup0, Y.tupT_tup]
  have hSF' : GlobalTheory.Hk3.IsSF R.toRealDat (SsetF R.toRealDat (Y.tupT D.what₂.mu0)) := by
    rw [hμ]; exact isSF_ssetF_base R F hP.char hC
  have hinj := GlobalTheory.AdjPart.adjoint_injective_on_part R
    ⟨hH.prim.posScal.1, fun i t p => hH.prim.posScal.2 i t p _⟩ hH.prim.thmB
  have hlab := GlobalTheory.T.heckePolynomials_of_carried_eigensystem R F (GlobalTheory.Chain.LiftConv.liftInteg_of_cuspRapidDecay hR D) hH.ok hP.char hH.aux.ex hS hinj p c hc
  have hpart := (GlobalTheory.T.full_algebra_part_le_split_hecke_part R.toRealDat F.lv2 (s := 1) hH.ok.ok2 hC _ hSF' c (RealDat.polE (A := A3.A) p.1.1)).1
    fun P hP => (hlab P hP).1
  rw [Y.prtE π]
  refine Submodule.map_mono fun U hU => ?_
  obtain ⟨x, hx, rfl⟩ := GlobalTheory.T.rowTypePart_le_eigensystemPart R.toRealDat F.lv2 (s := 1) hC hS _ hSF' Y.hF Y.PY Y.PW Y.stdPsi.1 Y.stdPsi.2
    _ _ c hE true U hU
  exact hpart x hx
end GlobalTheory.Mem.R3
