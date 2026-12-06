-- Prove2me | solution 1 for GlobalTheory.RowTieRead.ioOK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T18:43:32.342637+00:00
-- url     : https://prove2.me/submissions/965c65bd-34b4-47f1-9ae5-5849b5f84909

import Mathlib
import Definitions.hex_49.hex_28.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsSplittingCharacterSelf
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_93.hex_c7.Def_Formalism_LocalToGlobal_IndefiniteReal_IsMultMapUnivZero
import Definitions.hex_8e.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHermPosChainRealEndSpaceTuple
import Definitions.hex_64.hex_a9.Def_BuildAid_D3
import Definitions.hex_6f.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeakCompatibilityOfRealRowSideAdelicChain
import Theorems.hex_1d.hex_13.Thm_GlobalTheory_RowTieRead_ioC_coe
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.RecTie
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.RowTieRead
open GlobalTheory.HilbertLevels
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
  (R : RealDat D A Ks) (F : Face D A) (tupT : D.what₂.Tup → T) (hm : 0 < D.R.m) (hTop : TopMultH R)
namespace GlobalTheory.RowTieRead
theorem _root_.solution (hC : R.IsChain) (b : Bool) (μ : D.what₂.Tup) : (toChainReal R F tupT hm hTop).IoOK b μ := by
  refine ⟨fun k hk => ⟨fun Fz φ v g => ?_, fun Fz φ v g => ?_⟩, fun _ => ⟨fun Fz φ v g => ?_, fun Fz φ v g => ?_⟩⟩
  · exact (hC.ioY (tupT μ) k hk).integ ⟨Fz.1, (mem_cc R F tupT hm hTop b μ (by omega) _).1 Fz.2⟩ φ v g
  · rw [ioC_coe R F tupT hm hTop b μ k (by omega)]
    exact (hC.ioY (tupT μ) k hk).eq ⟨Fz.1, (mem_cc R F tupT hm hTop b μ (by omega) _).1 Fz.2⟩ φ v g
  · exact (hC.ioX (tupT μ)).integ ⟨Fz.1, (hTop (tupT μ)).symm ▸ Fz.2⟩ φ v g
  · exact (hC.ioX (tupT μ)).eq ⟨Fz.1, (hTop (tupT μ)).symm ▸ Fz.2⟩ φ v g
end GlobalTheory.RowTieRead
