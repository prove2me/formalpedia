-- Prove2me | solution 1 for GlobalTheory.RowTie.eigAway_of_wdOfTie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:10:10.312027+00:00
-- url     : https://prove2.me/submissions/e8a738c3-0f1c-465d-aaf9-304d39570ec2

import Mathlib
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_54.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightRegularOfExt
import Definitions.hex_6e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_2b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowLeSpan
import Definitions.hex_a5.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ProdRootsOfMonic
import Theorems.hex_97.hex_9b.Thm_GlobalTheory_RowTie_prod_roots_of_monic
import Theorems.hex_e5.hex_50.Thm_GlobalTheory_CoeffEmbedding_continuous_iotaOQ
import Theorems.hex_4b.hex_bb.Thm_GlobalTheory_WeilDeligne_IsMonodromy_charPol_wdOf
import Theorems.hex_67.hex_54.Thm_GlobalTheory_WeilDeligne_WD_charPol_monic
import Theorems.hex_27.hex_16.Thm_GlobalTheory_WeilDeligne_WD_inePol_of_mem
import Theorems.hex_d7.hex_bf.Thm_GlobalTheory_WeilDeligne_charPol_wdOf
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory.WeilDeligne
open GlobalTheory GlobalTheory.RowTie
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} {A : NAut N}
namespace GlobalTheory.RowTie
theorem _root_.solution : ∀ (R : Ranks) (H : Host R) (what₂ : Rows.Data R) (N : NData R H what₂)
    (A : NAut N) (T : WDTie N A), WDOfTie T → GlobalTheory.LocalInv.EigAway N A T.eig := by
  intro R H what₂ N A T hT i a ρ hρ w hw σ hσ
  have hW : σ ∈ Weil (N.plOm.2 w) := mem_Weil_of_isFrob _ hσ
  have hr : Continuous (fun g => ((mapRep (iotaOQ N A i) ρ g : GL (Fin a) (Qbar (N.l i))) :
      Matrix (Fin a) (Fin a) (Qbar (N.l i)))) :=
    Continuous.matrix_map hρ (GlobalTheory.CoeffEmbedding.continuous_iotaOQ R H what₂ N A i)
  have hcomp : iotaO N A i = (A.iotaQC i).toRingHom.comp (iotaOQ N A i) := rfl
  rw [WDTie.eig, GlobalTheory.LocalInv.wd, hT i a _ w hw hr, WD.inePol_of_mem _ hW,
    prod_roots_of_monic (WD.charPol_monic _ _), charPol_wdOf hw (A.iotaQC i) hr ⟨σ, hW⟩, hcomp,
    ← Polynomial.map_map, ← Matrix.charpoly_map]
  rfl
end GlobalTheory.RowTie
