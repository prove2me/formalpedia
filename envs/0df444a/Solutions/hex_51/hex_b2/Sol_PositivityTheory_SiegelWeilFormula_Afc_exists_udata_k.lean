-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Afc.exists_udata_k
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T03:09:58.462454+00:00
-- url     : https://prove2.me/submissions/95d83566-da4c-4da6-acb1-35b35f94ea74

import Definitions.hex_85.hex_19.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicFormCongruences_ProjectedBlockUpperSum
import Definitions.hex_98.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_SplitStab
import Definitions.hex_28.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_IsLatRepL
import Definitions.hex_d2.hex_79.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilDatumProperties
import Definitions.hex_e3.hex_df.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_LiftedSchrodingerDatum
import Definitions.hex_01.hex_3c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilKrdPlace
import Definitions.hex_b9.hex_45.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilKfourNA
import Definitions.hex_83.hex_ac.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilKrdRDIota
import Definitions.hex_56.hex_c0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilAfcUExS
import Theorems.hex_57.hex_9c.Thm_PositivityTheory_SiegelWeilFormula_Afc_inFrame_unipotentOfVector
import Theorems.hex_f5.hex_b4.Thm_PositivityTheory_SiegelWeilFormula_Afc_ratV_discrete_k
import Theorems.hex_a0.hex_34.Thm_PositivityTheory_SiegelWeilFormula_Afc_ratV_cocompact_k
import Theorems.hex_e6.hex_e3.Thm_GlobalTheory_meanSquare_addFundamentalDomain_of_cocompact
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open scoped TensorProduct NNReal Matrix Pointwise
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Afc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d : _root_.PositivityTheory.SiegelWeilFormula.SD_k σ} (L : _root_.PositivityTheory.SiegelWeilFormula.LD_k d)
namespace PositivityTheory.SiegelWeilFormula.Afc
theorem _root_.solution : ∃ uM ν 𝓤, L.UData uM ν 𝓤 := by
  haveI := _root_.PositivityTheory.SiegelWeilFormula.Afc.ratV_discrete_k L
  obtain ⟨K, hK, hc⟩ := _root_.PositivityTheory.SiegelWeilFormula.Afc.ratV_cocompact_k L
  obtain ⟨ν, 𝓤, hν, h𝓤, h1⟩ :=
    (GlobalTheory.meanSquare_addFundamentalDomain_of_cocompact (Fin L.n → AE F E) L.ratV K hK hc).1
  exact ⟨_root_.PositivityTheory.SiegelWeilFormula.Afc.unipotentOfVector L, ν, 𝓤, fun u => ⟨_root_.PositivityTheory.SiegelWeilFormula.Afc.uD_k L u, _root_.PositivityTheory.SiegelWeilFormula.Afc.inFrame_unipotentOfVector L u⟩, hν, h𝓤, h1⟩
end PositivityTheory.SiegelWeilFormula.Afc
