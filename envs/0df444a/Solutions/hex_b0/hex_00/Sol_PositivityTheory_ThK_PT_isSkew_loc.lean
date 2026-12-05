-- Prove2me | solution 1 for PositivityTheory.ThK.PT.isSkew_loc
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:40:17.88521+00:00
-- url     : https://prove2.me/submissions/b3295ff8-3b4d-4813-971a-4f902556c8e1

import Definitions.hex_8e.hex_bc.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_HypothesesAtTripleAlg
import Definitions.hex_1d.hex_41.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_VaceigenDual
import Definitions.hex_cd.hex_fb.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasAd
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_21.hex_24.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_HypothesesAtTripleLoc
import Theorems.hex_a6.hex_9d.Thm_PositivityTheory_ThK_PT_det_loc
import Theorems.hex_cb.hex_87.Thm_PositivityTheory_ThK_Vac_skew_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThK PositivityTheory.ThK.PT
open scoped Matrix TensorProduct
open NumberField IsDedekindDomain Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.LFun.InertChart GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.UG (IsInertAt)
open Neutral.B1 (localIdele)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
  {v : Pl F} {w : HeightOneSpectrum (𝓞 E)}
theorem solution {B : Base F E} {X : Spc F E n} {r s : ℕ} (hX : X.IsSkew σ B r s) : IsSkewM (cV σ v) (locM X.J v) := by
  exact ⟨fun i j => (congrArg (inclR (F := F) (Fv F v)) (hX.skew i j)).trans (map_neg _ _), det_loc (Vac.skew_det hX)⟩
