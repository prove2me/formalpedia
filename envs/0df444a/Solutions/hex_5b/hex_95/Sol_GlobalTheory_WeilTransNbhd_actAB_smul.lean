-- Prove2me | solution 1 for GlobalTheory.WeilTransNbhd.actAB_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T06:08:41.040484+00:00
-- url     : https://prove2.me/submissions/3537a3d3-5999-48e9-afff-a099aaaf7f0f

import Mathlib
import Definitions.hex_24.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransportF
import Definitions.hex_ac.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsContOnOfLocal
import Definitions.hex_fc.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportedWeilDatumCMPreservesSchwartzHeisenberStatement
import Definitions.hex_51.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenNsmulAdelicCompletionOfVectorSet
import Definitions.hex_c4.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelTop
import Definitions.hex_e3.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FundamentalEquivalence_FundamentalContinuity_AdelicIsomorphismStatement
import Definitions.hex_5b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNhdsTransportedActionFinitePointPreimage
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_56.hex_58.Thm_GlobalTheory_ThetaUnfold_unfold


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Classical
noncomputable section
open Topology Filter
open GlobalTheory GlobalTheory.WeilTransNbhd
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.WeilTransNbhd
theorem _root_.solution (σ : E →ₐ[F] E) {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {JA : Matrix α α (AF F ⊗[F] E)} {JB : Matrix β β (AF F ⊗[F] E)} (p : UG (cA σ) JA × UG (cA σ) JB) (r : AF F)
    (X : Matrix α β (AF F ⊗[F] E)) : actAB (cA σ) p (r • X) = r • actAB (cA σ) p X := by
  unfold actAB
  rw [Matrix.mul_smul, Matrix.smul_mul]
end GlobalTheory.WeilTransNbhd
