-- Prove2me | solution 1 for GlobalTheory.IwasawaKAvgInt.isClosed_lineStab_arch
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:56:52.508637+00:00
-- url     : https://prove2.me/submissions/eecc03fa-95d4-4b53-b235-dab9ca42f3d4

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_8b.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLineStab
import Definitions.hex_76.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinSeriesMeasurable
import Definitions.hex_1c.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedLineStabilizer
import Theorems.hex_88.hex_c0.Thm_GlobalTheory_ConeSmallMeas_isClosed_lineStab


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open GlobalTheory.IwasawaKAvgInt
open GlobalTheory GlobalTheory.IwasawaKAvgInt
namespace GlobalTheory.IwasawaKAvgInt
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (n : ℕ) (X : Spc F E n) (x : Fin n → E), x ≠ 0 →
    IsClosed (lineStab σ X x : Set (UAtSub σ X (evI F))) := by
  intro F E _ _ _ _ _ σ n X x hx
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  exact (GlobalTheory.ConeSmallMeas.isClosed_lineStab (σ := σ) (J := X.J) x hi).preimage continuous_subtype_val
end GlobalTheory.IwasawaKAvgInt
