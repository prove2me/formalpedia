-- Prove2me | solution 1 for GlobalTheory.ThK.TowerInt.mem_thInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:23:49.159484+00:00
-- url     : https://prove2.me/submissions/fac3ec06-2dea-4d4d-b0cf-df6ad4159099

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_51.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemThInt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.TowerInt
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThK.TowerInt
theorem _root_.solution {B : Base F E} {χX χW : Chr F E} {n m r s r' s' : ℕ} {X : Spc F E n} {Y : Spc F E m} {M : Model σ X Y}
    {om : Rep σ X Y} (h : IsPair B M χX χW om r s r' s') {Φ} (hΦ : Φ ∈ schA F (Fin n × Fin m)) :
    M.I om Φ ∈ ThInt σ B χX χW Y n r s :=
  ⟨X, Y, M, om, r', s', h, Φ, hΦ, rfl⟩
end GlobalTheory.ThK.TowerInt
