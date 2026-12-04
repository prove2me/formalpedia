-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Cone.kAt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:58:28.655477+00:00
-- url     : https://prove2.me/submissions/d0d8938d-eec7-4fe2-ac81-db6af4ef38db

import Definitions.hex_f4.hex_e3.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ArchCone
import Definitions.hex_f7.hex_86.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_FubGen
import Definitions.hex_45.hex_45.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ExtendByZeroOnSubsetApplyCoe
import Theorems.hex_8a.hex_b7.Thm_PositivityTheory_ThKG_Loc_Cone_fix_iff
import Theorems.hex_f0.hex_03.Thm_PositivityTheory_ThKG_Loc_Cone_mat_PU

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Cone
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKG.Fub
attribute [local instance] ae_ring ae_smul ae_t2 ae_lc ae_sc
variable {n : ℕ}
namespace PositivityTheory.ThKG.Loc.Cone
theorem _root_.solution {X : Spc F E n} (K : Subgroup (UA σ X.J)) {R : Type} [Zero R] (ev : AF F → R) {a : AF F} (h : a * a = a)
    (hat : ∀ z : Matrix (Fin n) (Fin n) (AE F E), At ev z ↔ a • z = z) : kAt K ev = part (PU σ X.J) K a := by
  have : UAt σ X ev = ((PU σ X.J a).eqLocus (MonoidHom.id _) : Set _) := Set.ext fun g => by
    show At ev (mat g - 1) ↔ PU σ X.J a g = g
    rw [hat, fix_iff, ← mat_PU h]
    exact ⟨fun e => Subtype.ext (Units.ext e), fun e => congrArg mat e⟩
  rw [kAt, this, Subgroup.closure_eq, part]
end PositivityTheory.ThKG.Loc.Cone
