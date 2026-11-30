-- Prove2me | solution 1 for PI.LevelKSplit.W.NCH.mem_unipotent_radical_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T04:50:45.249088+00:00
-- url     : https://prove2.me/submissions/bf3214ce-3ffc-4544-979e-b80441a6a4f1

import Mathlib
import Definitions.hex_30.hex_fd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelSplitting_UnipotentRadicalActionFormula
import Definitions.hex_f9.hex_a1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelSplitting_NCDefs
import Definitions.hex_d4.hex_d5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelSplitting_ToMatrixLin
import Definitions.hex_06.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelSplitting_HeisenbergCocycleMemCentre
import Theorems.hex_6a.hex_68.Thm_PI_LevelKSplit_W_NCH_spanR_eq
import Theorems.hex_68.hex_75.Thm_Formalism_L2_SG_Sub_mem_stabT


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LevelKSplit PI.LevelKSplit.W PI.LevelKSplit.W.NCH
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub PI.VolSemiDirect.W PI.VolSemiDirect.W.PG
  PI.VolSemiDirect.W.PG.Dat
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [Field E] [Algebra F E] {R : Type} [CommRing R] [Algebra F R]
  {σ : E →ₐ[F] E} {M : ℕ} {J : Matrix (Fin M) (Fin M) E} {r : ℕ} {P : Frame E M r} {T : F}
namespace PI.LevelKSplit.W.NCH
theorem _root_.solution {g : HA R σ J}
    (he : ∀ a, lin R σ J g ((datR R σ J P T).e a) = (datR R σ J P T).e a)
    (hp : ∀ v, Xp (datR R σ J P T) v →
      lin R σ J g v - v ∈ Submodule.span (R ⊗[F] E) (Set.range (datR R σ J P T).e)) :
    g ∈ PI.LevelKSplit.W.NC.LevelUnipotentSubgroup R σ J P := by
  refine ⟨⟨fun b => ?_, fun v hv => ?_⟩, (mem_stabT R σ J P.e g).2 he⟩
  · have hb : lin R σ J g (ratV (F := F) R (P.e b)) = ratV (F := F) R (P.e b) := he b
    rw [hb, sub_self]
    exact Submodule.zero_mem _
  · rw [spanR_eq (σ := σ) (J := J) (T := T)]
    exact hp v hv
end PI.LevelKSplit.W.NCH
