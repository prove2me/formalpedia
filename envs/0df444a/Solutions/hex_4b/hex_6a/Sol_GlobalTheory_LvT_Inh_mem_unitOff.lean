-- Prove2me | solution 1 for GlobalTheory.LvT.Inh.mem_unitOff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:59:48.98657+00:00
-- url     : https://prove2.me/submissions/69198f32-57e6-489e-8e7d-c13cf58a58cf

import Mathlib
import Definitions.hex_c5.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_InfiniteGroup
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_c5.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemUnitOff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Inh
open Formalism.BasicNotions Classical NumberField IsDedekindDomain Matrix
open Formalism.MainNotions.product_first_zeroth_parts (Ow ten blk CSpan IntSpan wSh)
namespace GlobalTheory.LvT.Inh
theorem _root_.solution {K : Type} [Field K] [NumberField K] [StarRing K] (P : HeightOneSpectrum (𝓞 K)) (n : ℕ)
    (g : GL (Fin n) K) : g ∈ unitOff P n ↔ (g : Matrix (Fin n) (Fin n) K)ᴴ * (g : Matrix (Fin n) (Fin n) K) = 1 ∧
      ∀ Q : HeightOneSpectrum (𝓞 K), Q ≠ P → Q ≠ Formalism.L2.Col.conjPrime₂ P → IntGL (valO Q) g := by
  rw [unitOff, Subgroup.mem_inf, Subgroup.mem_iInf]
  exact and_congr Iff.rfl
    ⟨fun h Q h₁ h₂ => h ⟨Q, h₁, h₂⟩, fun h Q => h Q.1 Q.2.1 Q.2.2⟩
end GlobalTheory.LvT.Inh
