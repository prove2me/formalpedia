-- Prove2me | solution 1 for GlobalTheory.T.completedLattice_stabilizer_compact_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:21:37.719164+00:00
-- url     : https://prove2.me/submissions/829de975-3415-4acb-b660-71fed4957c2b

import Mathlib
import Definitions.hex_00.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletedLatticeStabilizerCompactOpen
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CdScaleTieIff
import Definitions.hex_1b.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletedLatticeStabilizerCompactOpenStatement
import Theorems.hex_ff.hex_21.Thm_GlobalTheory_Mem_Vol_StabGroup_exists_compact_open_stab


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.Mem.Vol
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (M : ℕ) (J : Matrix (Fin M) (Fin M) E) (L : Submodule (𝓞 E) (Fin M → E)), L.FG → Submodule.span E (L : Set (Fin M → E)) = ⊤ → ∃ K : Subgroup (HA (Af F) σ J), (∀ h, h ∈ K ↔ StabHat F (L : Set (Fin M → E)) ((HA.mat (Af F) σ J h : GL (Fin M) (Af F ⊗[F] E)) : Matrix (Fin M) (Fin M) (Af F ⊗[F] E))) ∧ IsOpen (K : Set (HA (Af F) σ J)) ∧ IsCompact (K : Set (HA (Af F) σ J)) := by
  first | exact @GlobalTheory.Mem.Vol.StabGroup.exists_compact_open_stab | exact GlobalTheory.Mem.Vol.StabGroup.exists_compact_open_stab | (intros; apply GlobalTheory.Mem.Vol.StabGroup.exists_compact_open_stab <;> assumption)
end _root_.GlobalTheory.T
