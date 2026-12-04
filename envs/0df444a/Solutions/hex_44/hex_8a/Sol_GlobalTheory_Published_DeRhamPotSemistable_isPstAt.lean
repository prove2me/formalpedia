-- Prove2me | solution 1 for GlobalTheory.Published.DeRhamPotSemistable.isPstAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:59:20.6736+00:00
-- url     : https://prove2.me/submissions/854cf0fd-9656-434a-bce8-e9b41ebb1f07

import Mathlib
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_6e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSstResToOfIsPst
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Theorems.hex_b7.hex_b7.Thm_GlobalTheory_Published_DeRhamPotSemistable_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module GlobalTheory.Pst
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.DeRhamPotSemistable
open GlobalTheory.PstCoeff
variable (h : DeRhamPotSemistable) {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P}
  (T : LocTied l P AI) {K : FinExt l}
include h T
omit K
namespace GlobalTheory.Published.DeRhamPotSemistable
theorem _root_.solution {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] {Gw : Subgroup (Ω ≃ₐ[E] Ω)}
    {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O] (Bw : LocBridge l E Ω Gw O) {a : ℕ}
    (r : ↥Gw →* GL (Fin a) (Om l))
    (hc : Continuous fun g => ((r g : GL (Fin a) (Om l)) : Matrix (Fin a) (Fin a) (Om l)))
    (hr : IsdRAt P Bw r) : IsPstAt P Bw r := by
  obtain ⟨LL', r', hm, hd⟩ := hr
  refine ⟨LL', r', hm, h.pi T _ (fun v => ?_) (by rw [IsDR, finrank_fin_fun]; exact hd)⟩
  have hc' : Continuous fun g => ((r' g : GL (Fin a) ↥LL'.1) : Matrix (Fin a) (Fin a) ↥LL'.1) := by
    refine continuous_matrix fun i j => continuous_induced_rng.2 ?_
    have := hc.matrix_elem i j
    rw [← hm.2] at this
    exact this
  exact (hc'.comp Bw.e_symm_cont).matrix_mulVec continuous_const
end GlobalTheory.Published.DeRhamPotSemistable
