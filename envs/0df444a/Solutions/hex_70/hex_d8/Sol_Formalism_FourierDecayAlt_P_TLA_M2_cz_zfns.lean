-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TLA.M2.cz_zfns
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:59:59.907473+00:00
-- url     : https://prove2.me/submissions/3ee6fd6c-e37c-40c1-bda4-9b905d91be75

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_4a.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StarStartConjugationIdentity
import Theorems.hex_54.hex_90.Thm_Formalism_FourierDecayAlt_P_TLA_M2_xi_comm
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLA Formalism.FourierDecayAlt.P.TLA.M2
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.TL Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {r : ℕ}
namespace Formalism.FourierDecayAlt.P.TLA.M2
theorem _root_.solution {L : LevelData A r} {st : Start A} (h : IsLevelStart L st) {g : A} (hg : g ∈ zfns L) : Cz st g := by
  unfold Cz kAlg
  intro b hb
  have hle : Algebra.adjoin ℂ ({a | ∃ Y, star Y = Y ∧ a = st.x Y} ∪ {a | ∃ Y ∈ st.inv, star Y = Y ∧ a = st.xi Y}) ≤
      Subalgebra.centralizer ℂ {g} := by
    rw [Algebra.adjoin_le_iff]
    rintro a (⟨Y, -, rfl⟩ | ⟨Y, hY, -, rfl⟩)
    · simp only [SetLike.mem_coe, Subalgebra.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
      exact (h.x_fn Y g hg).eq.symm
    · simp only [SetLike.mem_coe, Subalgebra.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
      exact (xi_comm h hY (h.x_fn Y g hg)).eq.symm
  have hb' := hle hb
  simp only [Subalgebra.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq] at hb'
  exact hb'.symm
end Formalism.FourierDecayAlt.P.TLA.M2
