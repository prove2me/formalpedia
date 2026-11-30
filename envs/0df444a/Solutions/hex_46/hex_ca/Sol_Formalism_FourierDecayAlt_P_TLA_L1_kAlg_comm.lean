-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TLA.L1.kAlg_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:26:25.234681+00:00
-- url     : https://prove2.me/submissions/30dee700-8912-4b85-a550-c9391d127d31

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_82.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L0ConstantPartCommute
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_16.hex_8f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MinusId
import Theorems.hex_3d.hex_4e.Thm_Formalism_FourierDecayAlt_P_TLA_L1_xi_comm
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLA Formalism.FourierDecayAlt.P.TLA.L1
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.TL
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S] {r : ℕ}
namespace Formalism.FourierDecayAlt.P.TLA.L1
theorem _root_.solution {L : LevelData A r} {st : Start A} (h : IsLevelStart L st) {g : A}
    (hg : ∀ Y, Commute (st.x Y) g) {a : A} (ha : a ∈ kAlg st) : Commute a g := by
  have hle : kAlg st ≤ Subalgebra.centralizer ℂ {g} := by
    unfold kAlg
    rw [Algebra.adjoin_le_iff]
    rintro b (⟨Y, -, rfl⟩ | ⟨Y, hY, -, rfl⟩) <;> rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff] <;>
      intro m hm <;> rw [Set.mem_singleton_iff.mp hm]
    · exact (hg Y).eq.symm
    · exact (xi_comm h hY (hg Y)).eq.symm
  have := hle ha
  rw [Subalgebra.mem_centralizer_iff] at this
  exact (this g rfl).symm
end Formalism.FourierDecayAlt.P.TLA.L1
