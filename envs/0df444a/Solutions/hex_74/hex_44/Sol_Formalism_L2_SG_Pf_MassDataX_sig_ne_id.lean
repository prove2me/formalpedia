-- Prove2me | solution 1 for Formalism.L2.SG.Pf.MassDataX.sig_ne_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:24:16.37014+00:00
-- url     : https://prove2.me/submissions/e505e614-1b90-41b1-8dba-bb2aa09d8ab8

import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_fa.hex_5a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FinJacAsm
import Definitions.hex_e8.hex_b5.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocMassTyp
import Definitions.hex_b7.hex_71.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocJacOrd
import Definitions.hex_2d.hex_ae.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocJacTyp
import Definitions.hex_53.hex_2b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_PhiBijective
import Definitions.hex_6e.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_LatBasisAllHolds
import Definitions.hex_7e.hex_44.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_TwoPrimes
import Definitions.hex_48.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataXLocJacHypLemmas
import Definitions.hex_d4.hex_48.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataXLoc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.TypedSets Formalism.L2.SG.LocVol
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.MassDataX
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.MassDataX
theorem _root_.solution : X.B.I.cm.sig ≠ AlgHom.id X.B.I.F X.B.I.E := by
  intro h
  have hall : ∀ a : X.B.I.E, a ∈ (⊥ : Subalgebra X.B.I.F X.B.I.E) := by
    intro a
    have h1 : X.B.I.cm.sig a = a := by rw [h]; rfl
    obtain ⟨c, hc⟩ := (X.B.I.cm.fixed a).1 h1
    exact Algebra.mem_bot.2 ⟨c, hc⟩
  have htop : (⊥ : Subalgebra X.B.I.F X.B.I.E) = ⊤ := eq_top_iff.2 fun a _ => hall a
  have h1 : Module.finrank X.B.I.F X.B.I.E = 1 := Subalgebra.bot_eq_top_iff_finrank_eq_one.1 htop
  have h2 := X.B.I.cm.deg2
  omega
end Formalism.L2.SG.Pf.MassDataX
