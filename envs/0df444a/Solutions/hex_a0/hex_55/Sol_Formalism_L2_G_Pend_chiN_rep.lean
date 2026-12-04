-- Prove2me | solution 1 for Formalism.L2.G.Pend.chiN_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:58:28.337478+00:00
-- url     : https://prove2.me/submissions/f751ca7b-d012-491f-be9e-f01e96986c19

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_e1.hex_6e.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WittFractionAlgebraCp
import Definitions.hex_5a.hex_71.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesTrivial
import Theorems.hex_dc.hex_97.Thm_Formalism_L2_G_Pend_delt_spec
import Theorems.hex_df.hex_f5.Thm_Formalism_L2_G_Pend_repOf_lat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
variable (Kc : Type) [Field Kc] [Algebra (_root_.Formalism.L2.G.Pend.K0 p) Kc] [Algebra X.G.Kf Kc]
variable (hp0 : (p : Kc) ≠ 0)
include hp0
omit hp0
variable (hfin : ∀ j c, (X.Lv.lev j c).FinClasses)
namespace Formalism.L2.G.Pend
theorem _root_.solution (hK : KapStab X Kc) (j : ℕ) (c : X.Lv.comp j) (L0 : (X.Pj j).Tup)
    (h0 : (c, L0) ∈ repOf X.Lv hfin j) : chiN X Kc hfin j (c, L0) = 1 := by
  have hL := repOf_lat X.Lv hfin j (c, L0) h0
  obtain ⟨L1, h1, e1⟩ := delt_spec X hfin j c L0 hL
  have h10 : L1 = L0 := (repOf_ex X.Lv hfin j c L0 hL).unique ⟨h1, _, e1⟩ ⟨h0, 1, (lsmul_one _ L0).symm⟩
  subst h10
  show (kapG X Kc j c (delt X hfin j c L1))⁻¹ = 1
  rw [hK j c L1 _ hL e1.symm, inv_one]
end Formalism.L2.G.Pend
