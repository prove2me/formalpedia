-- Prove2me | solution 1 for UpperTheory.G2.RowLab.tauN_ord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:28:47.918506+00:00
-- url     : https://prove2.me/submissions/4216f291-f0dc-4449-8920-a0ae4008c8db

import Mathlib
import Definitions.hex_cb.hex_7d.Def_Formalism_LocalToGlobal_CharacterGerms_SelfConjugateRowData
import Definitions.hex_c4.hex_68.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieLab
import Definitions.hex_7e.hex_fb.Def_Formalism_LocalToGlobal_CharacterGerms_CartesianBoundOnCurves
import Definitions.hex_7a.hex_14.Def_Formalism_LocalToGlobal_CharacterGerms_RestNonneg
import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_4c.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsMulInvolutionAddOneMemPow
import Definitions.hex_cd.hex_d4.Def_Development_AutomorphicArithmetic_OrbitLabellings_RowLab
import Theorems.hex_9b.hex_43.Thm_UpperTheory_G2_RowLab_conj_conj
import Theorems.hex_44.hex_a4.Thm_UpperTheory_G2_RowLab_pos_add_ord

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open UpperTheory UpperTheory.G2 UpperTheory.G2.RowLab
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
namespace UpperTheory.G2.RowLab
theorem _root_.solution (N : NumDatum) (pl : RPl N.R → (E →+* ℂ)) (l : ℕ) (ho : Odd (N.ordP l)) (z : RPl N.R) (n : ℕ) :
    tauN N pl l z (n + N.ordP l) = ComplexEmbedding.conjugate (tauN N pl l z n) := by
  unfold tauN
  rw [pos_add_ord]
  by_cases h : Even n
  · rw [if_pos h, if_neg (Nat.not_even_iff_odd.2 (h.add_odd ho))]
  · rw [if_neg h, if_pos ((Nat.not_even_iff_odd.1 h).add_odd ho), conj_conj]
end UpperTheory.G2.RowLab
