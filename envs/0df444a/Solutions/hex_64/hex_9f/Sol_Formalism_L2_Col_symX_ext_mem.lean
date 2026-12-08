-- Prove2me | solution 1 for Formalism.L2.Col.symX_ext_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T01:10:02.3433+00:00
-- url     : https://prove2.me/submissions/fc139e9d-6d79-4872-9ea7-2e4329f2a807

import Definitions.hex_aa.hex_d1.Def_Formalism_LocalToGlobal_Columns_RecLevelSym
import Definitions.hex_78.hex_93.Def_Formalism_LocalToGlobal_Columns_Record
import Definitions.hex_7c.hex_3a.Def_Formalism_LocalToGlobal_Columns_RecLevelSymExt
import Theorems.hex_3d.hex_94.Thm_Formalism_L2_Col_symX_padM_eq
import Theorems.hex_21.hex_1f.Thm_Formalism_L2_Col_diagEmb_mem_HXmsym

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions (Ranks)
variable {κ : Type} [CommRing κ]
namespace Formalism.L2.Col
theorem _root_.solution {E : Type} [Field E] [NumberField E] [StarRing E] {SG : Finset (HeightOneSpectrum (𝓞 E))} {N n : ℕ}
    (hN : N = n + 1) (k r t m rS : ℕ) (hn : n = r + m * t) (hr : r ≤ n) (hrN : r ≤ N) (g : GLG E n SG) (w : SG)
    (hg : g w ∈ HJsym (𝓞 E ⧸ w.1.asIdeal) n k r t m rS hr) :
    extGH hN g w ∈ HXmsym (𝓞 E ⧸ w.1.asIdeal) N k r t m rS hrN := by
  subst hN
  have := diagEmb_mem_HXmsym hn hr hrN (g w) hg
  rw [← symX_padM_eq] at this
  exact this
end Formalism.L2.Col
